import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactAssembly
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactPoint
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactReflection
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactSize
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactPoint
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactSize
/-!
Compact generation in presheaves and their reflective localizations.

The two conditional theorems take independent premises for the finite
subcomplex diagram and the point of Spaces, or for reflection and size.
Both use the same retract argument in the homotopy category.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCompact
open Mot Mot.CompactGeneration SSet MotMappingCore MotMappingCore.Pointwise

section Components
variable {A B : SSet.{u}}

lemma ontoComponents [B.KanComplex] {p : A ⟶ B} (h : Mot.WeakEquivalence p)
    (b : Vertex B) : ∃ a : Vertex A, π₀.mk (p.app _ a) = π₀.mk b := by
  obtain ⟨X,Y,i,j,g,hi,hj,w,hg,_⟩ := h
  have := Y.property
  obtain ⟨t,ht⟩ := hg.surjective (π₀.mk (j.app _ b))
  obtain ⟨z,rfl⟩ := MotFiltered.Pieces.ontoComponents i hi t
  obtain ⟨a,rfl⟩ := π₀.mk_surjective z
  refine ⟨a,(MotKan.anodyneIso j hj).1.injective ?_⟩
  change π₀.mk ((p ≫ j).app _ a) = _
  rw [← w]
  exact ht
end Components

section Edges
variable {C J : SSet.{u}} {x y : Vertex C}
open SSet.HomotopyCategory
def simplex {n : ℕ} (a : Vertex (Mapping Δ[n] C)) : C _⦋n⦌ :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) a))

lemma simplexFace (t : Vertex (Mapping Δ[2] C)) (i : Fin 3) :
    C.δ i (simplex t) = simplex ((edgeRestriction C i).app _ t) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,simplex,simplex,Equiv.symm_apply_apply,
    Equiv.symm_apply_apply,← SSet.const_comp,edgeRestriction,uncurry_pre_app]
  rfl

lemma simplexEnd (a : Vertex (Mapping Δ[1] C)) (i : Fin 2) :
    C.δ i (simplex a) = (evalAt C 1 i.rev).app _ a := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,simplex,Equiv.symm_apply_apply]
  have h : ∀ z : Vertex C, SSet.yonedaEquiv.symm z = SSet.const z := by
    intro z
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change z = C.map _ z
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ by exact Subsingleton.elim _ _, C.map_id]
    rfl
  rw [h,← SSet.const_comp,← end_uncurry]
  rw [show (SSet.const (X := Δ[0]) a) = toUnit _ ≫ SSet.const (X := 𝟙_ SSet) a by
    rw [comp_const],uncurry_natural_left,← Category.assoc,← Category.assoc]
  congr 1
  ext m z
  · apply stdSimplex.ext
    intro k
    change i.succAbove (stdSimplex.asOrderHom z k) = i.rev
    rw [show stdSimplex.asOrderHom z k = 0 from Subsingleton.elim (α := Fin 1) _ _]
    fin_cases i <;> decide
  · rfl

def edge (a : Vertex (mappingSpace x y)) : Edge x y :=
  ⟨simplex a.val.2, by
    change C.δ 1 _ = _
    rw [simplexEnd]
    exact (congrArg Prod.fst a.property.symm).trans
      ((congrArg (fun f : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋0⦌ => C.map f x)
        (Subsingleton.elim _ (𝟙 _))).trans (by rw [C.map_id]; rfl)), by
    change C.δ 0 _ = _
    rw [simplexEnd]
    exact (congrArg Prod.snd a.property.symm).trans
      ((congrArg (fun f : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋0⦌ => C.map f y)
        (Subsingleton.elim _ (𝟙 _))).trans (by rw [C.map_id]; rfl))⟩

open Prism in
lemma edgeEq {a b : Vertex (mappingSpace x y)} (e : Edge a b) :
    homMk (edge a) = homMk (edge b) := by
  let z := e.edge.val.2
  have h0 : C.δ 2 (side z 1) = C.σ 0 x := by
    rw [eval0]
    exact (congrArg Prod.fst e.edge.property.symm).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op x) (Subsingleton.elim _ _))
  have h1 : C.δ 0 (side z 0) = C.σ 0 y := by
    rw [eval1]
    exact (congrArg Prod.snd e.edge.property.symm).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op y) (Subsingleton.elim _ _))
  have sides (i : Fin 2) : C.δ (if i = 0 then 2 else 0) (side z i) =
      simplex ((Mapping Δ[1] C).δ i.rev z) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [side_face,simplex,Equiv.symm_apply_apply]
    have h : ∀ w : Vertex (Mapping Δ[1] C),
        SSet.const (X := 𝟙_ SSet) w = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
          SSet.yonedaEquiv.symm w := by
      intro w
      rw [SSet.const_comp]
      rfl
    rw [h,uncurry_natural_left,← un,un_face,← Category.assoc,← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> fin_cases i <;> decide
  have ha : C.δ 2 (side z 0) = (edge a).edge := (sides 0).trans
    (congrArg simplex (congrArg (fun t => t.val.2) e.src_eq))
  have hb : C.δ 0 (side z 1) = (edge b).edge := (sides 1).trans
    (congrArg simplex (congrArg (fun t => t.val.2) e.tgt_eq))
  let d : Edge x y := ⟨C.δ 1 (side z 0),by
    change C.δ 1 _ = _
    rw [← show C.δ 1 (C.δ 2 (side z 0)) = C.δ 1 (C.δ 1 (side z 0)) from δ_comp_δ_apply (i := 1) (j := 1) (by decide) _,ha]
    exact (edge a).src_eq,by
    change C.δ 0 _ = _
    rw [show C.δ 0 (C.δ 1 (side z 0)) = C.δ 0 (C.δ 0 (side z 0)) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) _,h1]
    exact (Edge.id y).tgt_eq⟩
  have p := homMk_comp_homMk (show (edge a).CompStruct (.id y) d from
    ⟨side z 0,ha,h1,rfl⟩)
  have q := homMk_comp_homMk (show (Edge.id x).CompStruct (edge b) d from
    ⟨side z 1,h0,hb,(diag z).symm⟩)
  rw [homMk_id,Category.comp_id] at p
  rw [homMk_id,Category.id_comp] at q
  exact p.trans q.symm

def classOf : π₀ (mappingSpace x y) → (mk x ⟶ mk y) :=
  π₀.lift (fun a => homMk (edge a)) (fun _ _ e => edgeEq e)

lemma constZero {T : SSet.{u}} (a : Vertex T) (z : Vertex C) :
    (SSet.const (X := T) z).app _ a = z := by simp

lemma simplexNamed {n : ℕ} (p : Δ[n] ⟶ C) : simplex (Named p) = SSet.yonedaEquiv p := by
  unfold simplex
  rw [constName, show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
    Category.id_comp,name,uncurry_curry,Iso.inv_hom_id_assoc]

lemma evaluateNamed (p : J ⟶ C) (j : Vertex J) :
    (MappingCore.evaluate C j).app _ (Named p) = p.app _ j := by
  have e : name p ≫ MappingCore.evaluate C j = SSet.const j ≫ p := by
    change name p ≫ (λ_ _).inv ≫ _ ≫ _ = _
    have w := uncurry_natural_left (name p) (𝟙 (Mapping J C))
    rw [Category.comp_id] at w
    change lift (SSet.const j) (𝟙 (𝟙_ SSet)) ≫ uncurry (name p) = _
    rw [name,uncurry_curry]
    rfl
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
  simpa [Named] using w

lemma unitClass (x : Vertex C) : ∃ a : Vertex (mappingSpace x x), classOf (π₀.mk a) = 𝟙 _ := by
  let p := SSet.const (X := Δ[1]) x
  let a : Vertex (mappingSpace x x) := ⟨(PUnit.unit,Named p),by
    apply Prod.ext
    · exact (constZero (T := 𝟙_ SSet) PUnit.unit x).trans ((evaluateNamed p (stdSimplex.obj₀Equiv.symm 0)).trans (by simp [p])).symm
    · exact (constZero (T := 𝟙_ SSet) PUnit.unit x).trans ((evaluateNamed p (stdSimplex.obj₀Equiv.symm 1)).trans (by simp [p])).symm⟩
  refine ⟨a,?_⟩
  have h : edge a = Edge.id x := by
    ext
    change simplex (Named p) = C.σ 0 x
    rw [simplexNamed]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op x) (Subsingleton.elim _ _)
  change homMk (edge a) = _
  rw [h,homMk_id]

lemma legSource (f : J ⟶ C) (c : Vertex (cocones f)) (j : Vertex J) :
    (evalAt C 1 0).app _ ((legs f c).app _ j) = f.app _ j := by
  have w := (MotYonedaFree.Interchange.legEnds f c).1
  change (legs f c ≫ Comparison.src C).app _ j = _
  rw [w]

lemma triangleFactor (f : J ⟶ C) (c : Vertex (cocones f))
    (a : Vertex (mappingSpace x (apex f c))) (z : Vertex (triangles x f c))
    (h : a.val.2 = (edgeRestriction C 1).app _ z.val.2) :
    ∃ (i : Edge x (f.app _ z.val.1)) (r : Edge (f.app _ z.val.1) (apex f c)),
      homMk i ≫ homMk r = homMk (edge a) := by
  let t := simplex z.val.2
  have mid : C.δ 1 (C.δ 0 t) = f.app _ z.val.1 := by
    have e : (edgeRestriction C 0).app _ z.val.2 = (legs f c).app _ z.val.1 :=
      congrArg Prod.snd z.property.symm
    unfold t
    rw [simplexFace,e,simplexEnd]
    exact legSource _ _ _
  have long : C.δ 1 t = (edge a).edge := (simplexFace _ _).trans (congrArg simplex h.symm)
  have d1 : C.δ 1 (C.δ 2 t) = C.δ 1 (C.δ 1 t) :=
    δ_comp_δ_apply (i := 1) (j := 1) (by decide) t
  have d2 : C.δ 0 (C.δ 2 t) = C.δ 1 (C.δ 0 t) :=
    δ_comp_δ_apply (i := 0) (j := 1) (by decide) t
  have d0 : C.δ 0 (C.δ 1 t) = C.δ 0 (C.δ 0 t) :=
    δ_comp_δ_apply (i := 0) (j := 0) (by decide) t
  rw [long] at d1 d0
  exact ⟨⟨C.δ 2 t,d1.trans (edge a).src_eq,d2.trans mid⟩,
    ⟨C.δ 0 t,mid,d0.symm.trans (edge a).tgt_eq⟩,
    homMk_comp_homMk ⟨t,rfl,rfl,long⟩⟩

lemma picked (f : J ⟶ C) (c : Vertex (cocones f))
    (p : triangles x f c ⟶ mappingSpace x (apex f c))
    (hp : p ≫ forgetEndpoints _ _ = compositeEdge x f c)
    (z : Vertex (triangles x f c)) :
    ∃ (i : Edge x (f.app _ z.val.1)) (r : Edge (f.app _ z.val.1) (apex f c)),
      homMk i ≫ homMk r = classOf (π₀.mk (p.app _ z)) := by
  apply triangleFactor (x := x) f c (p.app _ z) z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hp (Opposite.op ⦋0⦌)) z

lemma hitsIdentity [C.Quasicategory] {A : SSet.{u}} (p : A ⟶ mappingSpace x x)
    (hw : Mot.WeakEquivalence p) : ∃ a : Vertex A, classOf (π₀.mk (p.app _ a)) = 𝟙 _ := by
  have := mappingKan x x
  obtain ⟨b,hb⟩ := unitClass x
  obtain ⟨z,hz⟩ := ontoComponents hw b
  exact ⟨z, (congrArg (classOf (x := x) (y := x)) hz).trans hb⟩

lemma retractAt {C J : SSet.{u+1}} [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (h : PreservesAt (apex f c) f c) :
    ∃ j : Vertex J, RetractsFrom (apex f c) (f.app _ j) := by
  let p := h.choose
  have hp := h.choose_spec
  have hz := hitsIdentity (x := apex f c) (A := triangles (apex f c) f c) p hp.2
  let z := hz.choose
  have hi := picked (x := apex f c) f c p hp.1 z
  exact ⟨z.val.1, homMk hi.choose, homMk hi.choose_spec.choose,
    hi.choose_spec.choose_spec.trans hz.choose_spec⟩
end Edges

lemma conclusionOfGenerated {C : SSet.{u+1}} [C.Quasicategory]
    (hc : HasSmallColimits.{u+1,u} C) {P : Vertex C → Prop}
    (hg : Generated C P) (hk : ∀ x, P x → Compact.{u+1,u} x) :
    Conclusion C P := by
  refine ⟨⟨⟨Cardinal.aleph0, inferInstance, Cardinal.isRegular_aleph0,
    fun J hJ _ => hc J hJ, ?_⟩,hc⟩,hg,hk,?_⟩
  · obtain ⟨G,hG,hs,hP,hy⟩ := hg
    exact ⟨G,hG,hs,fun x hx => hk x (hP x hx),hy⟩
  · intro x hx
    obtain ⟨G,_,_,hP,hy⟩ := hg
    obtain ⟨J,hJ,hf,f,hg,c,hc',rfl⟩ := hy x
    obtain ⟨j,hj⟩ := retractAt f c (hx J hJ hf f c hc')
    exact ⟨_,hP _ (hg j),hj⟩

lemma finiteCompact (closure : Mot.Filtered.Expected.compactClosure.{u+1,u})
    {B C : SSet.{u+1}} [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (j : B ⟶ C) (hj : ∀ b : Vertex B, Compact.{u+1,u} (j.app _ b)) :
    ∀ x, FiniteColimitOf j x → Compact.{u+1,u} x := by
  rintro x ⟨K,hK,f,hf,c,hc',rfl⟩
  apply closure _ Cardinal.isRegular_aleph0 C hc K hK f _ c hc'
  intro k
  obtain ⟨b,hb⟩ := hf k
  rw [hb]
  exact hj b

open Mot.Yoneda
lemma presheafSmall {B : SSet.{u+1}} (h : Small.{u} B.N)
    (x y : Vertex (presheaves B)) : SmallMapping.{u+1,u} x y := by
  obtain ⟨f,rfl⟩ := MotFiltered.namedSurjective x
  obtain ⟨g,rfl⟩ := MotFiltered.namedSurjective y
  have hop : Small.{u} B.op.N := small_of_injective (SSet.N.opEquiv (X := B)).injective
  have hs := MotMappingExistence.smallTransformations hop f g
  constructor
  · have := hs (Opposite.op ⦋0⦌)
    exact small_of_surjective π₀.mk_surjective
  intro n p
  have := hs (Opposite.op ⦋n+1⦌)
  have : Small.{u} (sphereRep (n+1) p) :=
    small_of_injective (f := fun z : sphereRep (n+1) p => SSet.yonedaEquiv z.val)
      (fun _ _ e => Subtype.ext (SSet.yonedaEquiv.injective e))
  exact small_of_surjective Quot.mk_surjective

section Transport
open Mot.MappingUniversal MotMappingPointwise Comparison SSet.HomotopyCategory
variable {A C J : SSet.{u}} [A.Quasicategory] [C.Quasicategory]

lemma transportInitial (x : Vertex C) (g : A ⟶ C)
    (c : Vertex (paths (SSet.const x) g)) (hc : Universal 0 c)
    (y : Vertex A) (e : mk (foot c) ≅ mk y) :
    ∃ d : Vertex (paths (SSet.const x) g), Universal 0 d ∧ foot d = y := by
  obtain ⟨l,hl⟩ := representative e.hom
  let a : pt ⟶ Arr A := SSet.const (Named (SSet.yonedaEquiv.symm l.edge))
  have read : readSimplex a = l.edge := (simplexNamed _).trans (Equiv.apply_symm_apply _ _)
  have good : Good (readSimplex a) := by
    rw [read,good_iff l,hl]
    exact ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
  have ends (j : Fin 2) : a ≫ evalAt A 1 j = SSet.const (A.δ j.rev l.edge) := by
    unfold a
    rw [const_comp,← read]
    change _ = SSet.const (A.δ j.rev (simplex _))
    rw [simplexEnd,Fin.rev_rev,read]
  have s : a ≫ src A = SSet.const (foot c) := (ends 0).trans (congrArg SSet.const l.src_eq)
  have t : a ≫ tgt A = SSet.const y := (ends 1).trans (congrArg SSet.const l.tgt_eq)
  let i := Limits.initial.to pt.{u}
  have bs := barEnds c pt
  obtain ⟨w,u,v,k,_⟩ := fillCol i a x g (SSet.const (bar c)) (Limits.initial.to _)
    (by rw [src,ev]; exact bs.1.trans (congrArg (· ≫ SSet.const x) s.symm))
    (by rw [tgt,src,ev]; exact bs.2.trans (congrArg (· ≫ g) s.symm))
    (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  obtain ⟨b,hb,hb'⟩ := bundle a w u v
  have ss : b ≫ src _ = SSet.const c := by
    apply over_ext
    · change (b ≫ evalAt _ 1 0) ≫ base (SSet.const x) g = SSet.const c ≫ base _ _
      rw [← ev,hb,const_comp c]; exact s
    · change (b ≫ evalAt _ 1 0) ≫ leg (SSet.const x) g = SSet.const c ≫ leg _ _
      rw [← ev,hb',const_comp]; exact k
  let d : Vertex (paths (SSet.const x) g) := (b ≫ tgt _).app (Opposite.op ⦋0⦌) PUnit.unit
  have tt : b ≫ tgt _ = SSet.const d := by
    unfold d
    rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  have hq := pathsQuasi (SSet.const x) g
  refine ⟨d,moveInitial b ss tt (pathsGood _ ?_) hc,?_⟩
  · have he := readAct b (base (SSet.const x) g)
    rw [hb] at he
    exact (congrArg Good he).mp good
  · have he : (b ≫ tgt _) ≫ base (SSet.const x) g = SSet.const y := by
      rw [tgt,← ev,hb]; exact t
    change ((b ≫ tgt _) ≫ base (SSet.const x) g).app (Opposite.op ⦋0⦌) PUnit.unit = y
    rw [he]; simp

lemma moveColimit (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c)
    (y : Vertex C) (e : mk (apex f c) ≅ mk y) :
    ∃ d, IsColimit f d ∧ apex f d = y := by
  have : Mapping J C |>.Quasicategory := inferInstance
  have h : fixedDiagram f = SSet.const (Named f) := (constName _ f).symm
  suffices aux : ∀ b : C ⟶ Mapping J C, b = SSet.const (Named f) →
      ∀ z : Vertex (paths b (diagonal J C)), Universal 0 z →
      (mk (foot z) ≅ mk y) → ∃ d : Vertex (paths b (diagonal J C)), Universal 0 d ∧ foot d = y from
    aux _ h c hc e
  rintro _ rfl z hz ez
  exact transportInitial _ _ z hz y ez
end Transport

section ComponentsOfMaps
open Mot.MappingUniversal MotMappingPointwise Comparison SSet.HomotopyCategory
variable {C D : SSet.{u}} {x y z : Vertex C}

lemma readInjective {n : ℕ} : Function.Injective (readSimplex (C := C) (n := n)) := by
  intro a b h
  exact uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

lemma readSurjective {n : ℕ} : Function.Surjective (readSimplex (C := C) (n := n)) := by
  intro a
  exact ⟨SSet.const (Named (SSet.yonedaEquiv.symm a)),
    (simplexNamed _).trans (Equiv.apply_symm_apply _ _)⟩

lemma fullClass [C.Quasicategory] : Function.Surjective (classOf (x := x) (y := y)) := by
  intro f
  obtain ⟨l,hl⟩ := representative f
  let a := Named (SSet.yonedaEquiv.symm l.edge)
  have read : simplex a = l.edge := (simplexNamed _).trans (Equiv.apply_symm_apply _ _)
  let p : Vertex (mappingSpace x y) := ⟨(PUnit.unit,a),by
    apply Prod.ext
    · change (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit = (evalAt C 1 0).app _ a
      rw [constZero,← show C.δ 1 (simplex a) = (evalAt C 1 0).app _ a from simplexEnd a 1,read]
      exact l.src_eq.symm
    · change (SSet.const (X := 𝟙_ SSet) y).app _ PUnit.unit = (evalAt C 1 1).app _ a
      rw [constZero,← show C.δ 0 (simplex a) = (evalAt C 1 1).app _ a from simplexEnd a 0,read]
      exact l.tgt_eq.symm⟩
  have h : edge p = l := by ext; exact read
  exact ⟨π₀.mk p,(congrArg homMk h).trans hl⟩

lemma arrowComponent {X : SSet.{u}} {a b : Vertex X} (p : pt ⟶ Arr X)
    (s : p ≫ src X = SSet.const a) (t : p ≫ tgt X = SSet.const b) :
    π₀.mk a = π₀.mk b := π₀.sound ⟨readSimplex p,readEnd p a 0 s,readEnd p b 1 t⟩

lemma faithfulClass [C.Quasicategory] : Function.Injective (classOf (x := x) (y := y)) := by
  intro a b
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  intro eq
  obtain ⟨t⟩ := triangle (edge a) (.id y) (edge b) (by rw [homMk_id,Category.comp_id]; exact eq)
  obtain ⟨m,hm⟩ := readSurjective (C := C) (n := 2) t.simplex
  have h2 : m ≫ edgeRestriction C 2 = SSet.const a.val.2 := by
    apply readInjective
    rw [← readFace,hm]
    exact t.d₂
  have h1 : m ≫ edgeRestriction C 1 = SSet.const b.val.2 := by
    apply readInjective
    rw [← readFace,hm]
    exact t.d₁
  have h0 : m ≫ edgeRestriction C 0 = ident y := by
    apply readInjective
    rw [← readFace,hm,readIdent]
    exact t.d₀
  let d := ident (C := 𝟙_ SSet.{u}) PUnit.unit
  let r : pt ⟶ Arr C := SSet.const b.val.2
  obtain ⟨w,h,k⟩ := Square.glue m (deg 0 r) (h1.trans (degId 0 r 1 (.inr rfl)).symm)
  have s : w ≫ act (src C) = d ≫ act (SSet.const x) := by
    rw [← Square.left,k]
    apply degConst 0 r d x 2 _ (.inl ⟨rfl,rfl⟩)
    exact (barEnds b pt).1
  have u : w ≫ act (tgt C) = d ≫ act (SSet.const y) := by
    rw [← Square.right,h,h0]
    apply uncurry_injective
    rw [ident,act,uncurry_curry,uncurry_natural_right,comp_const]
  obtain ⟨p,_,hp⟩ := bundle d w s u
  apply arrowComponent p
  · apply mapExt
    change (p ≫ evalAt _ 1 0) ≫ leg _ _ = _ ≫ leg _ _
    rw [← ev,hp,← Square.bottom,h,h2]
    exact (SSet.const_comp a (forgetEndpoints x y)).symm
  · apply mapExt
    change (p ≫ evalAt _ 1 1) ≫ leg _ _ = _ ≫ leg _ _
    rw [← ev,hp,← Square.top,k,degId 0 r 0 (.inl rfl)]
    exact (SSet.const_comp b (forgetEndpoints x y)).symm

lemma homBijection [C.Quasicategory] [D.Quasicategory] {v w : Vertex D}
    (p : mappingSpace x y ⟶ mappingSpace v w) (hp : Mot.WeakEquivalence p)
    (F : (mk x ⟶ mk y) → (mk v ⟶ mk w))
    (h : ∀ a : Vertex (mappingSpace x y), F (homMk (edge a)) = homMk (edge (p.app _ a))) :
    Function.Bijective F := by
  have := mappingKan x y
  have := mappingKan v w
  have ht : F ∘ classOf = classOf ∘ mapπ₀ p := by
    funext a
    obtain ⟨a,rfl⟩ := π₀.mk_surjective a
    exact h a
  apply (Function.Bijective.of_comp_iff F (show Function.Bijective classOf from
    ⟨faithfulClass,fullClass⟩)).mp
  rw [ht]
  exact (show Function.Bijective classOf from ⟨faithfulClass,fullClass⟩).comp
    ((MotKan.weakIso p).mp hp).1

lemma inducedBijection [C.Quasicategory] [D.Quasicategory] {R : C ⟶ D}
    (h : fullyFaithful R) (x y : Vertex C) :
    Function.Bijective ((mapHomotopyCategory R).map (X := mk x) (Y := mk y)) := by
  obtain ⟨p,hp,hw⟩ := h x y
  apply homBijection p hw
  intro a
  rw [mapHomotopyCategory_map_homMk]
  apply congrArg homMk
  ext
  have eq := congrArg (SSet.const (X := pt) a ≫ ·) hp
  rw [← Category.assoc,← Category.assoc,SSet.const_comp,SSet.const_comp] at eq
  have t := congrArg readSimplex eq
  rw [readAct] at t
  exact t.symm

end ComponentsOfMaps

section Reflection
open Mot.MappingUniversal MotMappingPointwise Comparison SSet.HomotopyCategory
variable {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
variable {x y z : Vertex C}

lemma precomposeBijective (l : Edge x y) (a : Vertex (Arr C))
    (hl : l.edge = simplex a) (h : Orthogonal x y z a) :
    Function.Bijective (fun f : mk y ⟶ mk z => homMk l ≫ f) := by
  obtain ⟨p,t,hp,h2,h0,h1⟩ := h
  apply homBijection p hp
  intro b
  let T := SSet.const (X := pt) b ≫ t
  apply homMk_comp_homMk
  refine ⟨readSimplex T,?_,?_,?_⟩
  · change C.δ 2 (readSimplex T) = l.edge
    rw [readFace,hl,show T ≫ edgeRestriction C 2 = SSet.const a by
      unfold T; rw [Category.assoc,h2,comp_const]]
    rfl
  · change C.δ 0 (readSimplex T) = (edge b).edge
    unfold T
    rw [readFace,Category.assoc,h0,SSet.const_comp]
    rfl
  · change C.δ 1 (readSimplex T) = (edge (p.app _ b)).edge
    unfold T
    rw [readFace,Category.assoc,h1,← Category.assoc,SSet.const_comp,SSet.const_comp]
    rfl

lemma reflectIso {R : D ⟶ C} (hr : fullyFaithful R) (a b : Vertex D)
    (e : mk (R.app _ a) ≅ mk (R.app _ b)) : Nonempty (mk a ≅ mk b) := by
  obtain ⟨f,hf⟩ := (inducedBijection hr a b).surjective e.hom
  obtain ⟨g,hg⟩ := (inducedBijection hr b a).surjective e.inv
  refine ⟨⟨f,g,(inducedBijection hr a a).injective ?_,(inducedBijection hr b b).injective ?_⟩⟩
  · rw [CategoryTheory.Functor.map_comp,hf,hg,CategoryTheory.Functor.map_id]
    exact e.hom_inv_id
  · rw [CategoryTheory.Functor.map_comp,hg,hf,CategoryTheory.Functor.map_id]
    exact e.inv_hom_id

variable {I : Type u} {s : I → Vertex (Arr C)} {L : C ⟶ D} {R : D ⟶ C}

lemma counitIso (h : Reflects s L R) (y : Vertex D) :
    Nonempty (mk (L.app _ (R.app _ y)) ≅ mk y) := by
  obtain ⟨hr,_,η,hs,ht,hu⟩ := h
  let x := R.app _ y
  let d := L.app _ x
  let a := η.app _ x
  let l : Edge x (R.app _ d) :=
    ⟨simplex a,by
      change C.δ 1 _ = _
      rw [simplexEnd]
      change (η ≫ evalAt _ 1 0).app _ x = x
      rw [hs]; rfl,by
      change C.δ 0 _ = _
      rw [simplexEnd]
      change (η ≫ evalAt _ 1 1).app _ x = (L ≫ R).app _ x
      rw [ht]⟩
  have hbij (z : Vertex D) := precomposeBijective l a rfl (hu x z)
  obtain ⟨r,hr'⟩ := (hbij y).surjective (𝟙 _)
  change homMk l ≫ r = 𝟙 _ at hr'
  refine reflectIso hr d y ⟨r,homMk l,(hbij d).injective ?_,hr'⟩
  rw [← Category.assoc,hr',Category.id_comp,Category.comp_id]

lemma smallOfWeak {A B : SSet.{u+1}} [A.Quasicategory] [B.Quasicategory]
    {a b : Vertex A} {v w : Vertex B} (p : mappingSpace a b ⟶ mappingSpace v w)
    (hp : Mot.WeakEquivalence p) (h : SmallMapping.{u+1,u} v w) :
    SmallMapping.{u+1,u} a b := by
  have := mappingKan a b
  have := mappingKan v w
  have h' := (MotKan.weakIso p).mp hp
  constructor
  · have := h.1
    exact small_of_injective h'.1.injective
  intro n z
  have := h.2 n (p.app _ z)
  exact small_of_injective (h'.2 n z).injective

lemma smallReflected (h : Reflects s L R) (x : Vertex C) (y : Vertex D)
    (hs : SmallMapping.{u+1,u} x (R.app _ y)) :
    SmallMapping.{u+1,u} (L.app _ x) y := by
  obtain ⟨hr,_,η,_,_,hu⟩ := h
  obtain ⟨p,_,hp⟩ := hr (L.app _ x) y
  obtain ⟨q,_,hq,_⟩ := hu x y
  exact smallOfWeak p hp (smallOfWeak q hq hs)

lemma generatedImage (h : Reflects s L R) (hl : PreservesFiltered L)
    {P : Vertex C → Prop} (hg : Generated C P)
    (size : MotCompactSize.expected.{u}) (hk : ∀ x, P x → Compact.{u+1,u} x) :
    Generated D (Image P L) := by
  obtain ⟨G,hG,hsmall,hP,hg⟩ := hg
  refine ⟨L.app _ '' G, inferInstance, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ y _
    apply smallReflected h x y
    obtain ⟨J,hJ,hf,f,hfG,c,hc,he⟩ := hg (R.app _ y)
    rw [← he]
    exact size hJ hf x (hk x (hP x hx)) f c hc (fun j => hsmall x hx _ (hfG j))
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hP _ hx,rfl⟩
  intro y
  obtain ⟨J,hJ,hf,f,hg,c,hc,he⟩ := hg (R.app _ y)
  obtain ⟨d,hd,hu⟩ := hl J hJ hf f c hc
  refine ⟨J,hJ,hf,f ≫ L,fun j => ⟨_,hg j,rfl⟩,moveColimit _ d hu y ?_⟩
  have ha : apex (f ≫ L) d = L.app _ (apex f c) := hd.1
  rw [ha,he]
  exact (counitIso h y).some

lemma conclusionImage (h : Reflects s L R) (hl : PreservesFiltered L)
    {P : Vertex C → Prop} (hc : Conclusion C P)
    (hd : HasSmallColimits.{u+1,u} D)
    (size : MotCompactSize.expected.{u})
    (hk : ∀ x : Vertex C, Compact.{u+1,u} x → Compact.{u+1,u} (L.app _ x)) :
    Conclusion D (Image P L) := by
  apply conclusionOfGenerated hd (generatedImage h hl hc.2.1 size hc.2.2.1)
  rintro _ ⟨x,hx,rfl⟩
  exact hk _ (hc.2.2.1 _ hx)
end Reflection

section Presheaf
variable {B : SSet.{u+1}}

lemma presheafColimits (h : Small.{u} B.N) :
    HasSmallColimits.{u+1,u} (presheaves B) :=
  (MotMapping.pointwise B.op (small_of_injective (N.opEquiv (X := B)).injective)).2.1

end Presheaf

section FiniteSubsets
variable {K : SSet.{u+1}} {P : Type (u+1)} [PartialOrder P]
open Opposite

lemma finiteBelow (K : SSet.{u+1}) :
    Mot.Filtered.Below Cardinal.aleph0.{u} K ↔ K.Finite := by
  unfold Mot.Filtered.Below
  rw [Cardinal.lift_aleph0,Cardinal.lift_lt_aleph0,Cardinal.mk_lt_aleph0_iff]
  exact ⟨fun h => ⟨h⟩,fun h => h.finite⟩

lemma boundedCocone (f : K ⟶ nerve P) (y : P)
    (h : ∀ k : Vertex K, nerveEquiv (f.app _ k) ≤ y) :
    Nonempty (Vertex (cocones f)) := by
  let values (m : SimplexCategoryᵒᵖ) (z : (Δ[1] ⊗ K).obj m) (i : Fin (m.unop.len+1)) :=
    if stdSimplex.asOrderHom z.1 i = 0 then (f.app _ z.2).obj i else y
  have mono (m : SimplexCategoryᵒᵖ) (z : (Δ[1] ⊗ K).obj m) : Monotone (values m z) := by
    have bound (i : Fin (m.unop.len+1)) : (f.app _ z.2).obj i ≤ y := by
      let a := (SimplexCategory.const ⦋0⦌ m.unop i).op
      have b := h (K.map a z.2)
      rw [NatTrans.naturality_apply] at b
      exact b
    intro i j hij
    dsimp only [values]
    split_ifs with hi hj hj
    · exact leOfHom ((f.app _ z.2).map (homOfLE hij))
    · exact bound i
    · exact (hi (le_antisymm ((stdSimplex.asOrderHom z.1).monotone hij |>.trans hj.le)
        (Fin.zero_le _))).elim
    · exact le_rfl
  let H : Δ[1] ⊗ K ⟶ nerve P := {
    app := fun m => ↾fun z => (mono m z).functor
    naturality := by
      intro m n a
      ext z i
      change values n ((Δ[1] ⊗ K).map a z) i = values m z (a.unop.toOrderHom i)
      dsimp only [values]
      change (if _ then (f.app _ (K.map a z.2)).obj i else y) = _
      rw [NatTrans.naturality_apply]
      rfl }
  let b : Vertex (nerve P) := nerveEquiv.symm y
  have s : MappingCore.atEnd 0 K ≫ H = f := by
    ext m z
    rfl
  have t : MappingCore.atEnd 1 K ≫ H = SSet.const b := by
    ext m z
    rfl
  let l : Vertex (Mapping Δ[1] (Mapping K (nerve P))) := Named (curry ((β_ _ _).hom ≫ H))
  have side (i : Fin 2) : (evalAt _ 1 i).app _ l = Named (MappingCore.atEnd i K ≫ H) := by
    let w := curry ((β_ K Δ[1]).hom ≫ H)
    have e : w.app _ (stdSimplex.obj₀Equiv.symm i) = Named (MappingCore.atEnd i K ≫ H) := by
      have q : atVertex 1 i ≫ w = name (MappingCore.atEnd i K ≫ H) := by
        apply uncurry_injective
        unfold w
        rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
        rfl
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋0⦌)) PUnit.unit
      unfold atVertex at eq
      simpa [Named] using eq
    exact (evaluateNamed w (stdSimplex.obj₀Equiv.symm i)).trans e
  refine ⟨⟨(b,l),Prod.ext ?_ ?_⟩⟩
  · change Named f = (evalAt _ 1 0).app _ l
    rw [side,s]
  · change (diagonal K _).app _ b = (evalAt _ 1 1).app _ l
    rw [side,t,diagonalNamed]

abbrev Pieces (K : SSet.{u+1}) := { A : K.Subcomplex // SSet.Finite A }

lemma piecesSmall (h : Small.{u} K.N) : Small.{u} (Pieces K) := by
  have hs := MotMappingExistence.smallLevels h
  have : ∀ m, Small.{u} (Set (K.obj m)) := fun m => by
    have := hs m
    infer_instance
  apply small_of_injective (f := fun A : Pieces K => A.val.obj)
  intro A B e
  exact Subtype.ext (Subfunctor.ext e)

lemma nerveSmall (hp : Small.{u} P) : Small.{u} (nerve P).N := by
  have : ∀ n : ℕ, Small.{u} ((nerve P) _⦋n⦌) :=
    fun n => small_of_injective (f := fun a : (nerve P) _⦋n⦌ => a.obj)
      (fun _ _ e => nerve.ext_of_isThin e)
  apply small_of_injective (f := fun a : (nerve P).N =>
    (⟨a.dim,a.simplex⟩ : Σ n : ℕ, (nerve P) _⦋n⦌))
  rintro a b e
  induction a using N.induction with
  | mk n x =>
    induction b using N.induction with
    | mk m y =>
      obtain ⟨rfl,h⟩ := Sigma.mk.inj e
      have w : x = y := Subtype.ext (eq_of_heq h)
      subst y
      rfl

lemma piecesFiltered (K : SSet.{u+1}) :
    FilteredAt Cardinal.aleph0.{u} (nerve (Pieces K)) := by
  refine ⟨inferInstance,?_⟩
  intro A hA f
  have := (finiteBelow A).mp hA
  let R (a : Vertex A) := (nerveEquiv (f.app _ a)).val
  have hR : SSet.Finite (⨆ a, R a :) :=
    (finite_iSup_iff R).mpr (fun a => (nerveEquiv (f.app _ a)).property)
  exact boundedCocone f ⟨_,hR⟩ (fun a => le_iSup R a)

end FiniteSubsets

section Representatives
/-- Record a natural number on every restriction. Reading at the identity
recovers the code of the given simplex. -/
def labels : SSet.{u+1} where
  obj n := ∀ m : SimplexCategoryᵒᵖ, (n ⟶ m) → ULift.{u+1} ℕ
  map {_ _} f := ↾fun x m g => x m (f ≫ g)
  map_id := by intros; ext x m g; simp
  map_comp := by intros; ext x m g; simp

lemma labelsSmall : Small.{u} labels.{u}.N := by
  have : ∀ n : ℕ, Small.{u} (labels.{u} _⦋n⦌) := by
    intro n
    change Small.{u} (∀ m : SimplexCategoryᵒᵖ, (Opposite.op ⦋n⦌ ⟶ m) → ULift.{u+1} ℕ)
    infer_instance
  apply small_of_injective (f := fun a : labels.{u}.N =>
    (⟨a.dim,a.simplex⟩ : Σ n : ℕ, labels.{u} _⦋n⦌))
  intro a b e
  rw [N.ext_iff, S.ext_iff']
  obtain ⟨h,k⟩ := Sigma.mk.inj e
  exact ⟨h, by cases a; cases b; cases h; exact eq_of_heq k⟩

lemma encodeFinite (K : SSet.{u+1}) [K.Finite] :
    ∃ A : Pieces labels.{u}, Nonempty (K ≅ A.val.toSSet) := by
  let code (m : SimplexCategoryᵒᵖ) := @Fintype.equivFin (K.obj m) (Fintype.ofFinite _)
  let p : K ⟶ labels.{u} := {
    app := fun n => ↾fun x m f => ULift.up (code m (K.map f x)).val
    naturality := by
      intro n m f
      ext x
      funext r g
      apply ULift.ext
      change (code r (K.map g (K.map f x))).val = (code r (K.map (f ≫ g) x)).val
      rw [K.map_comp]; rfl }
  have : Mono p := by
    constructor
    intro T a b e
    ext n x
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app e n) x
    have h := congrArg (fun v : labels.{u}.obj n => (v n (𝟙 n)).down) he
    change (code n (K.map (𝟙 n) (a.app _ x))).val = (code n (K.map (𝟙 n) (b.app _ x))).val at h
    rw [K.map_id] at h
    exact (code n).injective (Fin.ext h)
  exact ⟨⟨Subcomplex.range p,inferInstance⟩,⟨asIso (Subcomplex.toRange p)⟩⟩

variable {B C : SSet.{u+1}}

abbrev Shapes (B : SSet.{u+1}) := Σ A : Pieces labels.{u}, A.val.toSSet ⟶ B

lemma shapeSmall (hB : Small.{u} B.N) : Small.{u} (Shapes B) := by
  have := piecesSmall labelsSmall.{u}
  have hb := MotMappingExistence.smallLevels hB
  have hs (A : Pieces labels.{u}) : Small.{u} (A.val.toSSet ⟶ B) := by
    have := A.property
    have : ∀ n, Small.{u} (A.val.toSSet.obj n) := fun n => by infer_instance
    apply small_of_injective (f := fun f : A.val.toSSet ⟶ B =>
      fun n => fun x => f.app n x)
    intro a b e
    ext m x
    exact congrFun (congrFun e m) x
  unfold Shapes
  infer_instance

/-- A small set of chosen finite colimits. Every finite diagram in B
is represented up to an isomorphism of indexing simplicial sets. -/
lemma finiteGenerators (hB : Small.{u} B.N) (hc : HasSmallColimits.{u+1,u} C)
    (j : B ⟶ C) :
    ∃ G : Set (Vertex C), Small.{u} G ∧ (∀ x ∈ G, FiniteColimitOf j x) ∧
      ∀ (K : SSet.{u+1}) [K.Finite] (f : K ⟶ B),
        ∃ (A : SSet.{u+1}) (e : A ≅ K) (c : Vertex (cocones (e.hom ≫ f ≫ j))),
          IsColimit _ c ∧ apex _ c ∈ G := by
  have := shapeSmall hB
  have existsCol (a : Shapes B) : ∃ c, IsColimit (a.2 ≫ j) c := by
    have := a.1.property
    exact hc _ (by infer_instance) _
  choose col hcol using existsCol
  let F (a : Shapes B) := apex _ (col a)
  refine ⟨Set.range F,inferInstance,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,(finiteBelow _).mpr a.1.property,a.2 ≫ j,
      fun k => ⟨a.2.app _ k,rfl⟩,col a,hcol a,rfl⟩
  intro K _ f
  obtain ⟨A,⟨e⟩⟩ := encodeFinite K
  refine ⟨A.val.toSSet,e.symm,?_⟩
  rw [← Category.assoc]
  let a : Shapes B := ⟨A,e.inv ≫ f⟩
  exact ⟨col a,hcol a,⟨a,rfl⟩⟩
end Representatives

section Reindex
open Comparison Mot.MappingUniversal MotMappingPointwise
variable {A B C J K : SSet.{u}}

lemma initialIso (e : A ≅ B) (x : Vertex A) (h : Universal 0 x) :
    Universal 0 (e.hom.app _ x) := by
  change ∀ y, Contractible (mappingSpace (e.hom.app _ x) y)
  intro y n a
  let d := a ≫ forgetEndpoints _ _
  have l : (d ≫ act e.inv) ≫ src A = SSet.const x := by
    rw [src,ev]
    change (d ≫ src B) ≫ _ = _
    rw [show d ≫ src B = _ from (mem a).1,← const_comp,Category.assoc,e.hom_inv_id,Category.comp_id]
  have r : (d ≫ act e.inv) ≫ tgt A = SSet.const (e.inv.app _ y) := by
    rw [tgt,ev]
    change (d ≫ tgt B) ≫ _ = _
    rw [show d ≫ tgt B = _ from (mem a).2,const_comp]
  obtain ⟨b,bs,bt,hb⟩ := extendFixed (h (e.inv.app _ y)) _ l r
  refine ⟨restrictTo (b ≫ act e.hom) ?_ ?_,mapExt ?_⟩
  · rw [src,ev]; exact (congrArg (· ≫ e.hom) bs).trans (const_comp _ _)
  · rw [tgt,ev]
    change (b ≫ tgt A) ≫ _ = _
    rw [bt]
    change SSet.const (e.inv.app _ y) ≫ e.hom = _
    rw [← const_comp,Category.assoc,e.inv_hom_id,Category.comp_id]
  · change ∂Δ[n].ι ≫ b ≫ act e.hom = d
    rw [← Category.assoc,hb,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,
      e.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]

lemma pathsRound {f g : A ⟶ B} {h k : A ⟶ C} (p : B ⟶ C) (q : C ⟶ B)
    (s : 𝟙 A ≫ h = f ≫ p) (t : 𝟙 A ≫ k = g ≫ p)
    (s' : 𝟙 A ≫ f = h ≫ q) (t' : 𝟙 A ≫ g = k ≫ q)
    (hp : p ≫ q = 𝟙 _) :
    mapPaths (𝟙 A) p s t ≫ mapPaths (𝟙 A) q s' t' = 𝟙 _ := by
  apply over_ext
  · change (base f g ≫ 𝟙 A) ≫ 𝟙 A = 𝟙 _ ≫ base f g
    simp
  · change (leg f g ≫ act p) ≫ act q = 𝟙 _ ≫ leg f g
    rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,hp,
      CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

lemma preFixed (f : J ⟶ C) (a : K ⟶ J) :
    𝟙 C ≫ fixedDiagram (a ≫ f) = fixedDiagram f ≫ (pre a).app C := by
  rw [Category.id_comp,fixedDiagram,fixedDiagram,Category.assoc,name,name,curry_pre_app]
  rfl

lemma preDiag (C : SSet.{u}) (a : K ⟶ J) :
    𝟙 C ≫ diagonal K C = diagonal J C ≫ (pre a).app C := by
  rw [Category.id_comp,diagonal,diagonal,curry_pre_app]
  rfl

lemma colimitReindex (e : K ≅ J) (f : J ⟶ C)
    (c : Vertex (cocones (e.hom ≫ f))) (hc : IsColimit _ c) :
    ∃ d : Vertex (cocones f), IsColimit _ d ∧ apex f d = apex _ c := by
  have s : 𝟙 C ≫ fixedDiagram f = fixedDiagram (e.hom ≫ f) ≫ (pre e.inv).app C := by
    have q := preFixed (e.hom ≫ f) e.inv
    rwa [e.inv_hom_id_assoc] at q
  let E : cocones (e.hom ≫ f) ≅ cocones f :=
    ⟨mapPaths (𝟙 _) _ s (preDiag C e.inv),
      mapPaths (𝟙 _) _ (preFixed f e.hom) (preDiag C e.hom),
      pathsRound _ _ _ _ _ _ (by rw [← NatTrans.comp_app,← pre_map,e.hom_inv_id,pre_id]; rfl),
      pathsRound _ _ _ _ _ _ (by rw [← NatTrans.comp_app,← pre_map,e.inv_hom_id,pre_id]; rfl)⟩
  exact ⟨_,initialIso E c hc,rfl⟩
end Reindex

section Assembly
variable {B C : SSet.{u+1}}

lemma generatorsOnOriginalShapes (hB : Small.{u} B.N) (hc : HasSmallColimits.{u+1,u} C)
    (j : B ⟶ C) :
    ∃ G : Set (Vertex C), Small.{u} G ∧ (∀ x ∈ G, FiniteColimitOf j x) ∧
      ∀ (K : SSet.{u+1}) [K.Finite] (f : K ⟶ B),
        ∃ c : Vertex (cocones (f ≫ j)), IsColimit _ c ∧ apex _ c ∈ G := by
  obtain ⟨G,hs,hg,h⟩ := finiteGenerators hB hc j
  refine ⟨G,hs,hg,?_⟩
  intro K _ f
  obtain ⟨A,e,c,hc',hx⟩ := h K f
  obtain ⟨d,hd,he⟩ := colimitReindex e (f ≫ j) c hc'
  exact ⟨d,hd,he.symm ▸ hx⟩

/-- The assembly condition on a filtered union. The chosen apices
are prescribed so that all the presentations can use the same small set. -/
def Assembles (C : SSet.{u+1}) : Prop :=
  ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (f : K ⟶ C) (c : Vertex (cocones f)),
    IsColimit f c →
    ∀ d : ∀ A : Pieces K, Vertex (cocones (A.val.ι ≫ f)),
      (∀ A, IsColimit _ (d A)) →
      ∃ r : nerve (Pieces K) ⟶ C,
        (∀ i : Vertex (nerve (Pieces K)), r.app _ i = apex _ (d (nerveEquiv i))) ∧
          ∃ t, IsColimit r t ∧ apex r t = apex f c

lemma denseGeneration (hB : Small.{u} B.N) (hc : HasSmallColimits.{u+1,u} C)
    (j : B ⟶ C) (hd : dense.{u,u+1} j) (ha : Assembles C)
    (hl : ∀ x y : Vertex C, SmallMapping.{u+1,u} x y) :
    Generated C (FiniteColimitOf j) := by
  obtain ⟨G,hs,hg,h⟩ := generatorsOnOriginalShapes hB hc j
  refine ⟨G,hs,fun x _ y _ => hl x y,hg,?_⟩
  intro y
  obtain ⟨K,hK,_,q,_,c,hc',_,hu⟩ := hd y
  let f : K ⟶ B := q ≫ Mot.MappingUniversal.base j (SSet.const y)
  have localCol (A : Pieces K) :
      ∃ d : Vertex (cocones (A.val.ι ≫ f ≫ j)), IsColimit _ d ∧ apex _ d ∈ G := by
    have := A.property
    rw [← Category.assoc]
    exact h _ (A.val.ι ≫ f)
  choose d hlim hmem using localCol
  obtain ⟨r,hr,t,ht,he⟩ := ha K hK (f ≫ j) c hu d hlim
  exact ⟨_,nerveSmall (piecesSmall hK),piecesFiltered K,r,
    fun i => by rw [hr]; exact hmem _,t,ht,he.trans hc'⟩
end Assembly

section Transfer
open Comparison Mot.MappingUniversal MotYonedaFree.Restriction
variable {A B : SSet.{u+1}} [A.Quasicategory] [B.Quasicategory]

/-- Suppose maps from x are represented, after applying F, by precomposition
with the indicated arrow from y. Transfer the comparison along the *given*
image cocone, using descent on the total spaces of incoming arrows. -/
lemma compactOfUniversal (F : A ⟶ B) (x : Vertex A) (y : Vertex B)
    (s : Vertex (Arr B)) (h : UniversalElement F y s x)
    (hf : PreservesFiltered F) (hy : Compact.{u+1,u} y) :
    Compact.{u+1,u} x := by
  intro J hJ hj f c hc
  obtain ⟨d,hd,hd'⟩ := hf J hJ hj f c hc
  obtain ⟨hs,ht⟩ := universalEnds F y s h
  obtain ⟨D⟩ := evaluationData F y s x f hs ht
  have w := Descent.totalComparison x y f (f ≫ F) D.total D.over
    (evaluationFibers F y s h D)
  obtain ⟨e,t,he,l,r,m⟩ := h (apex f c)
  exact transfer F y s D w e t he l r m d hd (hy J hJ hj _ d hd')

omit [B.Quasicategory] in
lemma compactByEvaluation (point : Mot.CompactPoint.Expected.compactPoint.{u})
    (hB : Small.{u} B.N) (j : B ⟶ presheaves B) (hj : represents j)
    (b : Vertex B) : Compact.{u+1,u} (j.app _ b) := by
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := inferInstance
  obtain ⟨t,ht,s,_,_,_,h⟩ := hj
  let v : Vertex B.op := SSet.opObjEquiv.symm b
  let ev := Diagram.evaluate Spaces.{u} v
  refine compactOfUniversal ev _ t (s 0 (B.σ 0 b)) ?_ ?_ (point t ht)
  · intro X
    obtain ⟨e,p,_,he,_,_,l,r,m⟩ := h b X
    exact ⟨e,p,he,l,r,m⟩
  intro J hJ _ f c hc
  have hop : Small.{u} B.op.N := small_of_injective (N.opEquiv (X := B)).injective
  exact (((MotMapping.pointwise B.op hop).2.2 J hJ f).2 c).mp hc v

lemma compactByReflection
    {I : Type u} {s : I → Vertex (Arr A)} {L : A ⟶ B} {R : B ⟶ A}
    (h : Reflects s L R) (hr : PreservesFiltered R)
    (x : Vertex A) (hx : Compact.{u+1,u} x) : Compact.{u+1,u} (L.app _ x) := by
  obtain ⟨full,_,η,_,_,hu⟩ := h
  refine compactOfUniversal R _ x (η.app _ x) ?_ hr hx
  intro z
  obtain ⟨e,he,we⟩ := full (L.app _ x) z
  obtain ⟨g,t,wg,h₂,h₀,h₁⟩ := hu x z
  refine ⟨e ≫ g,e ≫ t,Point.weakBoth we wg,?_,?_,?_⟩
  · rw [Category.assoc,h₂,comp_const]
  · rw [Category.assoc,h₀]; exact he
  · rw [Category.assoc,h₁,Category.assoc]
end Transfer

/-- Compact generation by finite colimits of representables, with a small
choice of generators independent of the presheaf being presented. -/
theorem presheaf_conditional
    (assembly : Mot.CompactAssembly.Expected.assemble.{u})
    (point : Mot.CompactPoint.Expected.compactPoint.{u}) :
    Mot.CompactGeneration.Expected.presheaf.{u} := by
  intro B _ hs
  obtain ⟨j,hr,hf,hd,_⟩ := MotYoneda.yoneda.{u,u} B hs
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves B).Quasicategory := inferInstance
  have hj := compactByEvaluation point hs j hr
  have hc := presheafColimits hs
  have hg := denseGeneration hs hc j hd (assembly B hs) (presheafSmall hs)
  exact ⟨j,hr,hf,hd,hj,conclusionOfGenerated hc hg
    (finiteCompact MotFiltered.compactClosure.{u+1,u} hc j hj)⟩

section Locality
open Comparison Mot.MappingUniversal MotYonedaFree.Restriction
open MotYonedaFree.Interchange (Evaluated legEnds paste)
variable {A J : SSet.{u+1}} [A.Quasicategory] {x y : Vertex A} {s : Vertex (Arr A)}
  {f : J ⟶ A}

/-- Locality at the values of f suffices for precomposition to give a weak
equivalence on the total spaces. No condition on the apex is used here. -/
lemma localTotal (D : EvaluationData (𝟙 A) y s x f)
    (h : ∀ j : Vertex J, Orthogonal y x (f.app _ j) s) :
    Mot.WeakEquivalence D.total := by
  apply Descent.totalComparison x y f f D.total D.over
  intro j
  let a := atIndex x f j
  let b : mappingSpace x (f.app _ j) ⟶ Evaluated y f := a ≫ D.total
  have w : b ≫ base _ _ = SSet.const j := congrArg (a ≫ ·) D.over
  let e := restrictTo (b ≫ leg _ _)
    ((endsOf b).1.trans (comp_const _ _))
    ((endsOf b).2.trans (by rw [w,SSet.const_comp] : _ = SSet.const (f.app _ j)))
  refine ⟨e,over_ext w.symm rfl,?_⟩
  obtain ⟨p,t,hp,l,r,m⟩ := h j
  have := mappingKan x (f.app _ j)
  apply MotYonedaFree.Transport.comparisonWeak hp t (a ≫ D.triangles) m
  · rw [Category.assoc,D.diag]; rfl
  · rw [l,Category.assoc,D.left,comp_const]
  · rw [r,Category.assoc a,D.right,act,CategoryTheory.Functor.map_id,Category.comp_id]
    rfl

/-- Paste the triangles for precomposition with the cocone triangles.
Forgetting the composite is trivial on both sides, so the induced map on
triangles is a weak equivalence whenever precomposition is one over f. -/
lemma localTriangles (c : Vertex (cocones f))
    (D : EvaluationData (𝟙 A) y s x f) (w : Mot.WeakEquivalence D.total)
    (u : triangles x f c ⟶ mappingSpace x (apex f c))
    (hu : u ≫ forgetEndpoints _ _ = compositeEdge x f c)
    (t : mappingSpace x (apex f c) ⟶ Tri A)
    (l : t ≫ edgeRestriction A 2 = SSet.const s)
    (r : t ≫ edgeRestriction A 0 = forgetEndpoints _ _) :
    ∃ j : triangles x f c ⟶ triangles y f c, Mot.WeakEquivalence j ∧
      j ≫ compositeEdge y f c = (u ≫ t) ≫ edgeRestriction A 1 := by
  let a := incoming x f c (legEnds f c).1
  obtain ⟨z,z₂,z₀,z₁⟩ := paste (triMap x f c) (u ≫ t) (a ≫ D.triangles)
    (by rw [Category.assoc,r,hu]; rfl)
    (by rw [Category.assoc,D.right,act,CategoryTheory.Functor.map_id,Category.comp_id]; rfl)
    (by rw [Category.assoc,l,comp_const,Category.assoc,D.left,comp_const])
  rw [Category.assoc,D.diag,← Category.assoc] at z₂
  have hs : (z ≫ edgeRestriction A 2) ≫ src A = SSet.const y := by
    rw [z₂]
    exact (endsOf (a ≫ D.total)).1.trans (comp_const _ _)
  have ht : z ≫ edgeRestriction A 0 = idx x f c ≫ legs f c :=
    z₀.trans (triConditions x f c (𝟙 _)).2
  let j := makeTri y f c (idx x f c) z hs ht
  refine ⟨j,(testsWeak _).mp ?_,z₁⟩
  have eq : j ≫ incoming y f c (legEnds f c).1 = a ≫ D.total := by
    apply over_ext
    · change idx x f c = (a ≫ D.total) ≫ base _ _
      rw [Category.assoc,D.over]; rfl
    · exact z₂
  apply Tests.cancel (testsTrivial (incomingTrivial y f c (legEnds f c).1))
  rw [eq]
  exact (testsTrivial (incomingTrivial _ _ _ _)).comp ((testsWeak _).mpr w)

/-- If both endpoints preserve the diagram, its apex inherits the
orthogonality test from the diagram values. -/
lemma orthogonalApex (hs : (src A).app _ s = y) (ht : (tgt A).app _ s = x)
    (c : Vertex (cocones f)) (h : ∀ j : Vertex J, Orthogonal y x (f.app _ j) s)
    (hx : PreservesAt x f c) (hy : PreservesAt y f c) :
    Orthogonal y x (apex f c) s := by
  obtain ⟨D⟩ := evaluationData (𝟙 A) y s x f hs ht
  let a := forgetEndpoints x (apex f c)
  have ha := Mot.MappingUniversal.mem (𝟙 (mappingSpace x (apex f c)))
  simp only [Category.id_comp] at ha
  obtain ⟨t,l,r⟩ := Comparison.compose (SSet.const s) a
    (by rw [SSet.const_comp,ht]; exact ha.1.symm)
  let e : mappingSpace x (apex f c) ⟶ mappingSpace y (apex f c) :=
    restrictTo (t ≫ edgeRestriction A 1)
      (by rw [(faceEnds t).1,l,SSet.const_comp,hs])
      (by rw [(faceEnds t).2.1,r]; exact ha.2)
  refine ⟨e,t,?_,l,r,rfl⟩
  obtain ⟨u,hu,wu⟩ := hx
  obtain ⟨v,hv,wv⟩ := hy
  obtain ⟨j,wj,hj⟩ := localTriangles c D (localTotal D h) u hu t l r
  have eq : j ≫ v = u ≫ e := by
    apply mapExt
    rw [Category.assoc,hv,hj,Category.assoc]; rfl
  apply Point.weakAfter wu
  rw [← eq]
  exact Point.weakBoth wj wv

lemma localClosure {I : Type u} (s : I → Vertex (Arr A))
    (hs : ∀ i (k : Fin 2), Compact.{u+1,u} ((evalAt A 1 k).app _ (s i)))
    (hJ : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J)
    (f : J ⟶ A) (hl : ∀ j : Vertex J, Local s (f.app _ j))
    (c : Vertex (cocones f)) (hc : IsColimit f c) : Local s (apex f c) := by
  intro i
  exact orthogonalApex rfl rfl c (fun j => hl j i)
    (hs i 1 J hJ hf f c hc) (hs i 0 J hJ hf f c hc)
end Locality

/-- A reflection at maps between compact objects preserves compactness.
The local objects are generated by the images of the original generators. -/
theorem localization_conditional
    (reflection : Mot.CompactReflection.Expected.{u})
    (size : MotCompactSize.expected.{u}) :
    Mot.CompactGeneration.Expected.localization.{u} := by
  intro C D _ _ P hC I s hs L R h
  obtain ⟨η,h₀,h₁,hu⟩ := h.2.2
  obtain ⟨hd,hl,hr⟩ := reflection C D hC.1.2 L R h.1 η h₀ h₁ hu
  have hR : PreservesFiltered R := by
    apply hr
    intro J hJ hf f c hc
    apply (h.2.1 _).mp
    refine localClosure s hs hJ hf (f ≫ R) ?_ c hc
    intro j
    exact (h.2.1 _).mpr ⟨f.app _ j,⟨Iso.refl _⟩⟩
  have hL : PreservesFiltered L := fun J hJ _ => hl J hJ
  have hk := compactByReflection h hR
  exact ⟨hR,conclusionImage h hL hC hd size hk,hk⟩

end GeoVolumeTwo.MotCompact

universe v8_closure_215c29e871851169_u0
theorem _root_.«GeoVolumeTwo».«MotCompact».«localization» : _root_.«GeoVolumeTwo».«Mot».«CompactGeneration».«Expected».«localization».{v8_closure_215c29e871851169_u0} :=
  @_root_.«GeoVolumeTwo».«MotCompact».«localization_conditional».{v8_closure_215c29e871851169_u0} (@_root_.«GeoVolumeTwo».«MotCompactReflection».«reflection».{v8_closure_215c29e871851169_u0}) (@_root_.«GeoVolumeTwo».«MotCompactSize».«smallMapping».{v8_closure_215c29e871851169_u0})
theorem _root_.«GeoVolumeTwo».«MotCompact».«presheaf» : _root_.«GeoVolumeTwo».«Mot».«CompactGeneration».«Expected».«presheaf».{v8_closure_215c29e871851169_u0} :=
  @_root_.«GeoVolumeTwo».«MotCompact».«presheaf_conditional».{v8_closure_215c29e871851169_u0} (@_root_.«GeoVolumeTwo».«MotCompactAssembly».«assemble».{v8_closure_215c29e871851169_u0}) (@_root_.«GeoVolumeTwo».«Mot».«CompactPoint».«compactPoint».{v8_closure_215c29e871851169_u0})
