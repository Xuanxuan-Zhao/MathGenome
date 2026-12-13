import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentConeTools
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDetection
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Functor.Currying

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCoherentDetection
open Mot MotSite MotGerms Mot.Motivic SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Index
variable {I : Type (u+1)} [Category.{u} I] {K : SSet.{u+1}}
variable (f : K ⟶ (nerve I).op)

def objects [K.Finite] : Finset I := by
  classical
  exact (Set.finite_range (fun z : Vertex K => (opObjEquiv (f.app _ z)).obj 0)).toFinset

lemma face {m n : SimplexCategory} (z : K.obj (op m)) (a : n ⟶ m) :
    opObjEquiv (f.app (op n) (K.map (SimplexCategory.rev.map a).op z)) =
      (nerve I).map a.op (opObjEquiv (f.app _ z)) := by
  have e := NatTrans.naturality_apply f (SimplexCategory.rev.map a).op z
  refine (congrArg opObjEquiv e).trans ?_
  exact congrArg (fun b : n ⟶ m => (nerve I).map b.op (opObjEquiv (f.app _ z))) (SimplexCategory.rev_map_rev_map a)

lemma mem [K.Finite] {n : SimplexCategoryᵒᵖ} (z : K.obj n) (i : Fin (n.unop.len+1)) :
    (opObjEquiv (f.app _ z)).obj i ∈ objects f := by
  classical
  unfold objects
  rw [Set.Finite.mem_toFinset]
  refine ⟨K.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ n.unop i)).op z, ?_⟩
  dsimp only
  rw [face f z (SimplexCategory.const ⦋0⦌ n.unop i)]
  rfl

abbrev Arrows (O : Finset I) := Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y

def arrows [K.Finite] : Finset (Arrows (objects f)) := by
  classical
  exact (Set.finite_range (fun z : K _⦋1⦌ =>
    (⟨_,_,mem f z 0,mem f z 1,(opObjEquiv (f.app _ z)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩ :
      Arrows (objects f)))).toFinset

variable [K.Finite] [IsCofiltered I]
abbrev point := IsCofiltered.inf (objects f) (arrows f)
omit [IsCofiltered I] in
lemma pack {x y : (nerve I) _⦋1⦌} (e : x = y)
    (a : x.obj 0 ∈ objects f) (b : x.obj 1 ∈ objects f)
    (c : y.obj 0 ∈ objects f) (d : y.obj 1 ∈ objects f) :
    (⟨_,_,a,b,x.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩ : Arrows (objects f)) =
    ⟨_,_,c,d,y.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩ := by subst y; rfl

def raised {n : ℕ} (A : Fin (n+1) ⥤ I)
    (h : ∀ i, A.obj i ∈ objects f)
    (w : ∀ i j (a : i ⟶ j), IsCofiltered.infTo _ (arrows f) (h i) ≫ A.map a =
      IsCofiltered.infTo _ (arrows f) (h j)) : Fin (n+1) ⥤ Under (point f) where
  obj i := Under.mk (IsCofiltered.infTo _ (arrows f) (h i))
  map {i j} a := Under.homMk (A.map a) (w i j a)

def chain {n : SimplexCategoryᵒᵖ} (z : K.obj n) :
    Fin (n.unop.len+1) ⥤ Under (point f) :=
  raised f (opObjEquiv (f.app _ z)) (mem f z) (by
    intro i j a
    apply IsCofiltered.infTo_commutes
    unfold arrows
    rw [Set.Finite.mem_toFinset]
    let t := SimplexCategory.mkOfLe i j (leOfHom a)
    refine ⟨K.map (SimplexCategory.rev.map t).op z, ?_⟩
    exact pack f (face f z t) _ _ (mem f z i) (mem f z j))

lemma raised_eq {n} {A B : Fin (n+1) ⥤ I} (e : A = B) (h w h' w') :
    raised f A h w = raised f B h' w' := by subst B; rfl

def liftDiagram : K ⟶ (nerve (Under (point f))).op where
  app _ := ↾fun z => opObjEquiv.symm (chain f z)
  naturality := by
    intro m n a
    ext z
    apply opObjEquiv.injective
    let g := (SimplexCategory.toCat.map (SimplexCategory.rev.map a.unop)).toFunctor
    have e : opObjEquiv (f.app _ (K.map a z)) = g ⋙ opObjEquiv (f.app _ z) :=
      congrArg opObjEquiv (NatTrans.naturality_apply f a z)
    exact raised_eq f e _ _ (fun i => mem f z (g.obj i)) (by
      intro i j b
      exact Under.w ((chain f z).map (g.map b)))

def contraction (y : I) : Fin 2 × Under y ⥤ I :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (show (Functor.const (Under y)).obj y ⟶ Under.forget y from
      {app := fun a => a.hom, naturality := by intro X Y g; exact (Category.id_comp _).trans (Under.w g).symm}))

def prism (y : I) : Δ[1] ⊗ (nerve (Under y)).op ⟶ (nerve I).op where
  app n := ↾fun z => opObjEquiv.symm
    (((SimplexCategory.rev.map (stdSimplex.objEquiv z.1)).toOrderHom.monotone.functor.prod'
      (opObjEquiv z.2)) ⋙ contraction y)
  naturality := by
    intro m n a
    ext z
    apply opObjEquiv.injective
    have e : SimplexCategory.rev.map (stdSimplex.objEquiv ((Δ[1] : SSet.{u+1}).map a z.1)) =
        SimplexCategory.rev.map a.unop ≫ SimplexCategory.rev.map (stdSimplex.objEquiv z.1) :=
      SimplexCategory.rev.map_comp _ _
    exact congrArg (fun b : n.unop ⟶ ⦋1⦌ =>
      (b.toOrderHom.monotone.functor.prod'
        (opObjEquiv ((nerve (Under y)).op.map a z.2))) ⋙ contraction y) e

def homotopy : Δ[1] ⊗ K ⟶ (nerve I).op :=
  (Δ[1] ◁ liftDiagram f) ≫ prism _

lemma start : MappingCore.atEnd 0 K ≫ homotopy f = f := by
  ext m z
  apply opObjEquiv.injective
  apply Functor.hext
  · intro i; rfl
  · intro i j a
    exact heq_of_eq (Category.id_comp ((opObjEquiv (f.app _ z)).map a))

lemma finish : MappingCore.atEnd 1 K ≫ homotopy f =
    SSet.const (opObjEquiv.symm (nerveEquiv.symm (point f))) := by
  ext m z
  apply opObjEquiv.injective
  apply Functor.hext
  · intro i; rfl
  · intro i j a
    exact heq_of_eq (Category.id_comp (𝟙 (point f)))

open MotMappingCore
lemma hasCocone : Nonempty (Vertex (cocones f)) := by
  let y : Vertex (nerve I).op := opObjEquiv.symm (nerveEquiv.symm (point f))
  let H := curry ((β_ K Δ[1]).hom ≫ homotopy f)
  have ends : MappingCore.atEnd 0 (𝟙_ SSet) ≫ (ρ_ Δ[1]).hom ≫ H =
      SSet.const y ≫ fixedDiagram f ∧
      MappingCore.atEnd 1 (𝟙_ SSet) ≫ (ρ_ Δ[1]).hom ≫ H =
      SSet.const y ≫ diagonal K _ := by
    constructor
    · apply uncurry_injective
      unfold H fixedDiagram name
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,← Category.assoc,
        uncurry_natural_left,uncurry_natural_left,uncurry_curry]
      exact congrArg ((ρ_ K).hom ≫ ·) (start f)
    · apply uncurry_injective
      unfold H diagonal
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,
        uncurry_natural_left,uncurry_curry]
      exact congrArg ((ρ_ K).hom ≫ ·) (finish f)
  exact ⟨(makePath (SSet.const y) _ ends).app _ PUnit.unit⟩

omit [K.Finite] in
lemma filtered (I : Type (u+1)) [Category.{u} I] [IsCofiltered I] :
    FilteredAt Cardinal.aleph0.{u} (nerve I).op := by
  refine ⟨Pointwise.quasiOp _,?_⟩
  intro L h g
  rw [Cardinal.lift_aleph0,Cardinal.lift_lt_aleph0,Cardinal.mk_lt_aleph0_iff] at h
  have : L.Finite := ⟨h⟩
  exact hasCocone g
end Index

namespace Components
open Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison
open MotMappingPointwise (pt readSimplex readEnd readFace readAct)
variable {C J : SSet.{u+1}}

lemma faces {a b : Vertex (Arr C)} (e : Edge a b) :
    ∃ v w : C _⦋2⦌, C.δ 2 v = readSimplex (SSet.const (X := pt) a) ∧
      C.δ 0 v = (tgt C).app _ e.edge ∧ C.δ 1 v = C.δ 1 w ∧
      C.δ 2 w = (src C).app _ e.edge ∧ C.δ 0 w = readSimplex (SSet.const (X := pt) b) := by
  let p := name (SSet.yonedaEquiv.symm e.edge)
  have hp : readSimplex p = e.edge := by
    unfold readSimplex p name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have side (i : Fin 2) : p ≫ evalAt (Arr C) 1 i = SSet.const ((Arr C).δ i.rev e.edge) := by
    let q := p ≫ evalAt (Arr C) 1 i
    have eq : q = SSet.const (q.app _ PUnit.unit) := by
      rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    have t := readEnd p _ i eq
    rw [hp] at t
    exact eq.trans (congrArg (SSet.const (X := pt)) t.symm)
  refine ⟨readSimplex (Square.tri p 0),readSimplex (Square.tri p 1),?_,?_,?_,?_,?_⟩
  · rw [readFace,Square.bottom,src,side,show (0 : Fin 2).rev = 1 by decide,e.src_eq]
  · rw [readFace,Square.right,readAct,hp]
  · rw [readFace,readFace,Square.seam]
  · rw [readFace,Square.left,readAct,hp]
  · rw [readFace,Square.top,tgt,side,show (1 : Fin 2).rev = 0 by decide,e.tgt_eq]

lemma evalDiag (j : Vertex J) : diagonal J C ≫ evaluate C j = 𝟙 _ := by
  have e := uncurry_natural_left (diagonal J C) (𝟙 (Mapping J C))
  rw [Category.comp_id] at e
  have l : diagonal J C ≫ evaluate C j =
      CartesianMonoidalCategory.lift (SSet.const j) (𝟙 C) ≫ uncurry (diagonal J C) := by rw [e]; rfl
  rw [l,diagonal,uncurry_curry]; rfl

variable {F G : J ⟶ Spaces.{u}}
open MotFiltered.Pieces
lemma natural {A : SSet.{u+1}} (H : A ⟶ Arr Spaces.{u}) {s t : Vertex A} (e : Edge s t)
    {x y z w : Vertex Spaces.{u}} (i : Edge x y) (j : Edge z w)
    (l : Edge x z) (r : Edge y w)
    (hi : readSimplex (SSet.const (X := pt) (H.app _ s)) = i.edge)
    (hj : readSimplex (SSet.const (X := pt) (H.app _ t)) = j.edge)
    (hl : (H ≫ src _).app _ e.edge = l.edge)
    (hr : (H ≫ tgt _).app _ e.edge = r.edge)
    (a : π x) : push r (push i a) = push j (push l a) := by
  obtain ⟨v,d,v2,v0,m,d2,d0⟩ := faces (e.map H)
  have h₂ := v2.trans hi
  have h₀ := v0.trans hr
  let b : Edge x w := ⟨Spaces.δ 1 v,by
    erw [← δ_comp_δ_apply (i := 1) (j := 1) (by decide) v,h₂,i.src_eq],by
    erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide) v,h₀,r.tgt_eq]⟩
  have f : i.CompStruct r b := ⟨v,h₂,h₀,rfl⟩
  have g : l.CompStruct j b := ⟨d,d2.trans hl,d0.trans hj,m.symm⟩
  exact (piTriangle f a).symm.trans (piTriangle g a)

structure Presentation (F : J ⟶ Spaces.{u}) (x : Vertex Spaces.{u})
    (v : Vertex (Arr (Mapping J Spaces.{u}))) where
  leg : ∀ j : Vertex J, Edge (F.app _ j) x
  formula : ∀ j, readSimplex (SSet.const (X := pt) v ≫ act (evaluate Spaces j)) = (leg j).edge
  transition : ∀ {j k : Vertex J} (r : Edge j k) (a : π (F.app _ j)),
    push (leg k) (push (r.map F) a) = push (leg j) a
  onto : ∀ b : π x, ∃ j a, push (leg j) a = b
  equal : ∀ j a b, push (leg j) a = push (leg j) b →
    ∃ k, ∃ e : Edge j k, push (e.map F) a = push (e.map F) b

lemma presentation (hs : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J)
    (c : Vertex (Mot.cocones F)) (hc : IsColimit F c) :
    Nonempty (Presentation F (apex F c) c.val.2) := by
  obtain ⟨l,h,onto,eq⟩ := MotFiltered.groups J hs hf F c hc
  refine ⟨l,?_,?_,onto,fun j => (eq j).1⟩
  · intro j
    exact (readBy j _).trans ((prismAt F c j).symm.trans (h j).symm)
  intro j k r a
  have read (i : Vertex J) :
      readSimplex (SSet.const (X := pt) ((legs F c).app _ i)) = (l i).edge := by
    rw [← const_comp,readSimplex,uncurry_natural_left]
    change (uncurry (legs F c)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op i) = _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    exact (h i).symm
  have s : legs F c ≫ src _ = F := by
    rw [src,← end_uncurry]
    exact MotFiltered.legSide c 0 F (congrArg Prod.fst c.property).symm
  have t : legs F c ≫ tgt _ = SSet.const (apex F c) := by
    rw [tgt,← end_uncurry]
    apply MotFiltered.legSide
    exact (show (evalAt _ 1 1).app _ c.val.2 = (diagonal J _).app _ c.val.1 from
      (congrArg Prod.snd c.property).symm).trans (diagonalNamed _ _)
  have w := natural (legs F c) r (l j) (l k) (r.map F) (.id _) (read _) (read _)
    (by rw [s]; rfl) (by rw [t,SSet.const_app,show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl) a
  unfold push at *
  rw [actionId,mapπ₀_id_apply] at w
  exact w.symm

variable {Q : Mapping J Spaces.{u} ⟶ Spaces.{u}}
    {H : Mapping J Spaces.{u} ⟶ Arr (Mapping J Spaces.{u})}

lemma compat (s : H ≫ src _ = 𝟙 _) (t : H ≫ tgt _ = Q ≫ diagonal J Spaces)
    (e : Edge (Named F) (Named G))
    (L : Presentation F (Q.app _ (Named F)) (H.app _ (Named F)))
    (R : Presentation G (Q.app _ (Named G)) (H.app _ (Named G)))
    (j : Vertex J) (a : π (F.app _ j)) :
    push (e.map Q) (push (L.leg j) a) = push (R.leg j) (push (atStage e j) a) := by
  apply natural (H ≫ act (evaluate Spaces j)) e
  · rw [← SSet.const_comp,← Category.assoc,SSet.const_comp]
    exact L.formula _
  · rw [← SSet.const_comp,← Category.assoc,SSet.const_comp]
    exact R.formula _
  · rw [src,ev,show H ≫ evalAt _ 1 0 = 𝟙 _ from s,Category.id_comp]
    rfl
  · rw [tgt,ev,show H ≫ evalAt _ 1 1 = _ from t,Category.assoc,evalDiag,Category.comp_id]
    rfl

lemma stageSquare (e : Edge (Named F) (Named G)) {j k : Vertex J} (r : Edge j k)
    (a : π (F.app _ j)) :
    push (r.map G) (push (atStage e j) a) = push (atStage e k) (push (r.map F) a) := by
  let p := name (SSet.yonedaEquiv.symm e.edge)
  have hp : readSimplex p = e.edge := by
    unfold readSimplex p name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  let d := curry ((β_ Δ[1] J).hom ≫ uncurry ((ρ_ Δ[1]).inv ≫ uncurry p))
  have side (i : Fin 2) (D : J ⟶ Spaces.{u}) (h : (Mapping J Spaces).δ i.rev e.edge = Named D) :
      d ≫ evalAt Spaces 1 i = D := by
    let q := p ≫ evalAt _ 1 i
    have eq : q = SSet.const (q.app _ PUnit.unit) := by
      rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    have t := readEnd p _ i eq
    rw [hp,h] at t
    have v := (prismEnd D i p).mpr (by rw [end_uncurry,t]; exact eq)
    rw [← end_uncurry]
    unfold d
    rw [uncurry_curry,uncurry_natural_left]
    exact congrArg ((ρ_ J).inv ≫ ·) v
  have read (i : Vertex J) :
      readSimplex (SSet.const (X := pt) (d.app _ i)) = (atStage e i).edge := by
    change _ = (evaluate Spaces i).app _ e.edge
    rw [← hp,← readAct,readBy,← const_comp,readSimplex,uncurry_natural_left]
    unfold d
    rw [uncurry_curry,uncurry_natural_left]
    unfold vertical
    change _ = (uncurry (uncurry p)).app _ (J.map (SimplexCategory.σ 0).op i,_,_)
    rw [← show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    rfl
  exact natural d r _ _ _ _ (read _) (read _) (by rw [src,side 0 F e.src_eq]; rfl)
    (by rw [tgt,side 1 G e.tgt_eq]; rfl) a

lemma presentations (hs : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J)
    (hq : Filtered.ColimitFunctor J _ Q) :
    ∃ H : Mapping J Spaces.{u} ⟶ Arr (Mapping J Spaces.{u}),
      H ≫ src _ = 𝟙 _ ∧ H ≫ tgt _ = Q ≫ diagonal J Spaces ∧
      ∀ D : J ⟶ Spaces.{u}, Nonempty (Presentation D (Q.app _ (Named D)) (H.app _ (Named D))) := by
  obtain ⟨H,s,t,h⟩ := hq
  refine ⟨H,s,t,fun D => ?_⟩
  obtain ⟨c,hc,w,v⟩ := h D
  rw [← w,← v]
  exact presentation hs hf c hc

open SSet.HomotopyCategory in
lemma injectiveGood {x y : Vertex Spaces.{u}} (e : Edge x y) (h : Good e.edge) :
    Function.Injective (push e) := by
  have := MotMappingCore.spaces.{u}.1
  have := (good_iff e).mp h
  obtain ⟨p,hp⟩ := representative (inv (homMk e))
  obtain ⟨t⟩ := triangle e p (.id _) (by erw [hp,IsIso.hom_inv_id,homMk_id])
  have w (a : π x) : push p (push e a) = a := by
    unfold push
    rw [← piTriangle t,actionId,mapπ₀_id_apply]
  exact Function.LeftInverse.injective (g := push p) w

/-- Lift a component at an initial stage after passing to a refinement.
    The arrow between the colimits is the image under the specified functor. -/
theorem localSurj (hs : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J)
    (hq : Filtered.ColimitFunctor J _ Q) (e : Edge (Named F) (Named G))
    (he : Good (e.map Q).edge) (j : Vertex J) (hj : ∀ k, Nonempty (Edge j k))
    (b : π (G.app _ j)) :
    ∃ k, ∃ r : Edge j k, ∃ a, push (atStage e k) a = push (r.map G) b := by
  obtain ⟨H,s,t,h⟩ := presentations hs hf hq
  obtain ⟨L⟩ := h F
  obtain ⟨R⟩ := h G
  obtain ⟨z,hz⟩ := ontoGood (e.map Q) he (push (R.leg j) b)
  obtain ⟨k,a,rfl⟩ := L.onto z
  obtain ⟨r⟩ := hj k
  have w := (compat s t e L R k a).symm.trans (hz.trans (R.transition r b).symm)
  obtain ⟨m,u,hu⟩ := R.equal k _ _ w
  have := hf.1
  obtain ⟨⟨v,hv⟩⟩ := Truncated.Quasicategory₂.fill21 r.toTruncated u.toTruncated
  let d : Edge j m := Edge.ofTruncated v
  have c : r.CompStruct u d := Edge.CompStruct.ofTruncated hv
  refine ⟨m,d,push (u.map F) a,?_⟩
  exact (stageSquare e u a).symm.trans (hu.trans (piTriangle (c.map G) b).symm)

/-- Equal images of components become equal on the source after refinement. -/
theorem localInj (hs : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J)
    (hq : Filtered.ColimitFunctor J _ Q) (e : Edge (Named F) (Named G))
    (he : Good (e.map Q).edge) (j : Vertex J) (a b : π (F.app _ j))
    (w : push (atStage e j) a = push (atStage e j) b) :
    ∃ k, ∃ r : Edge j k, push (r.map F) a = push (r.map F) b := by
  obtain ⟨H,s,t,h⟩ := presentations hs hf hq
  obtain ⟨L⟩ := h F
  obtain ⟨R⟩ := h G
  apply L.equal
  apply injectiveGood (e.map Q) he
  rw [compat s t e L R,compat s t e L R,w]

variable {I : Type (u+1)} [Category.{u} I]
lemma nodes : Function.Surjective (node (I := I)) :=
  opObjEquiv.symm.surjective.comp nerveEquiv.symm.surjective

lemma revEdges {i j : I} (r : Edge (node i) (node j)) : ∃ f : j ⟶ i, revEdge f = r := by
  let e : Edge (nerveEquiv.symm j) (nerveEquiv.symm i) :=
    Edge.mk (opObjEquiv r.edge) (by rw [δ_opObjEquiv,show (1 : Fin 2).rev = 0 by decide,r.tgt_eq]; rfl)
      (by rw [δ_opObjEquiv,show (0 : Fin 2).rev = 1 by decide,r.src_eq]; rfl)
  obtain ⟨f,h⟩ := nerve.edgeMk_surjective e
  exact ⟨f,Edge.ext (congrArg opObjEquiv.symm (congrArg Edge.edge h))⟩

lemma smallIndex [Small.{u} I] : Small.{u} (nerve I).op.N := by
  have : ∀ n : ℕ, Small.{u} ((nerve I).op _⦋n⦌) := by
    intro n
    have : Small.{u} ((nerve I) _⦋n⦌) := inferInstanceAs (Small.{u} (Fin (n+1) ⥤ I))
    exact small_of_injective (opObjEquiv (X := nerve I) (n := op ⦋n⦌)).injective
  have : ∀ n : ℕ, Small.{u} ((nerve I).op.nonDegenerate n) := fun n => inferInstance
  apply small_of_surjective (f := fun z : Σ n, (nerve I).op.nonDegenerate n => N.mk z.2.val z.2.property)
  intro x
  exact ⟨⟨x.dim,x.simplex,x.nonDegenerate⟩,rfl⟩

variable {k : Type u} [Field k] {X : Site k} (x : (obj X).left)
lemma smallNeighborhood : Small.{u} (Neighborhood x) := by
  have : Small.{u} (Site k) := (MotSite.smallSite k).2.1
  let code : Neighborhood x → Σ Y : Site k, (Y ⟶ X) ×
      (AlgebraicGeometry.Spec ((obj X).left.residueField x) ⟶ (obj Y).left) :=
    fun A => ⟨A.base,A.p,A.mark⟩
  apply small_of_injective (f := code)
  rintro ⟨Y,p,h,m,w⟩ ⟨Z,q,i,n,v⟩ e
  obtain ⟨rfl,e⟩ := Sigma.mk.inj e
  cases eq_of_heq e
  rfl

lemma centerInitial (j : Vertex (index x)) : Nonempty (Edge (node (center x)) j) := by
  obtain ⟨A,rfl⟩ := nodes j
  exact ⟨revEdge (show A ⟶ center x from ⟨A.p,Category.comp_id _,A.fac⟩)⟩

lemma preNamed {A : SSet.{u+1}} (p : A ⟶ J) (D : J ⟶ C) :
    ((pre p).app C).app _ (Named D) = Named (p ≫ D) := by
  have h : name D ≫ (pre p).app C = name (p ≫ D) := by
    apply uncurry_injective
    rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit

variable {U V : (B k).op ⟶ Spaces.{u}}

def restrictEdge (e : Edge (Named U) (Named V)) :
    Edge (Named (forget x ≫ U)) (Named (forget x ≫ V)) :=
  ⟨(e.map (restrict x)).edge,(e.map (restrict x)).src_eq.trans (preNamed _ _),
    (e.map (restrict x)).tgt_eq.trans (preNamed _ _)⟩

lemma restrictAt (e : Edge (Named U) (Named V)) (A : Neighborhood x) :
    atStage (restrictEdge x e) (node A) = atStage e (node A.base) := by
  apply Edge.ext
  change (restrict x ≫ evaluate Spaces (node A)).app _ e.edge = _
  rw [restrict,eval_pre]
  rfl

lemma toCenter (A : Neighborhood x) (r : A ⟶ center x) :
    (revEdge r).map (forget x) = revEdge A.p := by
  apply Edge.ext
  have w : (forgetN x).map r = A.p := by
    have h : r.hom ≫ 𝟙 X = A.p := r.over
    exact (Category.comp_id r.hom).symm.trans h
  exact congrArg (opObjEquiv (X := nerve (Site k)) (n := op ⦋1⦌)).symm
    ((nerveMap_app_mk₁ (forgetN x) r).trans (congrArg ComposableArrows.mk₁ w))

theorem neighborhood (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u})
    (hq : Filtered.ColimitFunctor _ _ Q) (e : Edge (Named U) (Named V))
    (he : Mot.Relations.Inverts {e.edge} (restrict x ≫ Q)) :
    (∀ b : π (V.app _ (node X)), ∃ A : Neighborhood x, ∃ a,
      push (atStage e (node A.base)) a = push ((revEdge A.p).map V) b) ∧
    (∀ a b : π (U.app _ (node X)), push (atStage e (node X)) a = push (atStage e (node X)) b →
      ∃ A : Neighborhood x, push ((revEdge A.p).map U) a = push ((revEdge A.p).map U) b) := by
  have := smallNeighborhood x
  have := (MotGerms.filtered x).2
  have hs := smallIndex (I := Neighborhood x)
  have hf := Index.filtered (Neighborhood x)
  have h : Good ((restrictEdge x e).map Q).edge := he _ rfl
  constructor
  · intro b
    obtain ⟨k,r,a,w⟩ := localSurj hs hf hq (restrictEdge x e) h _ (centerInitial x) b
    obtain ⟨A,rfl⟩ := nodes k
    obtain ⟨p,rfl⟩ := revEdges r
    refine ⟨A,a,?_⟩
    rw [restrictAt] at w
    change _ = push (((revEdge p).map (forget x)).map V) b at w
    rwa [toCenter] at w
  · intro a b w
    have t := restrictAt x e (center x)
    have h' : push (atStage (restrictEdge x e) (node (center x))) a =
        push (atStage (restrictEdge x e) (node (center x))) b := by rw [t]; exact w
    obtain ⟨k,r,l⟩ := localInj hs hf hq (restrictEdge x e) h _ _ _ h'
    obtain ⟨A,rfl⟩ := nodes k
    obtain ⟨p,rfl⟩ := revEdges r
    refine ⟨A,?_⟩
    change push (((revEdge p).map (forget x)).map U) a =
      push (((revEdge p).map (forget x)).map U) b at l
    rwa [toCenter] at l

lemma res_id (U : (B k).op ⟶ Spaces.{u}) (a : sections U X) : res U (𝟙 X) a = a := by
  have w : revEdge (𝟙 X) = Edge.id (node X) := by
    apply Edge.ext
    unfold node
    rw [Edge.id_edge,op_σ,Equiv.apply_symm_apply,show (0 : Fin 1).rev = 0 by decide,
      nerve.σ_zero_nerveEquiv_symm]
    rfl
  unfold res push
  rw [w,Edge.map_id,actionId,mapπ₀_id_apply]

lemma res_comp (U : (B k).op ⟶ Spaces.{u}) {Y Z : Site k} (f : Z ⟶ Y) (g : Y ⟶ X)
    (a : sections U X) : res U (f ≫ g) a = res U f (res U g a) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).mpr rfl
  have d : Edge.CompStruct (revEdge g) (revEdge f) (revEdge (f ≫ g)) := by
    refine Edge.CompStruct.mk (opObjEquiv.symm t.simplex) ?_ ?_ ?_
    · rw [op_δ,Equiv.apply_symm_apply,show (2 : Fin 3).rev = 0 by decide,t.d₀]; rfl
    · rw [op_δ,Equiv.apply_symm_apply,show (0 : Fin 3).rev = 2 by decide,t.d₂]; rfl
    · rw [op_δ,Equiv.apply_symm_apply,show (1 : Fin 3).rev = 1 by decide,t.d₁]; rfl
  exact piTriangle (d.map U) a

variable (M : Model k)
variable (D : Family k)

namespace TestArrow
variable {M D} (E : TestArrow M D)

def solved (b : sections E.target X) {Y : Site k} (f : Y ⟶ X) : Prop :=
  ∃ a, E.image Y a = res E.target f b

def sieve (b : sections E.target X) : Sieve (obj X).left where
  arrows T p := ∃ (Y : Site k) (f : Y ⟶ X) (g : T ⟶ (obj Y).left),
    g ≫ MotSite.arrow f = p ∧ E.solved b f
  downward_closed := by
    rintro T U t ⟨Y,f,g,rfl,h⟩ q
    exact ⟨Y,f,q ≫ g,Category.assoc _ _ _,h⟩

lemma sieve_iff (b : sections E.target X) {Y : Site k} (f : Y ⟶ X) :
    E.sieve b (MotSite.arrow f) ↔ E.solved b f := by
  constructor
  · rintro ⟨Z,g,t,w,a,h⟩
    obtain ⟨r,rfl⟩ := MotGerms.realize (X := Y) (Y := Z) t (by
      rw [← Over.w ((forgetSite k).map g),← Category.assoc]
      exact (congrArg (· ≫ (obj X).hom) w).trans (Over.w _))
    have q : r ≫ g = f := arrow_ext ((compArrow _ _).trans w)
    refine ⟨res E.source r a,?_⟩
    have n : res E.target r (E.image Z a) = E.image Y (res E.source r a) :=
      stageSquare E.edge (revEdge r) a
    rw [← n,h,← res_comp,q]
  · exact fun h => ⟨Y,f,𝟙 _,Category.id_comp _,h⟩

end TestArrow

open MotDetection AlgebraicGeometry
open CategoryTheory.Limits (pullback)
def lifting (T : SchemeOverRing k) (S : Sieve T.left) : Prop :=
  ∃ (E : TestArrow M D) (Y : Site k) (b : sections E.target Y) (f : T ⟶ obj Y),
    S = (E.sieve b).pullback f.left

lemma liftingCover (hD : Colimits D) {T : SchemeOverRing k} (ht : smProperty k T)
    {S : Sieve T.left} (hs : lifting M D T S) :
    ∃ (ι : Type u) (Y : ι → SchemeOverRing k) (p : ∀ i, Y i ⟶ T),
      (∀ i, smProperty k (Y i)) ∧ Cover (fun i => (p i).left) ∧ ∀ i, S (p i).left := by
  obtain ⟨E,Y,b,f,rfl⟩ := hs
  choose A a ha using fun y : (obj Y).left =>
    (neighborhood y (D Y y) (hD Y y) E.edge (E.germ Y y)).1 b
  let p := fun y => (forgetSite k).map (A y).p
  have cov : Cover (fun y => (p y).left) :=
    ⟨fun y => (A y).et,fun y => ⟨y,(A y).mark,(A y).fac⟩⟩
  refine ⟨(obj Y).left,fun y => change (p y) f,fun y => changedMap (p y) f,
    fun y => stable _ _ (siteGood Y) (siteGood _) ht (A y).et,
    MotSite.covers _ f.left cov,?_⟩
  intro y
  exact ⟨(A y).base,(A y).p,pullback.fst _ _,pullback.condition, a y,ha y⟩

def EmptyLifts : Prop := ∀ (E : TestArrow M D) (Y : Site k), IsEmpty (obj Y).left →
    Function.Surjective (E.image Y)

lemma liftingEmpty (h : EmptyLifts M D) {T : SchemeOverRing k} (ht : smProperty k T)
    {S : Sieve T.left} (hs : lifting M D T S) (he : IsEmpty T.left) : S (𝟙 _) := by
  obtain ⟨E,Y,b,f,rfl⟩ := hs
  let Z : Sm k := ⟨T,ht⟩
  let i : obj (toSkeleton Z) ≅ T := (smProperty k).ι.mapIso (fromSkeletonToSkeletonIso Z)
  let g := (forgetSite k).preimage (i.hom ≫ f)
  have w : i.inv.left ≫ MotSite.arrow g = f.left := by
    unfold MotSite.arrow g
    rw [Functor.map_preimage,← Over.comp_left,Iso.inv_hom_id_assoc]
  have hz : IsEmpty (obj (toSkeleton Z)).left := ⟨fun z => he.false (i.hom.left z)⟩
  exact ⟨_,g,i.inv.left,w.trans (Category.id_comp _).symm,h E _ hz _⟩

/-- A compatibility problem for two local lifts on the overlap.
    Solving it after any cut must permit lifting on the new base. -/
def Gluing : Prop :=
  ∀ {T L R : SchemeOverRing k} {S : Sieve T.left},
    smProperty k T → smProperty k L → smProperty k R → lifting M D T S →
    ∀ (j : L ⟶ T) (p : R ⟶ T), Elementary j.left p.left → S j.left → S p.left →
    ∃ H : Sieve (pullback j.left p.left), lifting M D (change j p) H ∧
      ∀ c : Cut j p, H c.onOverlap → S c.i.left

def problems (hD : Colimits D) (h : EmptyLifts M D) (g : Gluing M D) : Problems k where
  test := lifting M D
  res := by
    rintro T L S ht ⟨E,Y,b,f,rfl⟩ r hl
    exact ⟨E,Y,b,r ≫ f,by rw [Over.comp_left,Sieve.pullback_comp]⟩
  empty := fun ht hs => liftingEmpty M D h ht hs
  cover := fun ht hs => liftingCover M D hD ht hs
  obstruction := g

theorem globalSurj (hD : Colimits D) (h : EmptyLifts M D) (g : Gluing M D)
    (E : TestArrow M D) (Y : Site k) : Function.Surjective (E.image Y) := by
  intro b
  have t : lifting M D (obj Y) (E.sieve b) := ⟨E,Y,b,𝟙 _,Sieve.pullback_id.symm⟩
  have w := (problems M D hD h g).solve (S := E.sieve b) (siteGood Y) t
  obtain ⟨a,ha⟩ := (E.sieve_iff b (𝟙 Y)).mp w
  exact ⟨a,ha.trans (res_id _ _)⟩

section Empty

lemma oneMap (A C : SSet.{u+1}) (p q : A ⟶ Mapping Motivic.Void C) : p = q := by
  apply uncurry_injective
  ext m z
  obtain ⟨_,h⟩ := z.1
  rw [boundary_zero] at h
  contradiction

lemma oneLevel (C : SSet.{u+1}) (n : ℕ) : Subsingleton ((Mapping Motivic.Void C) _⦋n⦌) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (oneMap _ _ _ _)⟩

lemma oneVertex (C : SSet.{u+1}) (x y : Vertex (Mapping Motivic.Void C)) :
    Nonempty (Vertex (mappingSpace x y)) ∧ Subsingleton (Vertex (mappingSpace x y)) := by
  have := oneLevel C 0
  obtain rfl := Subsingleton.elim x y
  constructor
  · exact ⟨⟨(PUnit.unit,Named (SSet.const x)),Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩
  · refine ⟨fun a b => Subtype.ext (Prod.ext (show a.val.1 = b.val.1 from Subsingleton.elim (α := PUnit) _ _) ?_)⟩
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    exact oneMap _ _ _ _

def connected (A : SSet.{u+1}) : Prop := Nonempty (π₀ A) ∧ Subsingleton (π₀ A)

lemma connected_iff {A B : SSet.{u+1}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (hf : Mot.WeakEquivalence f) : connected A ↔ connected B := by
  let e := Equiv.ofBijective _ ((MotKan.weakIso f).mp hf).1
  exact ⟨fun h => ⟨h.1.map e,by have := h.2; exact e.symm.injective.subsingleton⟩,
    fun h => ⟨h.1.map e.symm,by have := h.2; exact e.injective.subsingleton⟩⟩

lemma emptyCone (Y : Site k) (h : IsEmpty (obj Y).left) :
    ∃ (f : Motivic.Void ⟶ B k) (d : Vertex (Mot.cocones f)),
      EmptyValue d ∧ apex f d = nerveEquiv.symm Y := by
  let y : Vertex (B k) := nerveEquiv.symm Y
  let f : Motivic.Void ⟶ B k := SSet.const y
  have := oneLevel (B k) 0
  let d : Vertex (Mot.cocones f) :=
    ⟨(y,Named (SSet.const (Named f))),Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  exact ⟨f,d,h,rfl⟩


lemma voidConnected (x y : Vertex (Mapping Motivic.Void C)) :
    connected (mappingSpace x y) := by
  obtain ⟨⟨a⟩,h⟩ := oneVertex C x y
  refine ⟨⟨π₀.mk a⟩,⟨fun s t => ?_⟩⟩
  obtain ⟨p,rfl⟩ := π₀.mk_surjective s
  obtain ⟨q,rfl⟩ := π₀.mk_surjective t
  rw [Subsingleton.elim p q]

lemma emptyConnected (Y : Site k) (h : IsEmpty (obj Y).left) (Z : Vertex (P k))
    (hz : Mot.Relations.Local (maps M.empty ∪ maps M.squares) Z) :
    connected (mappingSpace (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)) Z) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have := MotMappingCore.exponentials.2 Motivic.Void (P k)
  obtain ⟨f,d,hd,r⟩ := emptyCone Y h
  let c := M.empty f d hd
  obtain ⟨p,q,_,_,_,w,_⟩ := ((M.descent Z).mp hz).1 f d hd
  have : (mappingSpace ((P k).δ 0 c.map) Z).KanComplex := mappingKan _ _
  have : (mappingSpace (Named (f ≫ M.j)) ((diagonal Motivic.Void (P k)).app _ Z)).KanComplex :=
    mappingKan _ _
  have v : connected (mappingSpace ((P k).δ 0 c.map) Z) :=
    (connected_iff (p ≫ q) w).mpr (voidConnected _ _)
  have e : (P k).δ 0 c.map = M.j.app (op ⦋0⦌) (nerveEquiv.symm Y) :=
    (c.factor.map (first _ _)).tgt_eq.trans (c.image.1.trans (congrArg (M.j.app _) r))
  rwa [e] at v

lemma downConnected (A : SSet.{u}) (h : connected (SSet.uliftFunctor.{u+1,u}.obj A)) :
    Nonempty (π₀ A) ∧ Subsingleton (π₀ A) := by
  let down : π₀ (SSet.uliftFunctor.{u+1,u}.obj A) → π₀ A :=
    π₀.lift (fun x => π₀.mk x.down) (fun _ _ e => π₀.sound
      (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
  have surj : Function.Surjective down := by
    intro a
    obtain ⟨x,rfl⟩ := π₀.mk_surjective a
    exact ⟨π₀.mk (ULift.up x),rfl⟩
  have := h.2
  exact ⟨h.1.map down,surj.subsingleton⟩

lemma emptySections (Y : Site k) (h : IsEmpty (obj Y).left) (U : (B k).op ⟶ Spaces.{u})
    (hz : Mot.Relations.Local (maps M.empty ∪ maps M.squares) (Named U)) :
    Nonempty (sections U Y) ∧ Subsingleton (sections U Y) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  obtain ⟨_,_,_,_,_,_,t⟩ := M.yoneda
  obtain ⟨e,_,r,_,_,w,_⟩ := t (nerveEquiv.symm Y) (Named U)
  let v := (evaluate Spaces (node Y)).app _ (Named U)
  have : (Diagram.objectSpace v).KanComplex := (v.ob 0).property
  have : (SSet.uliftFunctor.{u+1,u}.obj (Diagram.objectSpace ((Diagram.evaluate Spaces (opObjEquiv.symm (nerveEquiv.symm Y))).app _ (Named U)))).KanComplex := MotMappingEnriched.liftKan (Diagram.objectSpace v)
  have := mappingKan (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)) (Named U)
  have l : connected (SSet.uliftFunctor.{u+1,u}.obj (Diagram.objectSpace v)) :=
    (connected_iff (e ≫ r) w).mp (emptyConnected M Y h _ hz)
  unfold v at l
  rw [evalName] at l
  exact downConnected _ l

theorem emptyLifts : EmptyLifts M D := by
  intro E Y h b
  obtain ⟨⟨a⟩,_⟩ := emptySections M Y h E.source E.left
  have := (emptySections M Y h E.target E.right).2
  exact ⟨a,Subsingleton.elim _ _⟩
end Empty
end Components
end GeoVolumeTwo.MotCoherentDetection
namespace GeoVolumeTwo.MotCoherentDetection
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotFiltered.Pieces
open SSet.HomotopyCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Evaluation
open MotMappingEnriched

variable {x y z : Vertex Spaces.{u}}

def asEdge (f : Filtered.Obj x ⟶ Filtered.Obj y) : Edge x y :=
  MotCompact.edge ((reverse x y).app _ (ULift.up (Named f)))

lemma readReverse (v : Vertex (Mapping (Filtered.Obj x) (Filtered.Obj y))) :
    (MotCompact.edge ((reverse x y).app _ (ULift.up v))).edge =
      coherent (𝟙 ⦋1⦌) (x.ob 0) (y.ob 0)
        (family _ _ ((Mapping (Filtered.Obj x) (Filtered.Obj y)).map (⦋1⦌.const ⦋0⦌ 0).op v)) := by
  let p := SSet.const (X := 𝟙_ SSet) (Y := lifted (x.ob 0) (y.ob 0)) (ULift.up v)
  change SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const
    ((reverse x y ≫ forgetEndpoints _ _).app _ (ULift.up v)))) = _
  rw [← const_comp,show reverse x y ≫ forgetEndpoints _ _ =
    curry (prism (x.ob 0) (y.ob 0)) from rfl,uncurry_natural_left,uncurry_curry]
  rfl

lemma readAction (f : Filtered.Obj x ⟶ Filtered.Obj y) :
    Filtered.action (asEdge (x := x) (y := y) f) = f := by
  unfold asEdge
  erw [arrow_action _ _ (readReverse (x := x) (y := y) (Named f)) rfl rfl,eqToHom_refl,Category.id_comp,Category.comp_id,
    family_natural]
  have h : family (x.ob 0) (y.ob 0) (Named f) = snd _ _ ≫ f := by
    unfold family
    rw [yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,uncurry_curry]
    rfl
  rw [h]
  rfl

lemma recover (e : Edge x y) : asEdge (x := x) (y := y) (Filtered.action e) = e := by
  obtain ⟨v,hv⟩ := edge_form (x.ob 0) (y.ob 0) e.edge
    (congrArg (fun a : Vertex Spaces => a.ob 0) e.src_eq)
    (congrArg (fun a : Vertex Spaces => a.ob 0) e.tgt_eq)
  obtain ⟨f,rfl⟩ := MotFiltered.namedSurjective v
  have h : asEdge (x := x) (y := y) f = e :=
    Edge.ext ((readReverse (Named f)).trans hv.symm)
  rw [← h,readAction]

open MotMappingCopowers
lemma stepEq {f g : Filtered.Obj x ⟶ Filtered.Obj y} (h : Step f g) :
    homMk (asEdge (x := x) (y := y) f) = homMk (asEdge (x := x) (y := y) g) := by
  obtain ⟨H,hf,hg⟩ := h
  let A := Filtered.Obj x
  let B := Filtered.Obj y
  have w (i : Fin 2) (p : A ⟶ B) (r : (A ◁ stdSimplex.δ i) ≫ H = 
      (A ◁ (toUnit _)) ≫ (ρ_ _).hom ≫ p) :
      (Mapping A B).δ i (SSet.yonedaEquiv (curry H)) = Named p := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,yonedaEquiv_symm_zero,constName]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,name,uncurry_natural_left,uncurry_curry]
    exact r
  let e : Edge (Named f) (Named g) := Edge.mk (SSet.yonedaEquiv (curry H))
    (w 1 _ (by rw [← hf,stdSimplex.δ_one_eq_const]; rfl)) (w 0 _ (by rw [← hg,stdSimplex.δ_zero_eq_const]; rfl))
  let u : (lifted (x.ob 0) (y.ob 0)).Edge (ULift.up (Named f)) (ULift.up (Named g)) :=
    ⟨ULift.up e.edge,congrArg ULift.up e.src_eq,congrArg ULift.up e.tgt_eq⟩
  exact MotCompact.edgeEq (u.map (reverse x y))

lemma composeEq {p : Edge x y} {q : Edge y z} :
    homMk p ≫ homMk q = homMk (asEdge (x := x) (y := z) (Filtered.action p ≫ Filtered.action q)) := by
  have := MotMappingCore.spaces.{u}.1
  obtain ⟨⟨v,hv⟩⟩ := Truncated.Quasicategory₂.fill21 p.toTruncated q.toTruncated
  let r : Edge x z := Edge.ofTruncated v
  have h : p.CompStruct q r := Edge.CompStruct.ofTruncated hv
  obtain ⟨H,l,k⟩ := actionTriangle h
  have t : Step (Filtered.action r) (Filtered.action p ≫ Filtered.action q) :=
    ⟨(β_ _ _).hom ≫ H,l,k⟩
  exact (homMk_comp_homMk h).trans (by simpa only [recover] using stepEq (x := x) (y := z) t)

lemma asId (x : Vertex Spaces.{u}) : homMk (asEdge (x := x) (y := x) (𝟙 _)) = 𝟙 _ := by
  rw [← actionId x,recover,homMk_id]

theorem goodOfWeak (e : Edge x y) (h : Mot.WeakEquivalence (Filtered.action e)) : Good e.edge := by
  have : (Filtered.Obj x).KanComplex := (x.ob 0).property
  have : (Filtered.Obj y).KanComplex := (y.ob 0).property
  obtain ⟨g,l,r⟩ := MotMappingCopowers.inverse _ h
  let b := asEdge (x := y) (y := x) g
  have w : Filtered.action b = g := readAction _
  apply (good_iff e).mpr
  refine ⟨homMk b,?_,?_⟩
  · rw [composeEq,w,← stepEq (x := x) (y := x) r,asId]
  · rw [composeEq,w,← stepEq (x := y) (y := y) l,asId]

theorem weakOfGood (e : Edge x y) (h : Good e.edge) : Mot.WeakEquivalence (Filtered.action e) := by
  have : (Filtered.Obj x).KanComplex := (x.ob 0).property
  have : (Filtered.Obj y).KanComplex := (y.ob 0).property
  have := MotMappingCore.spaces.{u}.1
  have := (good_iff e).mp h
  obtain ⟨(r : Edge y x),hr⟩ := representative (inv (homMk e))
  obtain ⟨t⟩ := triangle e r (.id _) (by erw [hr,IsIso.hom_inv_id,homMk_id])
  obtain ⟨s⟩ := triangle r e (.id _) (by erw [hr,IsIso.inv_hom_id,homMk_id])
  apply isoOfInverse _ (Filtered.action r)
  · obtain ⟨H,l,k⟩ := actionTriangle t
    rw [actionId] at l
    exact .symm _ _ (.rel _ _ ⟨(β_ _ _).hom ≫ H,l,k⟩)
  · obtain ⟨H,l,k⟩ := actionTriangle s
    rw [actionId] at l
    exact .symm _ _ (.rel _ _ ⟨(β_ _ _).hom ≫ H,l,k⟩)
end Evaluation

open MotSite MotGerms Mot.Motivic MotMappingPointwise Components
variable {k : Type u} [Field k] {X : Site k}
    {K J L : SSet.{u+1}}

lemma evaluationLimit (f : K ⟶ Mapping J Spaces.{u}) (h : Small.{u} K.N)
    (c : Vertex (Mot.cones f)) : IsLimit f c ↔
    ∀ j : Vertex J, IsLimit _ ((mapCone f (MappingCore.evaluate Spaces j)).app _ c) := by
  have := MotMappingCore.spaces.{u}.1
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  obtain ⟨d,hd,t⟩ := (MotMappingPointwise.Family.joint f (l K h) (r K h)).1
  simpa only [imageCone_iff] using limitDetection f d hd t c

lemma composeCone {A B C : SSet.{u+1}} (f : K ⟶ A) (c : Vertex (Mot.cones f))
    (p : A ⟶ B) (q : B ⟶ C) :
    (mapCone f (p ≫ q)).app _ c = (mapCone (f ≫ p) q).app _ ((mapCone f p).app _ c) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change ((ihom Δ[1]).map ((ihom K).map (p ≫ q))).app _ c.val.2 = _
    rw [Functor.map_comp,Functor.map_comp]
    rfl

lemma restrictionLimit (p : L ⟶ J) (f : K ⟶ Mapping J Spaces.{u}) (h : Small.{u} K.N)
    (c : Vertex (Mot.cones f)) (hc : IsLimit f c) :
    IsLimit _ ((mapCone f ((pre p).app Spaces)).app _ c) := by
  apply (evaluationLimit _ h _).mpr
  intro j
  rw [← composeCone]
  change IsLimit (f ≫ (pre p).app Spaces ≫ MappingCore.evaluate Spaces j) _
  rw [eval_pre]
  exact (evaluationLimit _ h _).mp hc _

theorem germLimit (x : (obj X).left) (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u})
    (hq : Filtered.ColimitFunctor _ _ Q) (f : K ⟶ P k)
    (h : Filtered.Below Cardinal.aleph0.{u} K)
    (c : Vertex (Mot.cones f)) (hc : IsLimit f c) :
    IsLimit _ ((mapCone f (restrict x ≫ Q)).app _ c) := by
  have := smallNeighborhood x
  have := (MotGerms.filtered x).2
  have hs := smallIndex (I := Neighborhood x)
  have hf := Index.filtered (Neighborhood x)
  have := (MotCompact.finiteBelow _).mp h
  have hK : Small.{u} K.N := by infer_instance
  have hr := restrictionLimit (forget x) f hK c hc
  rw [composeCone]
  apply (imageCone_iff (f ≫ restrict x) Q _).mp
  exact (MotFiltered.interchange _ Cardinal.isRegular_aleph0 _ hs hf).2 Q hq K h _ _ hr

/-- A germ carries the full coherent cone to a limit cone. -/
theorem germFiniteLimit : Expected.germFiniteLimit.{u} := by
  intro k _ X K x Q hq f h c hc
  exact (imageCone_iff f (restrict x ≫ Q) c).mpr (germLimit x Q hq f h c hc)

namespace Boundary
open MotDetection MotKan
open scoped SSet.modelCategoryQuillen
variable {A B : SSet.{u}} (p : A ⟶ B) (n : ℕ)

/-- A boundary lifting problem and its simplicial homotopies. -/
structure Data where
  top : (∂Δ[n] : SSet) ⟶ A
  bottom : Δ[n] ⟶ B
  comm : top ≫ p = ∂Δ[n].ι ≫ bottom

variable {p n}
def Slide (a b : Data p n) : Prop :=
  ∃ (u : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ A) (v : Δ[n] ⊗ Δ[1] ⟶ B),
    u ≫ p = (∂Δ[n].ι ▷ Δ[1]) ≫ v ∧
    endpoint _ 0 ≫ u = a.top ∧ endpoint _ 1 ≫ u = b.top ∧
    endpoint _ 0 ≫ v = a.bottom ∧ endpoint _ 1 ≫ v = b.bottom

def Fills (a : Data p n) : Prop :=
  ∃ d : Δ[n] ⟶ A, ∂Δ[n].ι ≫ d = a.top ∧ d ≫ p = a.bottom

lemma move [HomotopicalAlgebra.Fibration p] {a b : Data p n} (h : Slide a b) :
    Fills a ↔ Fills b := by
  obtain ⟨u,v,w,s,t,i,j⟩ := h
  have tr (l r : Fin 2) (d : Δ[n] ⟶ A)
      (hd : ∂Δ[n].ι ≫ d = endpoint _ l ≫ u) (hp : d ≫ p = endpoint _ l ≫ v) :
      ∃ f : Δ[n] ⟶ A, ∂Δ[n].ι ≫ f = endpoint _ r ≫ u ∧ f ≫ p = endpoint _ r ≫ v := by
    obtain ⟨H,_,m,e⟩ := MotKan.prism _ p l d u v hp w hd.symm
    refine ⟨endpoint _ r ≫ H,?_,by rw [Category.assoc,e]⟩
    rw [← Category.assoc]
    change (endpoint _ r ≫ (∂Δ[n].ι ▷ Δ[1])) ≫ H = _
    rw [Category.assoc,m]
  unfold Fills
  rw [← s,← t,← i,← j]
  exact ⟨fun ⟨d,h,k⟩ => tr 0 1 d h k,fun ⟨d,h,k⟩ => tr 1 0 d h k⟩

abbrev Classes (p : A ⟶ B) (n : ℕ) := Quot (@Slide _ _ p n)
def boundaryClass (p : A ⟶ B) (n : ℕ) (d : Δ[n] ⟶ A) : Classes p n :=
  Quot.mk _ ⟨∂Δ[n].ι ≫ d,d ≫ p,Category.assoc ..⟩

lemma trivialOfSurj (p : A ⟶ B) [HomotopicalAlgebra.Fibration p]
    (h : ∀ n, Function.Surjective (boundaryClass p n)) : Mot.Kan.Trivial p := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  let y : Data p n := ⟨a,b,sq.w⟩
  obtain ⟨d,e⟩ := h n (Quot.mk _ y)
  let P : Classes p n → Prop := Quot.lift Fills (fun _ _ t => propext (move t))
  have w : P (boundaryClass p n d) := ⟨d,rfl,rfl⟩
  rw [e] at w
  obtain ⟨u,t,s⟩ := (show Fills y from w)
  exact ⟨⟨u,t,s⟩⟩

abbrev projection (f : A ⟶ B) := MotDetection.right f (𝟙 B)
lemma weakOfBoundary [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (h : ∀ n, Function.Surjective (boundaryClass (projection f) n)) : Mot.WeakEquivalence f := by
  have := pathProjection f
  have ht := trivialOfSurj (projection f) h
  let i := spanOf (a := f) (b := 𝟙 B) (𝟙 A) f (fst _ _ ≫ f) rfl rfl
  exact (MotKan.weakIso f).mpr ((MotKan.sectionIso _ (pathRetraction f) i rfl).comp
    (MotKan.trivialIso _ ht))
end Boundary

namespace Reduction

variable (M : Model k) (D : Components.Family k)
open Boundary

/-- Realization of the relative boundary comparison, on components.
    The path projection makes the comparison target a strict pullback. -/
def Matching : Prop :=
  ∀ (E : TestArrow M D) (X : Site k) (n : ℕ),
    let f := Filtered.action (atStage E.edge (node X))
    let p := Boundary.projection f
    ∃ (R : TestArrow M D) (t : sections R.target X ≃ Classes p n),
      ∀ a, ∃ d, boundaryClass p n d = t (R.image X a)

lemma weakAt (hD : Colimits D) (g : Gluing M D) (m : Matching M D)
    (E : TestArrow M D) (X : Site k) :
    Mot.WeakEquivalence (Filtered.action (atStage E.edge (node X))) := by
  have : (Filtered.Obj (E.source.app _ (node X))).KanComplex := ((E.source.app _ (node X)).ob 0).property
  have : (Filtered.Obj (E.target.app _ (node X))).KanComplex := ((E.target.app _ (node X)).ob 0).property
  apply weakOfBoundary
  intro n b
  obtain ⟨R,t,h⟩ := m E X n
  obtain ⟨a,ha⟩ := globalSurj M D hD (emptyLifts M D) g R X (t.symm b)
  obtain ⟨d,hd⟩ := h a
  exact ⟨d,hd.trans ((congrArg t ha).trans (t.apply_symm_apply b))⟩

lemma good (hD : Colimits D) (g : Gluing M D) (m : Matching M D)
    (E : TestArrow M D) : Good E.edge.edge := by
  have := MotMappingCore.spaces.{u}.1
  apply MotMappingCore.Pointwise.detect
  intro j
  obtain ⟨X,rfl⟩ := nodes j
  exact Evaluation.goodOfWeak _ (weakAt M D hD g m E X)

lemma ofEdge (hD : Colimits D) (g : Gluing M D) (m : Matching M D)
    {s t : Vertex (P k)} (e : Edge s t)
    (l : Mot.Relations.Local (maps M.empty ∪ maps M.squares) s)
    (r : Mot.Relations.Local (maps M.empty ∪ maps M.squares) t)
    (w : ∀ X x, Mot.Relations.Inverts {e.edge} (Components.restrict x ≫ D X x)) :
    Good e.edge := by
  obtain ⟨U,rfl⟩ := MotFiltered.namedSurjective s
  obtain ⟨V,rfl⟩ := MotFiltered.namedSurjective t
  exact good M D hD g m ⟨U,V,e,l,r,w⟩

end Reduction
end GeoVolumeTwo.MotCoherentDetection
namespace GeoVolumeTwo.MotCoherentDetection
open Mot SSet MotMappingCore MotMappingCore.Pointwise MotFiltered.Pieces
open SSet.HomotopyCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
namespace LocalLimits
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
open MotCompact MotMappingPointwise.Border
open MotYonedaFree.Restriction MotYonedaFree.Interchange
open scoped SSet.modelCategoryQuillen

variable {J C T U : SSet.{u+1}} {x y : Vertex C} {s : Vertex (Arr C)}
  {f : J ⟶ C}
abbrev Sec (x : Vertex C) (f : J ⟶ C) := mappingSpace (frozen J x) (Named f)
abbrev pr (x : Vertex C) (f : J ⟶ C) : Evaluated x f ⟶ J := base (SSet.const x) f
abbrev ray (x : Vertex C) (f : J ⟶ C) : Evaluated x f ⟶ Arr C := leg (SSet.const x) f

def family (a : T ⟶ Sec x f) : J ⊗ T ⟶ Evaluated x f :=
  pack (fst _ _) (MotMappingPointwise.Border.swap (a ≫ forgetEndpoints _ _))
    (by rw [src,swapEnd,(Mot.MappingUniversal.mem a).1,frozenEq,comp_const])
    (by rw [tgt,swapEnd,(Mot.MappingUniversal.mem a).2,Sections.namedEq])

lemma familyPr (a : T ⟶ Sec x f) : family a ≫ pr x f = fst _ _ := rfl
lemma familyRay (a : T ⟶ Sec x f) :
    family a ≫ ray x f = MotMappingPointwise.Border.swap (a ≫ forgetEndpoints _ _) := rfl
lemma familyPre (a : T ⟶ Sec x f) (p : U ⟶ T) :
    family (p ≫ a) = (J ◁ p) ≫ family a :=
  by
    refine over_ext rfl ?_
    change _ ≫ ray x f = _ ≫ ray x f
    rw [familyRay,Category.assoc,swapLeft,Category.assoc,familyRay]

lemma familyInj {a b : T ⟶ Sec x f} (h : family a = family b) : a = b :=
  mapExt (swapInj (congrArg (· ≫ ray x f) h))

lemma assemble (a : J ⊗ T ⟶ Evaluated x f) (h : a ≫ pr x f = fst _ _) :
    ∃ b, family (f := f) (x := x) b = a := by
  obtain ⟨e,he⟩ := swapSurj (a ≫ ray x f)
  have r : e ≫ src _ = SSet.const (frozen J x) := by
    apply uncurry_injective
    rw [src,← swapEnd,he,frozenEq]
    exact (endsOf a).1.trans (comp_const _ _)
  have t : e ≫ tgt _ = SSet.const (Named f) := by
    apply uncurry_injective
    rw [tgt,← swapEnd,he,Sections.namedEq]
    exact (endsOf a).2.trans (congrArg (· ≫ f) h)
  exact ⟨restrictTo e r t,over_ext h.symm he⟩

open MotFilteredCompactClosure (enter)
variable [C.Quasicategory]

lemma testFiber (D : EvaluationData (𝟙 C) y s x f)
    (h : ∀ j : Vertex J, Sections.PreEquiv y x (f.app _ j) s) (j : Vertex J) :
    ∃ r : mappingSpace x (f.app _ j) ⟶ mappingSpace y (f.app _ j),
      r ≫ enter y f j = enter x f j ≫ D.total ∧ Mot.WeakEquivalence r := by
  obtain ⟨r,hr⟩ := MotCompactSize.atIndex y f j (enter x f j ≫ D.total)
    (by exact congrArg (enter x f j ≫ ·) D.over)
  obtain ⟨p,t,w,l,k,m⟩ := h j
  refine ⟨r,hr,Reflect.weakRelated (Reflect.same (enter x f j ≫ D.triangles) t ?_ m ?_ ?_) w⟩
  · rw [Category.assoc,D.diag,← Category.assoc,← hr]; rfl
  · rw [Category.assoc,D.right,act,CategoryTheory.Functor.map_id,Category.comp_id,k]; rfl
  · rw [Category.assoc,D.left,comp_const,l]

lemma testTotal (D : EvaluationData (𝟙 C) y s x f)
    (h : ∀ j : Vertex J, Sections.PreEquiv y x (f.app _ j) s) :
    Forward.RelativeTest D.total (pr x f) (pr y f) := by
  intro b n a H ha h₀ h₁ he
  let j := (pr y f).app (op ⦋0⦌) b
  have := MotCompactSize.enterMono y f j
  have := mappingKan x (f.app _ j)
  have := mappingKan y (f.app _ j)
  obtain ⟨r,hr,w⟩ := testFiber D h j
  obtain ⟨top,ht⟩ := MotCompactSize.atIndex x f j a ha
  obtain ⟨line,hl⟩ := MotCompactSize.atIndex y f j H he
  obtain ⟨bot,hb⟩ := MotCompactSize.atIndex y f j (SSet.const (X := Δ[n]) b) (SSet.const_comp _ _)
  have s₀ : ι₀ ≫ line = top ≫ r := by
    apply (cancel_mono (enter y f j)).mp
    rw [Category.assoc,hl,h₀,Category.assoc,hr,← Category.assoc,ht]
  have s₁ : ι₁ ≫ line = ∂Δ[n].ι ≫ bot := by
    apply (cancel_mono (enter y f j)).mp
    rw [Category.assoc,hl,h₁,Category.assoc,hb,comp_const]
  obtain ⟨u,v,hu,hv,hk,hd⟩ := (MotKan.homotopyTest r).mpr w n top bot line s₀ s₁
  refine ⟨u ≫ enter x f j,v ≫ enter y f j,?_,?_,?_,?_,?_⟩
  · rw [← Category.assoc,hu,ht]
  · rw [← Category.assoc,hv,Category.assoc,hr,Category.assoc]
  · rw [← Category.assoc,hk,hb]
  · exact (Category.assoc ..).trans (comp_const _ j)
  · rw [← Category.assoc,hd,hl]

lemma weakSections (q : Evaluated x f ⟶ Evaluated y f) (hq : q ≫ pr y f = pr x f)
    (test : Forward.RelativeTest q (pr x f) (pr y f))
    (e : Sec x f ⟶ Sec y f)
    (he : ∀ {T : SSet.{u+1}} (a : T ⟶ Sec x f), family (a ≫ e) = family a ≫ q) :
    Mot.WeakEquivalence e := by
  have : (Sec x f).KanComplex := mappingKan _ _
  have : (Sec y f).KanComplex := mappingKan _ _
  have triv := Forward.downTrivial q hq (Forward.incomingLift x f) (Forward.incomingLift y f) test
  apply (MotKan.homotopyTest e).mp
  intro n a b H l r
  let i := J ◁ ∂Δ[n].ι
  let line := (α_ J _ _).hom ≫ family H
  have s : ι₀ ≫ line = family a ≫ q := by rw [← he,← l,familyPre]; rfl
  have t : ι₁ ≫ line = i ≫ family b := by unfold i; rw [← familyPre,← r,familyPre]; rfl
  obtain ⟨z,top,bot,path⟩ := Forward.resolve q hq (family a) (i ≫ family b) line s t (by
    unfold line; rw [Category.assoc,familyPr,Category.assoc i,familyPr]; rfl)
  have hi : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro a b w
    have v := congrArg Prod.fst w
    have u := congrArg Prod.snd w
    exact Prod.ext v (Subtype.ext u)
  have : HasLiftingProperty i (Forward.down q (pr x f) (pr y f)) := triv i hi
  let sq : CommSq z i (Forward.down q (pr x f) (pr y f)) (family b) := ⟨bot⟩
  obtain ⟨over,start,finish,proj⟩ := Forward.relations q hq sq.lift
  rw [sq.fac_right,familyPr] at over proj
  rw [sq.fac_right] at finish
  obtain ⟨d,hd⟩ := assemble _ over
  obtain ⟨K,hK⟩ := assemble (x := y) (f := f) ((α_ J _ _).inv ≫ Forward.track q sq.lift)
    (by rw [Category.assoc,proj]; rfl)
  refine ⟨d,K,familyInj ?_,familyInj ?_,familyInj ?_,familyInj ?_⟩
  · rw [familyPre,hd,← Category.assoc,sq.fac_left,top]
  · rw [familyPre,hK,he,hd,← start]; rfl
  · rw [familyPre,hK]; exact finish
  · rw [familyPre,hK]
    have w : Forward.track q (i ≫ sq.lift) = line := by rw [sq.fac_left,path]
    unfold Forward.track at w
    rw [Forward.preLine] at w
    have r := congrArg ((α_ J _ _).inv ≫ ·) w
    unfold line at r
    rw [Iso.inv_hom_id_assoc] at r
    exact r

omit [C.Quasicategory] in
lemma still (J T : SSet.{u+1}) (s : Vertex (Arr C)) :
    MotMappingPointwise.Border.swap (SSet.const (X := T) ((act (diagonal J C)).app _ s)) =
      SSet.const s := by
  rw [← SSet.const_comp]
  apply uncurry_injective
  rw [MotMappingPointwise.Border.swap,uncurry_curry,act,uncurry_natural_right,
    diagonal,uncurry_natural_left,uncurry_curry]
  rfl

lemma preSections (hs : (src C).app _ s = y) (ht : (tgt C).app _ s = x)
    (h : ∀ j : Vertex J, Sections.PreEquiv y x (f.app _ j) s) :
    Sections.PreEquiv (frozen J y) (frozen J x) (Named f) ((act (diagonal J C)).app _ s) := by
  obtain ⟨D⟩ := evaluationData (𝟙 C) y s x f hs ht
  let z := family (𝟙 (Sec x f))
  obtain ⟨e,ke⟩ := assemble (x:=y) (f:=f) (z ≫ D.total)
    (by rw [Category.assoc]; exact congrArg (z ≫ ·) D.over)
  obtain ⟨b,kb⟩ := Sections.swapTriSurj (z ≫ D.triangles)
  refine ⟨e,b,weakSections D.total D.over (testTotal D h) e ?_,swapInj ?_,swapInj ?_,swapInj ?_⟩
  · intro T a
    rw [familyPre,ke,← Category.assoc]
    unfold z
    rw [← familyPre,Category.comp_id]
  · rw [Sections.swapFace,kb,Category.assoc,D.left,comp_const,still]
  · rw [Sections.swapFace,kb,Category.assoc,D.right,act,CategoryTheory.Functor.map_id,Category.comp_id]
    unfold z
    rw [← show ray x f = leg (SSet.const x) f from rfl,familyRay,Category.id_comp]
  · rw [Sections.swapFace,kb,Category.assoc,D.diag,← Category.assoc,← ke]
    rfl
open Tests
lemma apexPre (hs : (src C).app _ s = y) (ht : (tgt C).app _ s = x)
    (c : Vertex (Mot.cones f)) (hc : Mot.IsLimit f c)
    (H : Sections.PreEquiv (frozen J y) (frozen J x) (Named f) ((act (diagonal J C)).app _ s)) :
    Sections.PreEquiv y x c.val.1 s := by
  obtain ⟨e,b,we,b₂,b₀,b₁⟩ := H
  obtain ⟨px,tx,wx,x₀,x₂,x₁⟩ := (Mot.MappingUniversal.universalMaps f x).2 c hc
  obtain ⟨py,ty,wy,y₀,y₂,y₁⟩ := (Mot.MappingUniversal.universalMaps f y).2 c hc
  have ha := Mot.MappingUniversal.mem (𝟙 (mappingSpace x c.val.1))
  simp only [Category.id_comp] at ha
  obtain ⟨t,l,r⟩ := Comparison.compose (SSet.const s) (forgetEndpoints x c.val.1)
    (by rw [SSet.const_comp,ht]; exact ha.1.symm)
  let p : mappingSpace x c.val.1 ⟶ mappingSpace y c.val.1 :=
    restrictTo (t ≫ edgeRestriction C 1)
      (by rw [(faceEnds t).1,l,SSet.const_comp,hs])
      (by rw [(faceEnds t).2.1,r]; exact ha.2)
  refine ⟨p,t,?_,l,r,rfl⟩
  obtain ⟨z,z₀,z₁,z₂⟩ := Reflect.paste tx (px ≫ b) (t ≫ (ihom Δ[2]).map (diagonal J C))
    (by rw [x₁,Category.assoc,b₀]; rfl)
    (by rw [x₂,Reflect.facePost,r])
    (by rw [Category.assoc,b₂,comp_const,Reflect.facePost,l,SSet.const_comp])
  rw [← weak,← cancelRight p py ((weak _).mpr wy),weak]
  apply Reflect.weakRelated (b := px ≫ e) _ ((weak _).mp ((cancelLeft _ _ ((weak _).mpr wx)).mpr
    ((weak _).mpr we)))
  apply Reflect.same (p ≫ ty) z
  · rw [Category.assoc,y₁,Category.assoc]
  · rw [z₁,Category.assoc,b₁,Category.assoc]; rfl
  · rw [Category.assoc,y₀,comp_const,z₀,x₀]
  · rw [Category.assoc,y₂,z₂,Reflect.facePost,← Category.assoc]; rfl

theorem localLimit (S : Set (Mot.Relations.Arrow C))
    (c : Vertex (Mot.cones f)) (hc : Mot.IsLimit f c)
    (h : ∀ j : Vertex J, Mot.Relations.Local S (f.app _ j)) :
    Mot.Relations.Local S c.val.1 := by
  intro a ha
  let v := Named (SSet.yonedaEquiv.symm a)
  have read : simplex v = a := (simplexNamed _).trans (Equiv.apply_symm_apply _ _)
  have l : (src C).app _ v = C.δ 1 a :=
    (simplexEnd v 1).symm.trans (congrArg (C.δ 1) read)
  have r : (tgt C).app _ v = C.δ 0 a :=
    (simplexEnd v 0).symm.trans (congrArg (C.δ 0) read)
  have H : ∀ j : Vertex J, Sections.PreEquiv (C.δ 1 a) (C.δ 0 a) (f.app _ j) v := by
    intro j
    obtain ⟨p,⟨t,u,w,d⟩,e⟩ := h j a ha
    exact ⟨p,t,e,u,w,d⟩
  obtain ⟨p,t,e,u,w,d⟩ := apexPre l r c hc (preSections l r H)
  exact ⟨p,⟨t,u,w,d⟩,e⟩

end LocalLimits
end GeoVolumeTwo.MotCoherentDetection

namespace GeoVolumeTwo.MotCoherentDetection
open Mot SSet MotMappingCore MotMappingCore.Pointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Boundary
open MotKan MotDetection Mot.MappingCore
open scoped SSet.modelCategoryQuillen
variable {A B : SSet.{u}} {p : A ⟶ B} {n : ℕ}

/- Parameterized lifting squares with a fixed left and right edge. -/

section Squares
variable {A B T U V : SSet.{u}} (i : U ⟶ V) (p : A ⟶ B)

abbrev Box := fiberProduct ((ihom U).map p) ((pre i).app B)

def pack (a : U ⊗ T ⟶ A) (b : V ⊗ T ⟶ B) (h : a ≫ p = (i ▷ T) ≫ b) : T ⟶ Box i p :=
  pairOver (curry a) (curry b) (by
    apply uncurry_injective
    rw [uncurry_natural_right,uncurry_pre_app,uncurry_curry,uncurry_curry,h])

variable {i p}
def upper (q : T ⟶ Box i p) : U ⊗ T ⟶ A := uncurry (q ≫ first _ _)
def lower (q : T ⟶ Box i p) : V ⊗ T ⟶ B := uncurry (q ≫ second _ _)

lemma compatible (q : T ⟶ Box i p) : upper q ≫ p = (i ▷ T) ≫ lower q := by
  have w := congrArg (q ≫ ·) (fiberProductSquare ((ihom U).map p) ((pre i).app B)).w
  rw [← Category.assoc,← Category.assoc] at w
  exact (uncurry_natural_right _ _).symm.trans ((congrArg uncurry w).trans (uncurry_pre_app ..))

lemma packUpper (a : U ⊗ T ⟶ A) (b : V ⊗ T ⟶ B) (h : a ≫ p = (i ▷ T) ≫ b) :
    upper (pack i p a b h) = a := uncurry_curry _
lemma packLower (a : U ⊗ T ⟶ A) (b : V ⊗ T ⟶ B) (h : a ≫ p = (i ▷ T) ≫ b) :
    lower (pack i p a b h) = b := uncurry_curry _

lemma upperPre (q : T ⟶ Box i p) {R : SSet} (r : R ⟶ T) :
    upper (r ≫ q) = (U ◁ r) ≫ upper q := by rw [upper,Category.assoc,uncurry_natural_left]; rfl
lemma lowerPre (q : T ⟶ Box i p) {R : SSet} (r : R ⟶ T) :
    lower (r ≫ q) = (V ◁ r) ≫ lower q := by rw [lower,Category.assoc,uncurry_natural_left]; rfl

lemma boxExt {q z : T ⟶ Box i p} (l : upper q = upper z) (r : lower q = lower z) : q = z :=
  over_ext (uncurry_injective l) (uncurry_injective r)

variable (i p)
def compare : Mapping V A ⟶ Box i p :=
  pairOver ((pre i).app A) ((ihom V).map p) ((pre i).naturality p).symm

end Squares

abbrev Squares (p : A ⟶ B) (n : ℕ) := Box ∂Δ[n].ι p

def read (z : Vertex (Squares p n)) : Data p n where
  top := (ρ_ _).inv ≫ upper (SSet.const z)
  bottom := (ρ_ _).inv ≫ lower (SSet.const z)
  comm := by rw [Category.assoc,compatible,← Category.assoc,← Category.assoc]; rfl

lemma atPoint {C : SSet.{u}} (q : 𝟙_ SSet ⟶ C) :
    SSet.const (X := 𝟙_ SSet) (q.app _ PUnit.unit) = q := by
  rw [← SSet.const_comp,show SSet.const (X := 𝟙_ SSet) (Y := 𝟙_ SSet) PUnit.unit = 𝟙 _
    from SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

def write (a : Data p n) : Vertex (Squares p n) :=
  (pack ∂Δ[n].ι p ((ρ_ _).hom ≫ a.top) ((ρ_ _).hom ≫ a.bottom)
    (by rw [Category.assoc,a.comm,← Category.assoc,← Category.assoc]; rfl)).app _ PUnit.unit

lemma readWrite (a : Data p n) : read (write a) = a := by
  unfold read write
  simp only [atPoint,packUpper,packLower,Iso.inv_hom_id_assoc]

lemma writeRead (z : Vertex (Squares p n)) : write (read z) = z := by
  let q := SSet.const (X := 𝟙_ SSet) z
  suffices SSet.const (X := 𝟙_ SSet) (write (read z)) = q by
    simpa [q] using ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) PUnit.unit
  unfold write
  rw [atPoint]
  apply boxExt
  · rw [packUpper,read,Iso.hom_inv_id_assoc]
  · rw [packLower,read,Iso.hom_inv_id_assoc]

lemma endEdge {C : SSet.{u}} {x y : Vertex C} (e : Edge x y) :
    atVertex 1 0 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x ∧
    atVertex 1 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y := by
  have w (j : Fin 2) : atVertex 1 j =
      SSet.const (X := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
      SSet.const (stdSimplex.obj₀Equiv.symm j) := (comp_const _ _).symm
  constructor
  · rw [w,Category.assoc,← stdSimplex.δ_one_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm,e.src_eq,yonedaEquiv_symm_zero,comp_const]
  · rw [w,Category.assoc,← stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm,e.tgt_eq,yonedaEquiv_symm_zero,comp_const]

lemma slideOfEdge {x y : Vertex (Squares p n)} (e : Edge x y) : Slide (read x) (read y) := by
  let q := SSet.yonedaEquiv.symm e.edge
  obtain ⟨l,r⟩ := endEdge e
  refine ⟨upper q,lower q,compatible q,?_,?_,?_,?_⟩
  · dsimp only [read]; rw [← l,upperPre,← Category.assoc]; rfl
  · dsimp only [read]; rw [← r,upperPre,← Category.assoc]; rfl
  · dsimp only [read]; rw [← l,lowerPre,← Category.assoc]; rfl
  · dsimp only [read]; rw [← r,lowerPre,← Category.assoc]; rfl

lemma readAt (q : Δ[1] ⟶ Squares p n) (i : Fin 2) :
    let z := q.app _ (stdSimplex.obj₀Equiv.symm i)
    (read z).top = endpoint _ i ≫ upper q ∧
    (read z).bottom = endpoint _ i ≫ lower q := by
  dsimp only [read]
  rw [← SSet.const_comp,upperPre,lowerPre]
  exact ⟨rfl,rfl⟩

lemma eqOfSlide {a b : Data p n} (h : Slide a b) : π₀.mk (write a) = π₀.mk (write b) := by
  obtain ⟨u,v,w,l,r,s,t⟩ := h
  let q := pack ∂Δ[n].ι p u v w
  have ends (i : Fin 2) (d : Data p n) (m : endpoint _ i ≫ u = d.top)
      (k : endpoint _ i ≫ v = d.bottom) :
      q.app _ (stdSimplex.obj₀Equiv.symm i) = write d := by
    have ⟨l₁,l₂⟩ := readAt q i
    unfold q at l₁ l₂
    rw [packUpper,m] at l₁
    rw [packLower,k] at l₂
    have e : read (q.app _ (stdSimplex.obj₀Equiv.symm i)) = d := by
      generalize read _ = x at *
      cases x; cases d; congr
    exact (writeRead _).symm.trans (congrArg write e)
  apply pathEq (snd _ _ ≫ q)
  · rw [← Category.assoc,ι₀_snd,SSet.const_comp,ends 0 a l s]
  · rw [← Category.assoc,ι₁_snd,SSet.const_comp,ends 1 b r t]

def components (p : A ⟶ B) (n : ℕ) : π₀ (Squares p n) ≃ Classes p n where
  toFun := π₀.lift (fun z => Quot.mk _ (read z)) (fun _ _ e => Quot.sound (slideOfEdge e))
  invFun := Quot.lift (fun d => π₀.mk (write d)) (fun _ _ h => eqOfSlide h)
  left_inv z := by
    obtain ⟨x,rfl⟩ := π₀.mk_surjective z
    exact congrArg π₀.mk (writeRead x)
  right_inv z := by
    obtain ⟨a,rfl⟩ := Quot.mk_surjective z
    exact congrArg (Quot.mk _) (readWrite a)

open HomotopicalAlgebra
def restrictionSquare {U V : SSet.{u}} (i : U ⟶ V) (p : A ⟶ B) :
    Functor.PullbackObjObj internalHom i p where
  pt := Box i p
  fst := first _ _
  snd := second _ _
  isPullback := fiberProductSquare _ _
  π := compare i p
  π_fst := rfl
  π_snd := rfl

lemma compareFibration {U V : SSet.{u}} (i : U ⟶ V) [Mono i] (p : A ⟶ B) [Fibration p] :
    Fibration (compare i p) :=
  (MotKan.restriction i p (restrictionSquare i p)).1

lemma boxKan {U V : SSet.{u}} (i : U ⟶ V) [Mono i] [A.KanComplex] [B.KanComplex]
    (p : A ⟶ B) : (Box i p).KanComplex := by
  apply kanOfExtensions
  intro X Y j hj z
  obtain ⟨a,ha⟩ := extendKan j hj (z ≫ first _ _)
  have : HasLiftingProperty j ((pre i).app B) :=
    hj _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  have sq : CommSq (z ≫ second _ _) j ((pre i).app B) (a ≫ (ihom U).map p) :=
    ⟨by rw [← Category.assoc j,ha,Category.assoc,Category.assoc,(fiberProductSquare _ _).w]⟩
  exact ⟨pairOver a sq.lift sq.fac_right.symm,over_ext ha sq.fac_left⟩

lemma compareClass (p : A ⟶ B) (n : ℕ) (z : Vertex (Mapping Δ[n] A)) :
    ∃ d, boundaryClass p n d =
      components p n (mapπ₀ (compare ∂Δ[n].ι p) (π₀.mk z)) := by
  let q := SSet.const (X := 𝟙_ SSet) z
  let d := (ρ_ Δ[n]).inv ≫ uncurry q
  refine ⟨d,congrArg (Quot.mk _) ?_⟩
  change Data.mk _ _ _ = read ((compare ∂Δ[n].ι p).app _ z)
  have aux : ∀ x y : Data p n, x.top = y.top → x.bottom = y.bottom → x = y := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h k
    congr
  apply aux <;> dsimp only [read,upper,lower] <;> rw [← SSet.const_comp,Category.assoc]
  · change _ = _ ≫ uncurry (q ≫ (pre ∂Δ[n].ι).app A)
    rw [uncurry_pre_app]; rfl
  · change _ = _ ≫ uncurry (q ≫ (ihom Δ[n]).map p)
    rw [uncurry_natural_right,← Category.assoc]

section HomotopySquares
variable {U V T R : SSet.{u}} {i : U ⟶ V} {f : A ⟶ B}

abbrev Coherent (i : U ⟶ V) (f : A ⟶ B) :=
  pathPullback ((ihom U).map f) ((pre i).app B)

def unpackPath (z : T ⟶ Box i (projection f)) : T ⟶ Coherent i f :=
  spanOf (curry (upper z ≫ left f (𝟙 B))) (curry (lower z))
    (curry ((α_ U T Δ[1]).inv ≫ track (upper z)))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_natural_right,uncurry_curry]
      exact (spanEnds f (upper z)).1)
    (by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_pre_app,uncurry_curry]
      exact (spanEnds f (upper z)).2.trans (compatible z))

def packPath (z : T ⟶ Coherent i f) : T ⟶ Box i (projection f) :=
  let a := (ihom U).map f
  let b := (pre i).app B
  let d := uncurry (z ≫ left a b)
  let e := uncurry (z ≫ right a b)
  let h := (α_ U T Δ[1]).hom ≫ uncurry (track z)
  pack i _ (spanOf (a := f) (b := 𝟙 B) d ((i ▷ T) ≫ e) h
    (by
      have w : ι₀ ≫ track z = (z ≫ left a b) ≫ (ihom U).map f := (trEnds z).1
      apply_fun uncurry at w
      rw [uncurry_natural_left,uncurry_natural_right] at w
      exact w)
    (by
      have w : ι₁ ≫ track z = (z ≫ right a b) ≫ (pre i).app B := (trEnds z).2
      apply_fun uncurry at w
      rw [uncurry_natural_left,uncurry_pre_app] at w
      rw [Category.comp_id]
      exact w)) e rfl

lemma packUnpack (z : T ⟶ Box i (projection f)) : packPath (unpackPath z) = z := by
  apply boxExt
  · apply spanExt
    · dsimp only [packPath]
      rw [packUpper]
      exact uncurry_curry (upper z ≫ left f (𝟙 B))
    · rw [compatible,compatible]
      congr 1
      dsimp only [packPath]
      rw [packLower]
      exact uncurry_curry _
    · dsimp only [packPath]
      rw [packUpper,spanTrack,unpackPath,spanTrack,uncurry_curry,Iso.hom_inv_id_assoc]
  · dsimp only [packPath]
    rw [packLower]
    exact uncurry_curry _

lemma unpackPack (z : T ⟶ Coherent i f) : unpackPath (packPath z) = z := by
  apply spanExt
  · change curry (upper (packPath z) ≫ left f (𝟙 B)) = _
    dsimp only [packPath]
    rw [packUpper]
    exact curry_uncurry _
  · change curry (lower (packPath z)) = _
    dsimp only [packPath]
    rw [packLower,curry_uncurry]
  · dsimp only [unpackPath,packPath]
    rw [spanTrack,packUpper,spanTrack,Iso.inv_hom_id_assoc,curry_uncurry]

lemma unpackPre (z : T ⟶ Box i (projection f)) (r : R ⟶ T) :
    unpackPath (r ≫ z) = r ≫ unpackPath z := by
  apply spanExt
  · rw [Category.assoc]
    change curry (upper (r ≫ z) ≫ left f (𝟙 B)) = r ≫ curry (upper z ≫ left f (𝟙 B))
    rw [upperPre,Category.assoc,curry_natural_left]
  · rw [Category.assoc]
    change curry (lower (r ≫ z)) = r ≫ curry (lower z)
    rw [lowerPre,curry_natural_left]
  · rw [trackPre,unpackPath,unpackPath,spanTrack,spanTrack,upperPre,trackPre,← curry_natural_left]
    rfl

lemma packPre (z : T ⟶ Coherent i f) (r : R ⟶ T) :
    packPath (r ≫ z) = r ≫ packPath z := by
  rw [← packUnpack (r ≫ packPath z),unpackPre,unpackPack]

def pathIso (i : U ⟶ V) (f : A ⟶ B) : Box i (projection f) ≅ Coherent i f where
  hom := unpackPath (𝟙 _)
  inv := packPath (𝟙 _)
  hom_inv_id := by rw [← packPre,Category.comp_id,packUnpack]
  inv_hom_id := by rw [← unpackPre,Category.comp_id,unpackPack]

def restrictionMap (i : U ⟶ V) (f : A ⟶ B) : Mapping V A ⟶ Coherent i f :=
  spanOf ((pre i).app A) ((ihom V).map f) (fst _ _ ≫ (pre i).app A ≫ (ihom U).map f)
    (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc,(pre i).naturality])

def includePath (f : A ⟶ B) : A ⟶ pathPullback f (𝟙 B) :=
  spanOf (𝟙 _) f (fst _ _ ≫ f) rfl rfl

lemma compareRestriction (i : U ⟶ V) (f : A ⟶ B) :
    restrictionMap i f ≫ (pathIso i f).inv =
      (ihom V).map (includePath f) ≫ compare i (projection f) := by
  let z := restrictionMap i f
  rw [pathIso,← packPre,Category.comp_id]
  change packPath z = _
  have up : upper ((ihom V).map (includePath f) ≫ compare i (projection f)) =
      uncurry ((pre i).app A) ≫ includePath f := by
    rw [upper,Category.assoc]
    change uncurry ((ihom V).map _ ≫ (pre i).app _) = _
    rw [(pre i).naturality,uncurry_natural_right]
  have down : lower ((ihom V).map (includePath f) ≫ compare i (projection f)) =
      uncurry ((ihom V).map f) := by
    rw [lower,Category.assoc]
    change uncurry ((ihom V).map _ ≫ (ihom V).map _) = _
    rw [← Functor.map_comp]; rfl
  apply boxExt
  · rw [up]
    dsimp only [packPath]
    rw [packUpper]
    apply spanExt
    · rw [Category.assoc]
      rfl
    · rw [Category.assoc]
      change (i ▷ _) ≫ uncurry ((ihom V).map f) = uncurry ((pre i).app A) ≫ f
      rw [← uncurry_pre_app,(pre i).naturality,uncurry_natural_right]
    · rw [spanTrack,trackPre,includePath,spanTrack]
      unfold z restrictionMap
      rw [spanTrack,uncurry_natural_left,uncurry_natural_right]
      rfl
  · rw [down]
    dsimp only [packPath]
    rw [packLower]; rfl

end HomotopySquares

def coherentComponents (f : A ⟶ B) (n : ℕ) :
    π₀ (Coherent ∂Δ[n].ι f) ≃ Classes (projection f) n :=
  ((π₀Functor.mapIso (pathIso ∂Δ[n].ι f).symm).toEquiv).trans (components _ _)

theorem coherentImage (f : A ⟶ B) (n : ℕ) (x : π₀ (Mapping Δ[n] A)) :
    ∃ d, boundaryClass (projection f) n d =
      coherentComponents f n (mapπ₀ (restrictionMap ∂Δ[n].ι f) x) := by
  change ∃ d, _ = components _ _ (mapπ₀ (pathIso ∂Δ[n].ι f).inv _)
  rw [← mapπ₀_comp_apply,compareRestriction,mapπ₀_comp_apply]
  obtain ⟨z,h⟩ := π₀.mk_surjective (mapπ₀ ((ihom Δ[n]).map (includePath f)) x)
  rw [← h]
  exact compareClass _ _ z
end Boundary

open MotSite Mot.Motivic MotMappingPointwise Components
variable {k : Type u} [Field k] (M : Model k) (D : Components.Family k)
namespace ConeTest
open Mot.MappingUniversal
variable {K : SSet.{u+1}} {F : K ⟶ P k}

def IsLocal (x : Vertex (P k)) := Mot.Relations.Local (maps M.empty ∪ maps M.squares) x

def Germwise (c : Vertex (Mot.cones F)) : Prop :=
  ∀ (X : Site k) (x : (obj X).left),
    IsLimit _ ((mapCone F (Components.restrict x ≫ D X x)).app _ c)

lemma betweenLimits {J C : SSet.{u+1}} [C.Quasicategory] {f : J ⟶ C}
    {c d : Vertex (Mot.cones f)} (hc : IsLimit f c) (hd : IsLimit f d)
    (a : Edge c d) : Good a.edge := by
  have : (Mot.cones f).Quasicategory := pathsQuasi _ _
  let v := name (SSet.yonedaEquiv.symm a.edge)
  have hv : readSimplex v = a.edge := by
    unfold readSimplex v name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have endAt (i : Fin 2) : v ≫ evalAt _ 1 i = SSet.const ((Mot.cones f).δ i.rev a.edge) := by
    let q := v ≫ evalAt _ 1 i
    have eq : q = SSet.const (q.app _ PUnit.unit) := (Boundary.atPoint q).symm
    have t := readEnd v _ i eq
    rw [hv] at t
    exact eq.trans (congrArg (SSet.const (X := pt)) t.symm)
  rw [← hv]
  exact goodBetween 1 hd hc v
    (by rw [atI,endAt,show (1 : Fin 2).rev = 0 by decide,a.tgt_eq])
    (by rw [atI,endAt,Fin.rev_rev,a.src_eq])

lemma comparison {c d : Vertex (Mot.cones F)} (hc : Germwise D c) (hd : Germwise D d)
    (a : Edge c d) : ∀ X x,
    Mot.Relations.Inverts {(a.map (first _ _)).edge} (Components.restrict x ≫ D X x) := by
  have := MotMappingCore.spaces.{u}.1
  rintro X x e (rfl : e = _)
  let G := Components.restrict x ≫ D X x
  exact good_map (first _ _) (betweenLimits (hc X x) (hd X x) (a.map (mapCone F G)))

lemma limitExists (F : K ⟶ P k) [K.Finite] : ∃ d, IsLimit F d := by
  have := MotMappingCore.spaces.{u}.1
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  obtain ⟨d,hd,_⟩ := (MotMappingPointwise.Family.joint F (l K inferInstance) (r K inferInstance)).1
  exact ⟨d,hd⟩

lemma factor (c d : Vertex (Mot.cones F)) (hd : IsLimit F d) : Nonempty (Edge c d) := by
  obtain ⟨a,_⟩ := obtainArrow (hd c)
  exact ⟨edgeOf _ (Mot.MappingUniversal.mem a).1 (Mot.MappingUniversal.mem a).2⟩

lemma germOfLimit [K.Finite] (hD : Colimits D) (c : Vertex (Mot.cones F)) (hc : IsLimit F c) :
    Germwise D c := fun X x =>
  germLimit x (D X x) (hD X x) F ((MotCompact.finiteBelow _).mpr inferInstance) c hc

lemma localOfLimit (h : ∀ j : Vertex K, IsLocal M (F.app _ j))
    (d : Vertex (Mot.cones F)) (hd : IsLimit F d) : IsLocal M d.val.1 := by
  have := MotMappingCore.spaces.{u}.1
  exact LocalLimits.localLimit _ d hd h

lemma pushSurj {x y x' y' : Vertex Spaces.{u}} (a : Edge x y) (b : Edge x' y')
    (h : a.edge = b.edge) (s : Function.Surjective (push a)) : Function.Surjective (push b) := by
  have l := a.src_eq.symm.trans ((congrArg (Spaces.δ 1) h).trans b.src_eq)
  have r := a.tgt_eq.symm.trans ((congrArg (Spaces.δ 0) h).trans b.tgt_eq)
  subst x' y'
  have : a = b := by cases a; cases b; congr
  rwa [← this]

lemma atObjectOfComponentSurj (g : ComponentSurj M D)
    {x y : Vertex (P k)} (e : Edge x y) (hx : IsLocal M x) (hy : IsLocal M y)
    (w : ∀ X z, Mot.Relations.Inverts {e.edge} (Components.restrict z ≫ D X z)) (X : Site k) :
    Function.Surjective (push (e.map (MappingCore.evaluate Spaces (node X)))) := by
  obtain ⟨U,rfl⟩ := MotFiltered.namedSurjective x
  obtain ⟨V,rfl⟩ := MotFiltered.namedSurjective y
  let E : TestArrow M D := ⟨U,V,e,hx,hy,w⟩
  exact pushSurj (atStage e (node X)) _ rfl (g E X)

lemma atObject (hD : Colimits D) (g : Gluing M D)
    {x y : Vertex (P k)} (e : Edge x y) (hx : IsLocal M x) (hy : IsLocal M y)
    (w : ∀ X z, Mot.Relations.Inverts {e.edge} (Components.restrict z ≫ D X z)) (X : Site k) :
    Function.Surjective (push (e.map (MappingCore.evaluate Spaces (node X)))) :=
  atObjectOfComponentSurj M D (globalSurj M D hD (emptyLifts M D) g) e hx hy w X

theorem coneSurjectiveOfComponentSurj [K.Finite] (hD : Colimits D) (g : ComponentSurj M D)
    (h : ∀ j : Vertex K, IsLocal M (F.app _ j))
    {c d : Vertex (Mot.cones F)} (hc : Germwise D c) (hl : IsLocal M c.val.1)
    (hd : IsLimit F d) (a : Edge c d) (X : Site k) :
    Function.Surjective (push ((a.map (first _ _)).map (MappingCore.evaluate Spaces (node X)))) :=
  atObjectOfComponentSurj M D g _ hl (localOfLimit M h d hd)
    (comparison D hc (germOfLimit D hD d hd) a) X

theorem coneSurjective [K.Finite] (hD : Colimits D) (g : Gluing M D)
    (h : ∀ j : Vertex K, IsLocal M (F.app _ j))
    {c d : Vertex (Mot.cones F)} (hc : Germwise D c) (hl : IsLocal M c.val.1)
    (hd : IsLimit F d) (a : Edge c d) (X : Site k) :
    Function.Surjective (push ((a.map (first _ _)).map (MappingCore.evaluate Spaces (node X)))) :=
  coneSurjectiveOfComponentSurj M D hD (globalSurj M D hD (emptyLifts M D) g) h hc hl hd a X

end ConeTest

namespace Reduction
open Boundary

/-- The matching arrow need only agree with the coherent restriction on
components. No choice of a strict model for a presheaf is required. -/
def Realizes : Prop :=
  ∀ (E : TestArrow M D) (X : Site k) (n : ℕ),
    let f := Filtered.action (atStage E.edge (node X))
    ∃ (R : TestArrow M D)
      (t : sections R.target X ≃ π₀ (Coherent ∂Δ[n].ι f)),
      ∀ a, ∃ b, mapπ₀ (restrictionMap ∂Δ[n].ι f) b = t (R.image X a)

theorem matchingOfRealizes (h : Realizes M D) : Matching M D := by
  intro E X n
  obtain ⟨R,t,w⟩ := h E X n
  let f := Filtered.action (atStage E.edge (node X))
  refine ⟨R,t.trans (coherentComponents f n),?_⟩
  intro a
  obtain ⟨b,hb⟩ := w a
  obtain ⟨d,hd⟩ := coherentImage f n b
  exact ⟨d,hd.trans (congrArg (coherentComponents f n) hb)⟩

end Reduction
end GeoVolumeTwo.MotCoherentDetection

namespace GeoVolumeTwo.MotCoherentDetection.Contracted
open Mot SSet MotMappingCore MotMappingCore.Pointwise Mot.MappingUniversal
open MotMappingCopowers (isoOfInverse Rel)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped SSet.modelCategoryQuillen
variable {K C A : SSet.{u+1}}

/-- A directed contraction of a finite test shape suffices. -/
def Contracts (K : SSet.{u+1}) : Prop :=
  ∃ j : Vertex K, ∃ H : K ⊗ Δ[1] ⟶ K, ι₀ ≫ H = 𝟙 K ∧ ι₁ ≫ H = SSet.const j

lemma weakDiag (h : Contracts K) (A : SSet.{u+1}) [A.KanComplex] :
    Mot.WeakEquivalence (diagonal K A) := by
  obtain ⟨j,H,l,r⟩ := h
  let e := Mot.MappingCore.evaluate A j
  apply isoOfInverse _ e
  · rw [Components.evalDiag]
    exact .refl _
  · apply Relation.EqvGen.symm
    let Y := Mapping K A
    let b : K ⊗ (Y ⊗ Δ[1]) ⟶ K ⊗ Y :=
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _)
    refine .rel _ _ ⟨curry (b ≫ uncurry (𝟙 Y)),?_,?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,← Category.assoc]
      have t : (K ◁ ι₀) ≫ b = 𝟙 (K ⊗ Y) := by
        apply CartesianMonoidalCategory.hom_ext
        · change fst _ _ ≫ ι₀ ≫ H = _
          rw [l,Category.comp_id,Category.id_comp]
        · rfl
      rw [t,Category.id_comp]
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,← Category.assoc,diagonal,uncurry_natural_left,uncurry_curry]
      have t : (K ◁ ι₁) ≫ b = lift (SSet.const j) (snd K Y) := by
        apply CartesianMonoidalCategory.hom_ext
        · change fst _ _ ≫ ι₁ ≫ H = _
          rw [r,comp_const,lift_fst]
        · rfl
      rw [t]
      rfl

open Comparison

lemma constMapsEval (x y : Vertex C) {T : SSet.{u+1}}
    (a : T ⟶ mappingSpace (Named (SSet.const (X := K) x)) (Named (SSet.const (X := K) y))) :
    uncurry (a ≫ (constantMaps K x y).hom) ≫ forgetEndpoints x y =
      curry (MotMappingCore.swap K T ≫ uncurry (uncurry (a ≫ forgetEndpoints _ _))) := by
  change uncurry (a ≫ curry _) ≫ _ = _
  rw [uncurry_natural_left,uncurry_curry,Category.assoc]
  change (K ◁ a) ≫ curry (MotMappingCore.swap K _ ≫
    uncurry (uncurry ((𝟙 _) ≫ forgetEndpoints _ _))) = _
  rw [Category.id_comp,← curry_natural_left,uncurry_natural_left,uncurry_natural_left]
  rfl

lemma diagWeak [C.Quasicategory] (h : Contracts K) (x y : Vertex C) :
    ∃ p : mappingSpace x y ⟶ mappingSpace ((diagonal K C).app _ x) ((diagonal K C).app _ y),
      Mot.WeakEquivalence p ∧
      p ≫ forgetEndpoints _ _ = forgetEndpoints x y ≫ act (diagonal K C) := by
  have := mappingKan x y
  rw [diagonalNamed,diagonalNamed]
  let e := constantMaps K x y
  let p := diagonal K (mappingSpace x y) ≫ e.inv
  refine ⟨p,weakPostIso (weakDiag h _) e.symm,?_⟩
  have w := constMapsEval x y p
  rw [show p ≫ (constantMaps K x y).hom = diagonal K _ by
    unfold p e; rw [Category.assoc,Iso.inv_hom_id,Category.comp_id],diagonal,uncurry_curry] at w
  apply uncurry_injective
  apply uncurry_injective
  conv_rhs => rw [act,uncurry_natural_right,diagonal,uncurry_natural_left,uncurry_curry]
  have q := congrArg uncurry w
  rw [uncurry_natural_left,uncurry_curry] at q
  exact congrArg ((α_ K Δ[1] (mappingSpace x y)).inv ≫ ((β_ K Δ[1]).hom ▷ _) ≫ (α_ _ _ _).hom ≫ ·) q.symm

open MotLocal MotKan

lemma post [C.Quasicategory] (x : Vertex C) (a : Vertex (Arr C))
    (ha : Good (readEdge a)) {y z : Vertex C}
    (hy : (src C).app _ a = y) (hz : (tgt C).app _ a = z) :
    ∃ (p : mappingSpace x y ⟶ mappingSpace x z) (t : mappingSpace x y ⟶ Tri C),
      Mot.WeakEquivalence p ∧ t ≫ edgeRestriction C 0 = SSet.const a ∧
      t ≫ edgeRestriction C 2 = forgetEndpoints _ _ ∧
      t ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _ := by
  subst y z
  let L := mappingSpace x ((src C).app _ a)
  have : HasLiftingProperty (Limits.initial.to L) (Post.short x a) :=
    Post.shortTrivial x a _ (MorphismProperty.monomorphisms.infer_property _)
  let q : CommSq (Limits.initial.to _) (Limits.initial.to L) (Post.short x a) (𝟙 L) :=
    ⟨Limits.initial.hom_ext _ _⟩
  have := mappingKan x ((src C).app _ a)
  have := mappingKan x ((tgt C).app _ a)
  refine ⟨q.lift ≫ Post.long x a,q.lift ≫ Post.tri x a,?_,?_,?_,rfl⟩
  · apply (weakIso _).mpr
    exact (sectionIso _ (Post.shortTrivial x a) _ q.fac_right).comp
      (trivialIso _ (Post.longTrivial x a ha))
  · rw [Category.assoc,(Post.info x a).1,comp_const]
  · change (q.lift ≫ Post.short x a) ≫ forgetEndpoints _ _ = _
    rw [q.fac_right,Category.id_comp]

theorem limit [C.Quasicategory] (h : Contracts K) {F : K ⟶ C}
    (c : Vertex (Mot.cones F)) (hc : Good (readEdge c.val.2)) : IsLimit F c := by
  apply (MotMappingExistence.isLimit_iff F c).mpr
  intro x
  obtain ⟨p,wp,hp⟩ := diagWeak h x c.val.1
  have e := c.property
  obtain ⟨q,t,wq,h₀,h₂,h₁⟩ := post ((diagonal K C).app _ x) c.val.2 hc
    (show (src _).app _ c.val.2 = (diagonal K C).app _ c.val.1 from (congrArg Prod.fst e).symm)
    (show (tgt _).app _ c.val.2 = Named F from (congrArg Prod.snd e).symm)
  refine ⟨p ≫ q,p ≫ t,?_,?_,?_,?_⟩
  · have := mappingKan x c.val.1
    have := mappingKan ((diagonal K C).app _ x) ((diagonal K C).app _ c.val.1)
    have := mappingKan ((diagonal K C).app _ x) (Named F)
    exact (weakIso _).mpr (((weakIso _).mp wp).comp ((weakIso _).mp wq))
  · rw [Category.assoc,h₀,comp_const]
  · rw [Category.assoc,h₂,hp]
  · rw [Category.assoc,h₁,Category.assoc]

end GeoVolumeTwo.MotCoherentDetection.Contracted

namespace GeoVolumeTwo.MotCoherentDetection.Contracted
open Mot SSet MotMappingCore MotMappingCore.Pointwise Mot.MappingUniversal
open MotLocal MotMappingPointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K C : SSet.{u+1}}

lemma allGood (e : Δ[1] ⟶ C) (h : Good (SSet.yonedaEquiv e)) (a : (Δ[1] : SSet) _⦋1⦌) :
    Good (e.app _ a) := by
  have cases : ∀ z : ⦋1⦌ ⟶ ⦋1⦌, z = 𝟙 _ ∨ z = SimplexCategory.const _ _ 0 ∨
      z = SimplexCategory.const _ _ 1 := by
    intro z
    have m :=  z.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    by_cases h0 : z.toOrderHom 0 = 0
    · by_cases h1 : z.toOrderHom 1 = 1
      · left; ext t; apply congrArg Fin.val; fin_cases t
        · exact h0
        · exact h1
      · right; left; ext t; apply congrArg Fin.val; fin_cases t
        · exact h0
        · change z.toOrderHom 1 = 0; exact (by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) _ h1
    · right; right; ext t; apply congrArg Fin.val; fin_cases t
      · change z.toOrderHom 0 = 1; exact (by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) _ h0
      · change z.toOrderHom 1 = 1; exact (by decide : ∀ x y : Fin 2, x ≤ y → x ≠ 0 → y = 1) _ _ m h0
  have cn (i : Fin 2) (w : stdSimplex.objEquiv a = SimplexCategory.const _ _ i) :
      Good (e.app _ a) := by
    have v : a = (Δ[1] : SSet).σ 0 (stdSimplex.obj₀Equiv.symm i) :=
      stdSimplex.objEquiv.injective w
    rw [v,SSet.σ_naturality_apply]
    exact goodConstant _ _
  rcases cases (stdSimplex.objEquiv a) with w | w | w
  · rw [show a = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) from stdSimplex.objEquiv.injective w]
    exact h
  · exact cn 0 w
  · exact cn 1 w

lemma evalMap {B : SSet.{u+1}} (j : Vertex K) (f : B ⟶ C) :
    (ihom K).map f ≫ MappingCore.evaluate C j = MappingCore.evaluate B j ≫ f := by
  have e := uncurry_natural_left ((ihom K).map f) (𝟙 (Mapping K C))
  rw [Category.comp_id] at e
  have h : (ihom K).map f ≫ MappingCore.evaluate C j =
      lift (SSet.const j) (𝟙 _) ≫ uncurry ((ihom K).map f) := by rw [e]; rfl
  rw [h,show (ihom K).map f = 𝟙 _ ≫ (ihom K).map f from (Category.id_comp _).symm,
    uncurry_natural_right]
  rfl

theorem anyCone (h : Contracts K) [C.Quasicategory] (s : K ⟶ Δ[1])
    (c : Vertex (Mot.cones s)) (e : Δ[1] ⟶ C) (he : Good (SSet.yonedaEquiv e)) :
    IsLimit _ ((mapCone s e).app _ c) := by
  apply limit h
  change Good (readSimplex (SSet.const (X := pt) ((act ((ihom K).map e)).app _ c.val.2)))
  rw [← SSet.const_comp,readAct]
  apply detect
  intro j
  rw [← NatTrans.comp_app_apply,evalMap]
  exact allGood e he _

end GeoVolumeTwo.MotCoherentDetection.Contracted

namespace GeoVolumeTwo.MotCoherentDetection.ConeTest
open Mot SSet MotMappingCore MotMappingCore.Pointwise Mot.MappingUniversal
open MotSite Mot.Motivic Components MotMappingPointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {k : Type u} [Field k] {M : Model k} {D : Components.Family k}
variable {K : SSet.{u+1}} (E : TestArrow M D)

abbrev arrowDiagram := SSet.yonedaEquiv.symm E.edge.edge

lemma localArrow (j : Vertex (Δ[1] : SSet.{u+1})) :
    IsLocal M ((arrowDiagram E).app _ j) := by
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  have e (l : Fin 2) : (arrowDiagram E).app _ (stdSimplex.obj₀Equiv.symm l.rev) =
      (P k).δ l E.edge.edge := by
    rw [← Components.evalName (arrowDiagram E) (stdSimplex.obj₀Equiv.symm l.rev)]
    exact MotLocal.pointEnd E.edge.edge l
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 2) = (1 : Fin 2).rev by decide,e,E.edge.src_eq]
    exact E.left
  · rw [show (⟨1, by decide⟩ : Fin 2) = (0 : Fin 2).rev by decide,e,E.edge.tgt_eq]
    exact E.right

lemma viaEdge {Y Z : SSet.{u+1}} [Z.Quasicategory] (h : Contracted.Contracts K)
    (s : K ⟶ Δ[1]) (c : Vertex (Mot.cones s)) (e : Y _⦋1⦌) (G : Y ⟶ Z)
    (he : Good (G.app _ e)) :
    IsLimit _ ((mapCone (s ≫ SSet.yonedaEquiv.symm e) G).app _
      ((mapCone s (SSet.yonedaEquiv.symm e)).app _ c)) := by
  rw [← composeCone]
  refine Contracted.anyCone h s c (SSet.yonedaEquiv.symm e ≫ G) ?_
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  exact he

lemma arrowGerms (h : Contracted.Contracts K) (s : K ⟶ Δ[1]) (c : Vertex (Mot.cones s)) :
    Germwise (F := s ≫ arrowDiagram E) D ((mapCone s (arrowDiagram E)).app _ c) := by
  have := MotMappingCore.spaces.{u}.1
  intro X x
  exact viaEdge h s c E.edge.edge (Components.restrict x ≫ D X x)
    (E.germ X x E.edge.edge (Set.mem_singleton _))

theorem arrowTestOfComponentSurj [K.Finite] (hD : Colimits D) (g : ComponentSurj M D)
    (h : Contracted.Contracts K) (s : K ⟶ Δ[1]) (c : Vertex (Mot.cones s))
    (d : Vertex (Mot.cones (s ≫ arrowDiagram E))) (hd : IsLimit _ d)
    (a : Edge ((mapCone s (arrowDiagram E)).app _ c) d) (X : Site k) :
    Function.Surjective (push ((a.map (first _ _)).map (MappingCore.evaluate Spaces (node X)))) :=
  coneSurjectiveOfComponentSurj (F := s ≫ arrowDiagram E) M D hD g (fun j => localArrow E (s.app _ j)) (arrowGerms E h s c)
    (localArrow E c.val.1) hd a X

theorem arrowTest [K.Finite] (hD : Colimits D) (g : Gluing M D)
    (h : Contracted.Contracts K) (s : K ⟶ Δ[1]) (c : Vertex (Mot.cones s))
    (d : Vertex (Mot.cones (s ≫ arrowDiagram E))) (hd : IsLimit _ d)
    (a : Edge ((mapCone s (arrowDiagram E)).app _ c) d) (X : Site k) :
    Function.Surjective (push ((a.map (first _ _)).map (MappingCore.evaluate Spaces (node X)))) :=
  arrowTestOfComponentSurj E hD (globalSurj M D hD (emptyLifts M D) g) h s c d hd a X
end GeoVolumeTwo.MotCoherentDetection.ConeTest
