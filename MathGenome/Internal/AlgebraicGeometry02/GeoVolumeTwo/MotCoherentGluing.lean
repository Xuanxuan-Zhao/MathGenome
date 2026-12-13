import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Functor.Currying
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentGluing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentConeTools

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Limits (pullback)
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCoherentDetection
open Mot MotSite MotGerms Mot.Motivic Components MotDetection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SquareLifting
variable {k : Type u} [Field k] {M : Model k} {D : Family k}

structure Frame (k : Type u) [Field k] where
  X : Site k
  U : Site k
  V : Site k
  W : Site k
  j : U ⟶ X
  p : V ⟶ X
  a : W ⟶ U
  b : W ⟶ V
  el : Elementary (MotSite.arrow j) (MotSite.arrow p)
  pb : IsPullback (MotSite.arrow a) (MotSite.arrow b) (MotSite.arrow j) (MotSite.arrow p)

structure Refinement (s t : Frame k) where
  i : t.X ⟶ s.X
  l : t.U ⟶ s.U
  r : t.V ⟶ s.V
  w : t.W ⟶ s.W
  left : l ≫ s.j = t.j ≫ i
  right : r ≫ s.p = t.p ≫ i
  fst : w ≫ s.a = t.a ≫ l
  snd : w ≫ s.b = t.b ≫ r

def SiteGluing (M : Model k) (D : Family k) : Prop :=
  ∀ (E : TestArrow M D) (s : Frame k) (y : sections E.target s.X),
    E.solved y s.j → E.solved y s.p →
    ∃ (F : TestArrow M D) (z : sections F.target s.W),
      ∀ (t : Frame k) (r : Refinement s t), F.solved z r.w → E.solved y r.i

variable {T L R A B' C : SchemeOverRing k}
abbrev rep {A : SchemeOverRing k} (h : smProperty k A) : Site k :=
  toSkeleton (⟨A,h⟩ : Sm k)

def iso {A : SchemeOverRing k} (h : smProperty k A) : obj (rep h) ≅ A :=
  (smProperty k).ι.mapIso (fromSkeletonToSkeletonIso (⟨A,h⟩ : Sm k))

abbrev underlying {A : SchemeOverRing k} (h : smProperty k A) :=
  (Over.forget _).mapIso (iso h)

def toSite (ha : smProperty k A) (hb : smProperty k B') (f : A ⟶ B') :
    rep ha ⟶ rep hb :=
  (forgetSite k).preimage ((iso ha).hom ≫ f ≫ (iso hb).inv)

lemma nat (ha : smProperty k A) (hb : smProperty k B') (f : A ⟶ B') :
    (underlying ha).hom ≫ f.left = MotSite.arrow (toSite ha hb f) ≫ (underlying hb).hom := by
  change (iso ha).hom.left ≫ f.left = ((forgetSite k).map _).left ≫ (iso hb).hom.left
  rw [toSite,Functor.map_preimage,← Over.comp_left,← Over.comp_left]
  simp

lemma comm (ha : smProperty k A) (hb : smProperty k B') (hc : smProperty k C)
    (ht : smProperty k T) {f : A ⟶ B'} {g : B' ⟶ T} {p : A ⟶ C} {q : C ⟶ T}
    (h : f ≫ g = p ≫ q) :
    toSite ha hb f ≫ toSite hb ht g = toSite ha hc p ≫ toSite hc ht q := by
  apply (forgetSite k).map_injective
  simp only [Functor.map_comp,toSite,Functor.map_preimage,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc f, h, Category.assoc]

variable (ht : smProperty k T) (hl : smProperty k L) (hr : smProperty k R)
  (j : L ⟶ T) (p : R ⟶ T) (el : Elementary j.left p.left)
include ht hl hr in
lemma overlapGood (e : Elementary j.left p.left) : smProperty k (change j p) :=
  (MotSite.squares j p (𝟙 _) ht hl hr ht e).1

def frame (ht : smProperty k T) (hl : smProperty k L) (hr : smProperty k R)
    (j : L ⟶ T) (p : R ⟶ T) (e : Elementary j.left p.left) : Frame k :=
  let hw := overlapGood ht hl hr j p e
  { X := rep ht
    U := rep hl
    V := rep hr
    W := rep hw
    j := toSite hl ht j
    p := toSite hr ht p
    a := toSite hw hl (FullSlice.squareLeft j p)
    b := toSite hw hr (changedMap j p)
    el := elementaryIso e (underlying hl) (underlying hr) (underlying ht) (nat _ _ _) (nat _ _ _)
    pb := (IsPullback.of_hasPullback j.left p.left).of_iso'
      (underlying hw) (underlying hl) (underlying hr) (underlying ht)
      (nat hw hl (FullSlice.squareLeft j p)) (nat hw hr (changedMap j p)) (nat _ _ _) (nat _ _ _) }

def overlapMap (c : Cut j p) : change c.a c.b ⟶ change j p :=
  Over.homMk c.onOverlap (by
    change c.onOverlap ≫ pullback.snd _ _ ≫ R.hom = pullback.snd _ _ ≫ c.right.hom
    rw [← Category.assoc,Cut.onOverlap,pullback.lift_snd,Category.assoc,Over.w])

def refinement (c : Cut j p) : Refinement (frame ht hl hr j p el) (frame c.hb c.hl c.hr c.a c.b c.el) where
  i := toSite c.hb ht c.i
  l := toSite c.hl hl c.l
  r := toSite c.hr hr c.r
  w := toSite (overlapGood c.hb c.hl c.hr c.a c.b c.el) (overlapGood ht hl hr j p el) (overlapMap j p c)
  left := comm _ _ _ _ c.wl
  right := comm _ _ _ _ c.wr
  fst := comm _ _ _ _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  snd := comm _ _ _ _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

lemma sieveRep {Y : Site k} (E : TestArrow M D) (y : sections E.target Y)
    (ha : smProperty k A) (f : A ⟶ obj Y) :
    E.sieve y f.left ↔ E.solved y ((forgetSite k).preimage ((iso ha).hom ≫ f)) := by
  rw [← E.sieve_iff]
  unfold MotSite.arrow
  rw [Functor.map_preimage,Over.comp_left]
  constructor
  · exact fun w => (E.sieve y).downward_closed w _
  · intro w
    have v := (E.sieve y).downward_closed w (iso ha).inv.left
    rwa [← Category.assoc,← Over.comp_left,Iso.inv_hom_id,Over.id_left,Category.id_comp] at v

lemma pullRep {Y : Site k} (E : TestArrow M D) (y : sections E.target Y)
    (ha : smProperty k A) (ht : smProperty k T) (f : T ⟶ obj Y) (g : A ⟶ T) :
    (E.sieve y).pullback f.left g.left ↔
      E.solved (res E.target ((forgetSite k).preimage ((iso ht).hom ≫ f)) y)
        (toSite ha ht g) := by
  change E.sieve y (g ≫ f).left ↔ _
  rw [sieveRep E y ha]
  have q : (forgetSite k).preimage ((iso ha).hom ≫ g ≫ f) =
      toSite ha ht g ≫ (forgetSite k).preimage ((iso ht).hom ≫ f) := by
    apply (forgetSite k).map_injective
    simp only [Functor.map_comp,toSite,Functor.map_preimage,Category.assoc,Iso.inv_hom_id_assoc]
  rw [q]
  unfold TestArrow.solved
  rw [res_comp]

theorem gluing (g : SiteGluing M D) : Gluing M D := by
  rintro T L R S ht hl hr ⟨E,Y,y,f,rfl⟩ j p e u v
  obtain ⟨F,z,h⟩ := g E (frame ht hl hr j p e) _
    ((pullRep E y hl ht f j).mp u) ((pullRep E y hr ht f p).mp v)
  let hw := overlapGood ht hl hr j p e
  refine ⟨(F.sieve z).pullback (iso hw).inv.left,⟨F,_,z,(iso hw).inv,rfl⟩,?_⟩
  intro c w
  apply (pullRep E y c.hb ht f c.i).mpr
  apply h _ (refinement ht hl hr j p e c)
  exact (sieveRep F z (overlapGood c.hb c.hl c.hr c.a c.b c.el)
    (overlapMap j p c ≫ (iso hw).inv)).mp w

theorem surj (hD : Colimits D) (g : SiteGluing M D) : ComponentSurj M D :=
  globalSurj M D hD (emptyLifts M D) (gluing g)

open SSet MotMappingCore

abbrev forkShape : SSet.{u+1} := Λ[2,2]

def tip : Vertex forkShape.{u} :=
  ⟨stdSimplex.obj₀Equiv.symm 2,by
    intro h
    rw [Set.eq_univ_iff_forall] at h
    rcases h 0 with ⟨k,hk⟩|hk
    · exact (by decide : (2 : Fin 3) ≠ 0) hk
    · exact (by decide : (0 : Fin 3) ≠ 2) hk⟩

def squeeze : forkShape.{u} ⊗ Δ[1] ⟶ forkShape.{u} where
  app m := ↾fun z => ⟨stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom z.2 j = 0 then stdSimplex.asOrderHom z.1.val j else 2, by
      intro i j h
      have h₁ := (stdSimplex.asOrderHom z.1.val).monotone h
      have h₂ := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact h₁
      · exact Fin.le_last _
      · exact False.elim (hi (le_antisymm (h₂.trans_eq hj) (Fin.zero_le _)))
      · exact le_rfl⟩,by
    intro h
    apply z.1.property
    rw [Set.eq_univ_iff_forall] at h ⊢
    intro j
    rcases h j with ⟨k,hk⟩|hk
    · change (if stdSimplex.asOrderHom z.2 k = 0 then stdSimplex.asOrderHom z.1.val k else 2) = j at hk
      split at hk
      · exact Or.inl ⟨k,hk⟩
      · exact Or.inr hk.symm
    · exact Or.inr hk⟩
  naturality := by intros; rfl

lemma squeezeEnds : ι₀ ≫ squeeze.{u} = 𝟙 _ ∧ ι₁ ≫ squeeze.{u} = SSet.const tip := by
  constructor <;> ext m z <;> apply Subtype.ext <;> apply stdSimplex.ext <;> intro i <;> rfl

def fold : forkShape.{u} ⟶ Δ[1] := (SSet.horn 2 2).ι ≫ stdSimplex.σ 0

def startCone (s : forkShape.{u} ⟶ Δ[1]) : Vertex (Mot.cones s) := by
  let y : Vertex (Δ[1] : SSet.{u+1}) := stdSimplex.obj₀Equiv.symm 0
  let H := curry ((s ▷ Δ[1]) ≫ MotKan.shrink 1)
  have ends : MappingCore.atEnd 0 (𝟙_ SSet) ≫ (ρ_ Δ[1]).hom ≫ H =
      SSet.const y ≫ diagonal forkShape _ ∧
      MappingCore.atEnd 1 (𝟙_ SSet) ≫ (ρ_ Δ[1]).hom ≫ H =
      SSet.const y ≫ fixedDiagram s := by
    constructor
    · apply uncurry_injective
      unfold H diagonal
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
      rfl
    · apply uncurry_injective
      unfold H fixedDiagram name
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,← Category.assoc,
        uncurry_natural_left,uncurry_natural_left,uncurry_curry]
      ext m z; apply stdSimplex.ext; intro i; rfl
 
  exact (makePath (SSet.const y) _ ends).app _ PUnit.unit

section Cocone
variable {J C₀ : SSet.{u+1}}

lemma realizeCocone (f : J ⟶ C₀) (x : Vertex C₀) (H : Δ[1] ⊗ J ⟶ C₀)
    (a : MappingCore.atEnd 0 J ≫ H = f) (b : MappingCore.atEnd 1 J ≫ H = SSet.const x) :
    ∃ c : Vertex (cocones f), apex f c = x ∧ uncurry (legs f c) = H := by
  let g := curry ((β_ J Δ[1]).hom ≫ H)
  let r := (ρ_ Δ[1]).hom ≫ g
  have ends : MappingCore.atEnd 0 (𝟙_ SSet) ≫ r = SSet.const x ≫ fixedDiagram f ∧
      MappingCore.atEnd 1 (𝟙_ SSet) ≫ r = SSet.const x ≫ diagonal J C₀ := by
    unfold r g
    constructor
    · apply uncurry_injective
      unfold fixedDiagram name
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,← Category.assoc,
        uncurry_natural_left,uncurry_natural_left,uncurry_curry]
      exact congrArg ((ρ_ J).hom ≫ ·) a
    · apply uncurry_injective
      unfold diagonal
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
      exact congrArg ((ρ_ J).hom ≫ ·) b
  let c : Vertex (cocones f) := (makePath (SSet.const x) r ends).app _ PUnit.unit
  refine ⟨c,?_,?_⟩
  · change (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit = x
    simp
  have e : SSet.const (X := 𝟙_ SSet) c.val.2 = curry r := by
    ext n z
    have h := NatTrans.naturality_apply (curry r) (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit
    exact h.symm
  unfold legs
  dsimp only
  rw [e,uncurry_curry,uncurry_curry]
  unfold r g
  rw [Iso.inv_hom_id_assoc,uncurry_curry ]
  rfl

variable {I : Type (u+1)} [Category.{u} I] (x : I)

def collapse : Fin 2 × Over x ⥤ I :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (show Over.forget x ⟶ (Functor.const (Over x)).obj x from
      {app := fun a => a.hom, naturality := by intro A B f; exact (Over.w f).trans (Category.comp_id _).symm}))

def prism : Δ[1] ⊗ nerve (Over x) ⟶ nerve I where
  app n := ↾fun z => ((stdSimplex.objEquiv z.1).toOrderHom.monotone.functor.prod' z.2) ⋙ collapse x
  naturality := by intros; rfl

lemma prismStart : MappingCore.atEnd 0 _ ≫ prism x = nerveMap (Over.forget x) := by
  ext n z
  apply Functor.hext
  · intro i; rfl
  · intro i j a
    exact heq_of_eq (Category.id_comp _)

lemma prismEnd : MappingCore.atEnd 1 _ ≫ prism x = SSet.const (nerveEquiv.symm x) := by
  ext n z
  apply Functor.hext
  · intro i; rfl
  · intro i j a
    exact heq_of_eq (Category.id_comp (𝟙 x))

lemma prismEdge (y : Over x) :
    (prism x).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      (nerve (Over x)).σ 0 (nerveEquiv.symm y)) = (nerve.edgeMk y.hom).edge := by
  apply Functor.hext
  · intro i; fin_cases i <;> rfl
  · intro i j a
    fin_cases i <;> fin_cases j
    all_goals try exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom a))
    all_goals exact heq_of_eq (Category.comp_id _)

end Cocone

lemma Frame.commutative (s : Frame k) : s.a ≫ s.j = s.b ≫ s.p := by
  apply (forgetSite k).map_injective
  rw [Functor.map_comp,Functor.map_comp]
  exact Over.OverMorphism.ext s.pb.w

lemma spanOver (s : Frame k) :
    ∃ d : Span ⟶ nerve (Over s.X),
      branch 2 (by decide) ≫ d = SSet.yonedaEquiv.symm
        (nerve.edgeMk (Over.homMk s.a (rfl : s.a ≫ s.j = s.a ≫ s.j) :
          Over.mk (s.a ≫ s.j) ⟶ Over.mk s.j)).edge ∧
      branch 1 (by decide) ≫ d = SSet.yonedaEquiv.symm
        (nerve.edgeMk (Over.homMk s.b s.commutative.symm :
          Over.mk (s.a ≫ s.j) ⟶ Over.mk s.p)).edge := by
  let l : Over.mk (s.a ≫ s.j) ⟶ Over.mk s.j := Over.homMk s.a rfl
  let r : Over.mk (s.a ≫ s.j) ⟶ Over.mk s.p := Over.homMk s.b s.commutative.symm
  have w : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (nerve.edgeMk l).edge =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (nerve.edgeMk r).edge := by
    rw [Edge.δ_one_yonedaEquiv_symm,Edge.δ_one_yonedaEquiv_symm]
  exact ⟨horn₂₀.isPushout.desc _ _ w,horn₂₀.isPushout.inl_desc _ _ w,
    horn₂₀.isPushout.inr_desc _ _ w⟩

lemma componentPrism {I : Type (u+1)} [Category.{u} I] {x : I}
    {J : SSet.{u+1}} {d : J ⟶ nerve (Over x)}
    {f : J ⟶ nerve I} {c : Vertex (cocones f)}
    (h : uncurry (legs f c) = (Δ[1] ◁ d) ≫ prism x)
    (a : Δ[1] ⟶ J) {w y : Over x} (l : w ⟶ y)
    (e : a ≫ d = SSet.yonedaEquiv.symm (nerve.edgeMk l).edge) :
    Relations.component (legs f c) (a.app _ (stdSimplex.obj₀Equiv.symm 1)) =
      (nerve.edgeMk y.hom).edge := by
  let z := a.app _ (stdSimplex.obj₀Equiv.symm 1)
  have hz : d.app _ z = nerveEquiv.symm y := by
    change (a ≫ d).app _ _ = _
    rw [e]
    rw [show (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u+1}) _⦋0⦌) = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) by decide]
    exact (nerve.edgeMk l).tgt_eq
  rw [Relations.component,← SSet.const_comp,uncurry_natural_left]
  change (uncurry (legs f c)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
    J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) = _
  rw [h, show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  change (prism x).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),d.app _ (J.map (SimplexCategory.σ 0).op z)) = _
  rw [NatTrans.naturality_apply d,hz]
  exact prismEdge x y

abbrev Frame.leftMap (s : Frame k) : Over.mk (s.a ≫ s.j) ⟶ Over.mk s.j := Over.homMk s.a rfl
abbrev Frame.rightMap (s : Frame k) : Over.mk (s.a ≫ s.j) ⟶ Over.mk s.p :=
  Over.homMk s.b s.commutative.symm

theorem squareTest (s : Frame k) (d : Span ⟶ nerve (Over s.X))
    (a : branch 2 (by decide) ≫ d = SSet.yonedaEquiv.symm (nerve.edgeMk s.leftMap).edge)
    (b : branch 1 (by decide) ≫ d = SSet.yonedaEquiv.symm (nerve.edgeMk s.rightMap).edge) :
    ∃ c : Vertex (cocones (d ≫ nerveMap (Over.forget s.X))), Square c ∧
      apex _ c = nerveEquiv.symm s.X ∧ uncurry (legs _ c) = (Δ[1] ◁ d) ≫ prism s.X := by
  let f := d ≫ nerveMap (Over.forget s.X)
  have e (i : Fin 2) : MappingCore.atEnd i _ ≫ (Δ[1] ◁ d) ≫ prism s.X =
      d ≫ MappingCore.atEnd i _ ≫ prism s.X := by rfl
  obtain ⟨c,hx,hc⟩ := realizeCocone f (nerveEquiv.symm s.X) ((Δ[1] ◁ d) ≫ prism s.X)
    (by rw [e,prismStart]) (by rw [e,prismEnd,SSet.comp_const])
  have l : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = (nerve.edgeMk s.a).edge := by
    unfold f
    rw [← Category.assoc,a,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    apply Functor.hext
    · intro i; fin_cases i <;> rfl
    · intro i j a; fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom a))
  have r : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = (nerve.edgeMk s.b).edge := by
    unfold f
    rw [← Category.assoc,b,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    apply Functor.hext
    · intro i; fin_cases i <;> rfl
    · intro i j a; fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom a))
  have j := componentPrism hc _ _ a
  have p := componentPrism hc _ _ b
  exact ⟨c,⟨s.W,s.U,s.V,s.X,s.a,s.b,s.j,s.p,s.el,s.pb,hx,l,r,j,p⟩,hx,hc⟩

open SSet.HomotopyCategory MotMappingCore.Pointwise
section Action
variable {x y z : Vertex Spaces.{u}}

def actHo (f : mk x ⟶ mk y) : π x → π y :=
  have := MotMappingCore.spaces.{u}.1
  push (representative f).choose

lemma actEdge (e : Edge x y) (a : π x) : actHo (homMk e) a = push e a := by
  have := MotMappingCore.spaces.{u}.1
  obtain ⟨t⟩ := triangle (representative (homMk e)).choose (.id _) e
    (by rw [homMk_id,Category.comp_id]; exact (representative _).choose_spec)
  have h := MotFiltered.Pieces.piTriangle t a
  rw [MotFiltered.Pieces.actionId,mapπ₀_id_apply] at h
  exact h.symm

lemma actComp (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) (a : π x) :
    actHo (f ≫ g) a = actHo g (actHo f a) := by
  have := MotMappingCore.spaces.{u}.1
  obtain ⟨t⟩ := triangle (representative f).choose (representative g).choose
    (representative (f ≫ g)).choose (by
      erw [(representative f).choose_spec,(representative g).choose_spec,
        (representative (f ≫ g)).choose_spec])
  exact MotFiltered.Pieces.piTriangle t a

def pointMap (x y : Vertex Spaces.{u}) : π y → (mk x ⟶ mk y) :=
  π₀.lift (fun a => homMk (Evaluation.asEdge (x := x) (y := y) (SSet.const a))) (by
    intro a b e
    apply Evaluation.stepEq
    refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge,?_,?_⟩
    · rw [← Category.assoc,show ι₀ ≫ snd (Filtered.Obj x) Δ[1] =
        SSet.const (stdSimplex.objEquiv.symm (SimplexCategory.δ 1)) from rfl,SSet.const_comp]
      exact congrArg (SSet.const (X := Filtered.Obj x)) e.src_eq
    · rw [← Category.assoc,show ι₁ ≫ snd (Filtered.Obj x) Δ[1] =
        SSet.const (stdSimplex.objEquiv.symm (SimplexCategory.δ 0)) from rfl,SSet.const_comp]
      exact congrArg (SSet.const (X := Filtered.Obj x)) e.tgt_eq)

lemma pointBijective (h : Filtered.Obj x = 𝟙_ SSet) (p : Vertex (Filtered.Obj x)) :
    Function.Bijective (fun f : mk x ⟶ mk y => actHo f (π₀.mk p)) := by
  have := MotMappingCore.spaces.{u}.1
  refine Function.bijective_iff_has_inverse.mpr ⟨pointMap x y,?_,?_⟩
  · intro f
    obtain ⟨a,ha⟩ := representative f
    change Edge x y at a
    change pointMap x y (actHo f (π₀.mk p)) = f
    rw [← ha,actEdge a]
    change homMk (Evaluation.asEdge (x := x) (y := y)
      (SSet.const ((Filtered.action a).app _ p))) = _
    have id : SSet.const (X := Filtered.Obj x) p = 𝟙 _ := by
      generalize Filtered.Obj x = X at h p ⊢
      subst X
      exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [← SSet.const_comp,id,Category.id_comp,Evaluation.recover]
  · intro b
    obtain ⟨v,rfl⟩ := π₀.mk_surjective b
    change actHo (homMk (Evaluation.asEdge (x := x) (y := y) (SSet.const v))) _ = _
    rw [actEdge,push,Evaluation.readAction,mapπ₀_mk]
    simp

end Action

open Mot.MappingCore
open MotMappingPointwise (readSimplex readAct readFace)
open MotCompact (homBijection edge simplex simplexEnd)
abbrev value (X : Site k) : P k ⟶ Spaces.{u} := evaluate Spaces.{u} (node X)
abbrev reprAt (M : Model k) (X : Site k) := M.j.app (op ⦋0⦌) (nerveEquiv.symm X)

def mapHo {C C' : SSet.{u+1}} (v : C ⟶ C') {A F : Vertex C} (a : mk A ⟶ mk F) :
    mk (v.app _ A) ⟶ mk (v.app _ F) :=
  (mapHomotopyCategory v).map (X := mk A) (Y := mk F) a

def coordinate {A F : Vertex (P k)} (X : Site k) (p : π ((value X).app _ A))
    (a : mk A ⟶ mk F) : π ((value X).app _ F) :=
  actHo (x := (value X).app _ A) (y := (value X).app _ F) (mapHo (value X) a) p

lemma coordinateEdge {A F : Vertex (P k)} (X : Site k) (p : π ((value X).app _ A))
    (a : Edge A F) : coordinate X p (homMk a) = push (a.map (value X)) p := by
  unfold coordinate mapHo
  rw [mapHomotopyCategory_map_homMk,actEdge]

lemma coordinateComp {A F G : Vertex (P k)} (X : Site k) (p : π ((value X).app _ A))
    (a : mk A ⟶ mk F) (e : Edge F G) :
    coordinate X p (a ≫ homMk e) = push (e.map (value X)) (coordinate X p a) := by
  unfold coordinate mapHo
  rw [Functor.map_comp,mapHomotopyCategory_map_homMk,actComp,actEdge]

lemma universalAt {C : SSet.{u+1}} [C.Quasicategory] {A F : Vertex C}
    (v : C ⟶ Spaces.{u}) {pt : Vertex Spaces.{u}} (ht : Filtered.Obj pt = 𝟙_ SSet)
    (p : Vertex (Filtered.Obj pt)) (t : Edge pt (v.app _ A))
    (e : mappingSpace A F ⟶ mappingSpace pt (v.app _ F)) (he : Mot.WeakEquivalence e)
    (H : mappingSpace A F ⟶ Mapping Δ[2] Spaces)
    (h₂ : H ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm t.edge)))
    (h₀ : H ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map v)
    (h₁ : H ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    Function.Bijective (fun a : mk A ⟶ mk F =>
      actHo (x := v.app _ A) (y := v.app _ F) (mapHo v a) (push t (π₀.mk p))) := by
  have := MotMappingCore.spaces.{u}.1
  let g := fun a : mk A ⟶ mk F => homMk t ≫ mapHo v a
  have hg : Function.Bijective g := by
    apply homBijection e he
    intro a
    unfold g mapHo
    rw [mapHomotopyCategory_map_homMk]
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk (readSimplex (SSet.const a ≫ H)) ?_ ?_ ?_
    · rw [readFace,Category.assoc,h₂,SSet.comp_const]
      exact (MotCompact.simplexNamed _).trans (Equiv.apply_symm_apply _ _)
    · rw [readFace,Category.assoc,h₀,← Category.assoc]
      exact readAct _ _
    · rw [readFace,Category.assoc,h₁,← Category.assoc,SSet.const_comp]
      rfl
  have h := (pointBijective (y := v.app _ F) ht p).comp hg
  simpa only [Function.comp_def,g,actComp,actEdge] using h

namespace Slice
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
variable {C T U : SSet.{u+1}} {y : Vertex C}

abbrev OverTarget (y : Vertex C) := paths (𝟙 C) (SSet.const y)
abbrev forget (y : Vertex C) : OverTarget y ⟶ C := base _ _
abbrev line (y : Vertex C) : OverTarget y ⟶ Arr C := leg _ _

lemma fill [C.Quasicategory] (i : U ⟶ T) [Mono i] (d : T ⟶ Arr C)
    (b : T ⟶ OverTarget y) (a : U ⟶ Arr (OverTarget y))
    (h : b ≫ forget y = d ≫ tgt C)
    (s : a ≫ tgt _ = i ≫ b)
    (p : a ≫ act (forget y) = i ≫ d) :
    ∃ e : T ⟶ Arr (OverTarget y), e ≫ act (forget y) = d ∧
      e ≫ tgt _ = b ∧ i ≫ e = a := by
  obtain ⟨z,l,r,t,u⟩ := fillLim i d y (𝟙 C) (b ≫ line y) (a ≫ act (line y))
    (by rw [(endsOf b).1,tgt,ev]; exact congrArg (· ≫ 𝟙 C) h)
    (by rw [(endsOf b).2,tgt,ev,comp_const,comp_const])
    (by rw [tgt,ev,← Category.assoc,← s])
    (by rw [(arrSides a).1,show a ≫ act (base (𝟙 C) (SSet.const y)) = _ from p,Category.assoc])
    (by rw [(arrSides a).2,show a ≫ act (base (𝟙 C) (SSet.const y)) = _ from p,Category.assoc])
  obtain ⟨e,h₁,h₂⟩ := bundle d z l r
  refine ⟨e,h₁,?_,?_⟩
  · apply over_ext
    · change (e ≫ tgt _) ≫ base (𝟙 C) (SSet.const y) = _
      rw [tgt,← ev,h₁]; exact h.symm
    · change (e ≫ tgt _) ≫ leg (𝟙 C) (SSet.const y) = _
      rw [tgt,← ev,h₂]; exact t
  · apply arrExt
    · rw [Category.assoc,h₁]; exact p.symm
    · rw [Category.assoc,h₂]; exact u


open MotMappingPointwise.Border
lemma fillPath [C.Quasicategory] (d : T ⟶ Arr (Arr C))
    (b : T ⟶ Arr (OverTarget y)) (l r : T ⟶ Arr (OverTarget y))
    (h : b ≫ act (forget y) = d ≫ act (tgt C))
    (s₀ : l ≫ tgt _ = b ≫ src _) (s₁ : r ≫ tgt _ = b ≫ tgt _)
    (p₀ : l ≫ act (forget y) = d ≫ src _) (p₁ : r ≫ act (forget y) = d ≫ tgt _) :
    ∃ e : T ⟶ Arr (Arr (OverTarget y)), e ≫ act (act (forget y)) = d ∧
      e ≫ act (tgt _) = b ∧ e ≫ src _ = l ∧ e ≫ tgt _ = r := by
  have pair {A : SSet.{u+1}} (p : Arr (OverTarget y) ⟶ A) (g : T ⟶ Arr A)
      (a : l ≫ p = g ≫ src _) (c : r ≫ p = g ≫ tgt _) :
      uncurry (pairEnds l r) ≫ p = (∂Δ[1].ι ▷ T) ≫ uncurry g := by
    rw [← uncurry_natural_right,pairPost,← uncurry_pre_app]
    exact congrArg uncurry ((pairIff _ _ _).mpr ⟨a.symm,c.symm⟩).symm
  have : Mono (∂Δ[1].ι ▷ T) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have h := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) h
  obtain ⟨e,q,w,v⟩ := fill (∂Δ[1].ι ▷ T) (uncurry d) (uncurry b) (uncurry (pairEnds l r))
    (by rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry h)
    (pair _ _ s₀ s₁) (pair _ _ p₀ p₁)
  refine ⟨curry e,?_,?_,(pairIff _ _ _).mp ?_⟩
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,q]
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,w]
  · apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,v]

open MotMappingPointwise (edgeOf ident identEnd readIdent pt readEnd readSimplex readAct readFace)

lemma commute {x₀ x₁ x₂ x₃ : Vertex C} (a : Edge x₀ x₁) (b : Edge x₁ x₃)
    (c : Edge x₀ x₂) (d : Edge x₂ x₃) (z : pt ⟶ Arr (Arr C))
    (ha : readSimplex (z ≫ src _) = a.edge)
    (hb : readSimplex (z ≫ act (tgt _)) = b.edge)
    (hc : readSimplex (z ≫ act (src _)) = c.edge)
    (hd : readSimplex (z ≫ tgt _) = d.edge) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let v := readSimplex (Square.tri z 0)
  have l : C.δ 2 v = a.edge := by rw [show v = readSimplex (Square.tri z 0) from rfl,readFace,Square.bottom,ha]
  have r : C.δ 0 v = b.edge := by rw [show v = readSimplex (Square.tri z 0) from rfl,readFace,Square.right,hb]
  let w : Edge x₀ x₃ := ⟨C.δ 1 v,by
    erw [← δ_comp_δ_apply (i := 1) (j := 1) (by decide) v,l,a.src_eq],by
    erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide) v,r,b.tgt_eq]⟩
  have f : a.CompStruct b w := ⟨v,l,r,rfl⟩
  have g : c.CompStruct d w := by
    refine Edge.CompStruct.mk (readSimplex (Square.tri z 1)) ?_ ?_ ?_
    · rw [readFace,Square.left,hc]
    · rw [readFace,Square.top,hd]
    · change _ = C.δ 1 (readSimplex (Square.tri z 0))
      rw [readFace,readFace,Square.seam]
  exact (homMk_comp_homMk f).trans (homMk_comp_homMk g).symm

lemma liftTriangle [C.Quasicategory] (l r : pt ⟶ Arr (OverTarget y))
    (b : Vertex (OverTarget y)) (hl : l ≫ tgt _ = SSet.const b) (hr : r ≫ tgt _ = SSet.const b)
    (m : pt ⟶ Tri C)
    (h₁ : m ≫ edgeRestriction C 1 = l ≫ act (forget y))
    (h₀ : m ≫ edgeRestriction C 0 = r ≫ act (forget y)) :
    ∃ e : pt ⟶ Arr (Arr (OverTarget y)), e ≫ src _ = l ∧ e ≫ tgt _ = r ∧
      e ≫ act (tgt _) = ident b ∧
      (e ≫ act (src _)) ≫ act (forget y) = m ≫ edgeRestriction C 2 := by
  let a := l ≫ act (forget y)
  obtain ⟨d,f,g⟩ := Square.glue (deg 1 a) m ((degId 1 a 1 (.inl rfl)).trans h₁.symm)
  have h : ident b ≫ act (forget y) = d ≫ act (tgt C) := by
    rw [← Square.right,f,degConst 1 a l ((forget y).app _ b) 0 _ (.inr ⟨rfl,rfl⟩)]
    · apply uncurry_injective
      rw [ident,act,act,uncurry_natural_right,uncurry_natural_right,uncurry_curry,
        SSet.const_comp,SSet.comp_const]
    · unfold a
      rw [atI,ev,← show tgt _ = evalAt (OverTarget y) 1 1 from rfl,hl,SSet.const_comp]
  obtain ⟨e,hp,hb,el,er⟩ := fillPath d (ident b) l r h
    (hl.trans (identEnd b 0).symm) (hr.trans (identEnd b 1).symm)
    (by rw [← Square.bottom,f,degId 1 a 2 (.inr rfl)])
    (by rw [← Square.top,g,h₀])
  refine ⟨e,el,er,hb,?_⟩
  rw [← g,Square.left,← hp,Category.assoc,Category.assoc,act,act,act,act,
    ← Functor.map_comp,← Functor.map_comp]
  have w := ev (𝟙 _) (forget y) 0
  simp only [Category.id_comp] at w
  rw [src,src,w]

def nameEdge {a b : Vertex C} (f : Edge a b) : pt ⟶ Arr C :=
  SSet.const (Named (SSet.yonedaEquiv.symm f.edge))

lemma readName {a b : Vertex C} (f : Edge a b) : readSimplex (nameEdge f) = f.edge :=
  (MotCompact.simplexNamed _).trans (Equiv.apply_symm_apply _ _)

lemma nameEnds {a b : Vertex C} (f : Edge a b) :
    nameEdge f ≫ src _ = SSet.const a ∧ nameEdge f ≫ tgt _ = SSet.const b := by
  unfold nameEdge src tgt
  rw [SSet.const_comp,SSet.const_comp]
  let z := Named (SSet.yonedaEquiv.symm f.edge)
  have e : simplex z = f.edge := readName f
  exact ⟨congrArg (SSet.const (X := pt)) ((simplexEnd z 1).symm.trans
    ((congrArg (C.δ 1) e).trans f.src_eq)),congrArg (SSet.const (X := pt)) ((simplexEnd z 0).symm.trans
    ((congrArg (C.δ 0) e).trans f.tgt_eq))⟩

/-- A factorization of the underlying arrow can be lifted to the slice
with the specified composite, including its homotopy over the target. -/
lemma factor [C.Quasicategory] {a b c : Vertex (OverTarget y)}
    (l : mk a ⟶ mk b) (r : mk c ⟶ mk b)
    (g : mk ((forget y).app _ a) ⟶ mk ((forget y).app _ c))
    (h : g ≫ (mapHomotopyCategory (forget y)).map r = (mapHomotopyCategory (forget y)).map l) :
    ∃ q : mk a ⟶ mk c, q ≫ r = l ∧ (mapHomotopyCategory (forget y)).map q = g := by
  have : (OverTarget y).Quasicategory := pathsQuasi _ _
  obtain ⟨L,rfl⟩ := representative l
  obtain ⟨R,rfl⟩ := representative r
  obtain ⟨G,rfl⟩ := representative g
  rw [mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at h
  obtain ⟨t⟩ := triangle G (R.map (forget y)) (L.map (forget y)) h
  obtain ⟨m,hm⟩ := MotCompact.readSurjective (C := C) (n := 2) t.simplex
  have h₁ : m ≫ edgeRestriction C 1 = nameEdge L ≫ act (forget y) := by
    apply MotCompact.readInjective
    rw [← readFace,hm,readAct,readName]
    exact t.d₁
  have h₀ : m ≫ edgeRestriction C 0 = nameEdge R ≫ act (forget y) := by
    apply MotCompact.readInjective
    rw [← readFace,hm,readAct,readName]
    exact t.d₀
  obtain ⟨e,el,er,eb,ep⟩ := liftTriangle (nameEdge L) (nameEdge R) b
    (nameEnds L).2 (nameEnds R).2 m h₁ h₀
  let Q : Edge a c := edgeOf (e ≫ act (src _)) (by rw [src,ev]; exact (congrArg (· ≫ src _) el).trans (nameEnds L).1)
    (by rw [tgt,ev]; exact (congrArg (· ≫ src _) er).trans (nameEnds R).1)
  refine ⟨homMk Q,?_,?_⟩
  · have w := commute L (.id b) Q R e (by rw [el,readName]) (by rw [eb,readIdent]; rfl)
      rfl (by rw [er,readName])
    erw [homMk_id,Category.comp_id] at w
    exact w.symm
  · rw [mapHomotopyCategory_map_homMk]
    apply congrArg homMk
    apply Edge.ext
    change (forget y).app _ (readSimplex (e ≫ act (src _))) = G.edge
    rw [← readAct,ep,← readFace,hm]
    exact t.d₂
end Slice

namespace Diagonal
open MotMappingPointwise (mapCone)
open ConeTest
variable (E : TestArrow M D)

abbrev diagram := fold ≫ arrowDiagram E
abbrev cone : Vertex (Mot.cones (diagram E)) :=
  (mapCone fold (arrowDiagram E)).app _ (startCone fold)

lemma contraction : Contracted.Contracts forkShape.{u} := ⟨tip,squeeze,squeezeEnds⟩

structure Data where
  d : Vertex (Mot.cones (diagram E))
  hd : Mot.IsLimit (diagram E) d
  factor : Edge (cone E) d

lemma existsData : Nonempty (Data E) := by
  obtain ⟨d,h⟩ := limitExists (diagram E)
  obtain ⟨a⟩ := ConeTest.factor (cone E) d h
  exact ⟨⟨d,h,a⟩⟩

abbrev Data.map {E : TestArrow M D} (a : Data E) := a.factor.map (first _ _)

lemma test (hD : Colimits D) (a : Data E) :
    ∃ F : TestArrow M D, F.edge.edge = a.map.edge := by
  have l : IsLocal M (cone E).val.1 := localArrow E (startCone fold).val.1
  have r : IsLocal M a.d.val.1 := localOfLimit M (F := diagram E)
    (fun j => localArrow E (fold.app _ j)) a.d a.hd
  have g := comparison D (arrowGerms E contraction fold (startCone fold))
    (germOfLimit D hD a.d a.hd) a.factor
  suffices ∀ {x y : Vertex (P k)} (e : Edge x y), IsLocal M x → IsLocal M y →
      (∀ X t, Relations.Inverts {e.edge} (Components.restrict t ≫ D X t)) →
      ∃ F : TestArrow M D, F.edge.edge = e.edge from this a.map l r g
  intro x y e hx hy hg
  obtain ⟨U,rfl⟩ := MotFiltered.namedSurjective x
  obtain ⟨V,rfl⟩ := MotFiltered.namedSurjective y
  exact ⟨⟨U,V,e,hx,hy,hg⟩,rfl⟩

end Diagonal

variable {X Y : Site k}
abbrev evAll (k : Type u) [Field k] := uncurry (𝟙 (P k))

def along (F : Vertex (P k)) (f : Y ⟶ X) :
    Edge ((value X).app _ F) ((value Y).app _ F) :=
  ⟨(evAll k).app _ ((revEdge f).edge,(P k).σ 0 F), by
    change Spaces.δ 1 _ = _
    erw [← SSet.δ_naturality_apply]
    change (evAll k).app _ ((B k).op.δ 1 (revEdge f).edge,(P k).δ 1 ((P k).σ 0 F)) = _
    rw [(revEdge f).src_eq,show (P k).δ 1 ((P k).σ 0 F) = F from δ_comp_σ_succ_apply 0 _]
    change _ = (evAll k).app _ ((SSet.const (X := 𝟙_ SSet) (node X)).app _ PUnit.unit,F)
    rw [MotCompact.constZero], by
    change Spaces.δ 0 _ = _
    erw [← SSet.δ_naturality_apply]
    change (evAll k).app _ ((B k).op.δ 0 (revEdge f).edge,(P k).δ 0 ((P k).σ 0 F)) = _
    rw [(revEdge f).tgt_eq,show (P k).δ 0 ((P k).σ 0 F) = F from δ_comp_σ_self_apply 0 _]
    change _ = (evAll k).app _ ((SSet.const (X := 𝟙_ SSet) (node Y)).app _ PUnit.unit,F)
    rw [MotCompact.constZero]⟩

lemma alongName (F : (B k).op ⟶ Spaces.{u}) (f : Y ⟶ X) :
    (along (Named F) f).edge = ((revEdge f).map F).edge := by
  have q : ((B k).op ◁ SSet.const (X := 𝟙_ SSet) (Named F)) ≫ evAll k = (ρ_ _).hom ≫ F := by
    rw [constName,evAll,← uncurry_natural_left,Category.comp_id,show toUnit (𝟙_ SSet.{u+1}) = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋1⦌))
    (show ((B k).op ⊗ 𝟙_ SSet) _⦋1⦌ from ((revEdge f).edge,PUnit.unit))
  change (evAll k).app _ ((revEdge f).edge,(P k).map (SimplexCategory.σ 0).op (Named F)) = _
  rw [show SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 by decide]
  exact e

def transportπ {x y : Vertex Spaces.{u}} (e : x = y) : π x → π y := by subst y; exact id

lemma pushEq {x y x' y' : Vertex Spaces.{u}} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) (s : x = x') (t : y = y') (a : π x) :
    transportπ t (push e a) = push e' (transportπ s a) := by
  subst x' y'
  rw [show e = e' from Edge.ext h]
  rfl

lemma actAlong {A F : Vertex (P k)} (e : Edge A F) (f : Y ⟶ X)
    (p : π ((value X).app _ A)) :
    push (along F f) (push (e.map (value X)) p) =
      push (e.map (value Y)) (push (along A f) p) := by
  obtain ⟨U,rfl⟩ := MotFiltered.namedSurjective A
  obtain ⟨V,rfl⟩ := MotFiltered.namedSurjective F
  have r := evalName V (node Y)
  apply (show Function.Injective (transportπ r) from by
    generalize h : (value Y).app _ (Named V) = a at *
    exact (by cases r; exact fun _ _ e => e))
  rw [pushEq (along _ _) ((revEdge f).map V) (alongName _ _) (evalName _ _),
    pushEq (e.map _) (atStage e (node Y)) rfl (evalName _ _),
    pushEq (e.map _) (atStage e (node X)) rfl (evalName _ _),
    pushEq (along _ _) ((revEdge f).map U) (alongName _ _) (evalName _ _)]
  exact stageSquare e (revEdge f) _

abbrev jEdge (M : Model k) (f : Y ⟶ X) : Edge (reprAt M Y) (reprAt M X) :=
  (nerve.edgeMk f).map M.j

structure Universal (M : Model k) where
  p : ∀ X : Site k, π ((value X).app _ (reprAt M X))
  bij : ∀ X (F : Vertex (P k)), Function.Bijective (coordinate (F := F) X (p X))
  nat : ∀ {X Y : Site k} (f : Y ⟶ X),
    push (along (reprAt M X) f) (p X) = push ((jEdge M f).map (value Y)) (p Y)

lemma Universal.natural (u : Universal M) (f : Y ⟶ X) {F : Vertex (P k)}
    (a : HomotopyCategory.mk (reprAt M X) ⟶ HomotopyCategory.mk F) :
    push (along F f) (coordinate X (u.p X) a) =
    coordinate Y (u.p Y) (homMk (jEdge M f) ≫ a) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  obtain ⟨e,h⟩ := representative a
  change Edge (reprAt M X) F at e
  rw [← h,coordinateComp,coordinateEdge,coordinateEdge,actAlong,u.nat]

open MotMappingCore.Pointwise.Comparison

lemma movePoint {v w t : Vertex Spaces.{u}} (a : Edge t v) (b : Edge t w) (r : Edge v w)
    (z : (Arr Spaces.{u}) _⦋1⦌)
    (s : (src _).app _ z = Spaces.σ 0 t) (h : (tgt _).app _ z = r.edge)
    (l : simplex ((Arr Spaces).δ 1 z) = a.edge)
    (p : simplex ((Arr Spaces).δ 0 z) = b.edge) (x : π t) :
    push r (push a x) = push b x := by
  have e := Components.natural (𝟙 _) (Edge.mk' z) a b (Edge.id t) r l p s h x
  unfold push at *
  rw [MotFiltered.Pieces.actionId,mapπ₀_id_apply] at e
  exact e

open Mot.Yoneda (leftHalf rightHalf)

def inside : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ 0 ≫ SimplexCategory.δ 3
def outside : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ 1 ≫ SimplexCategory.δ 1
def keepEnd : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 0
def keepStart : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.σ 1

lemma collapseMap {B : SSet.{u+1}} (z : B _⦋1⦌) (a : ⦋1⦌ ⟶ ⦋3⦌) (b : ⦋3⦌ ⟶ ⦋1⦌)
    (i : Fin 2) (h : a ≫ b = SimplexCategory.σ 0 ≫ SimplexCategory.δ i) :
    B.map a.op (B.map b.op z) = B.σ 0 (B.δ i z) := by
  have w := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => B.map f.op) h
  simp only [op_comp,Functor.map_comp] at w
  exact ConcreteCategory.congr_hom w z

lemma keepMap {B : SSet.{u+1}} (z : B _⦋1⦌) (a : ⦋1⦌ ⟶ ⦋3⦌) (b : ⦋3⦌ ⟶ ⦋1⦌)
    (h : a ≫ b = 𝟙 _) :
    B.map a.op (B.map b.op z) = z := by
  have w := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => B.map f.op) h
  simp only [op_comp,Functor.map_comp,op_id] at w
  erw [B.map_id] at w
  exact ConcreteCategory.congr_hom w z

lemma twistFaces {B : SSet.{u+1}}
    (s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Arr Spaces.{u}) _⦋n⦌)
    (h : ∀ (n m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (d : ⦋n+n+1⦌ ⟶ ⦋m+m+1⦌),
      leftHalf n ≫ d = SimplexCategory.rev.map a ≫ leftHalf m →
      rightHalf n ≫ d = a ≫ rightHalf m →
      ∀ z, s n (B.map d.op z) = (Arr Spaces).map a.op (s m z))
    (z : B _⦋1⦌) :
    (Arr Spaces).δ 1 (s 1 (B.map keepEnd.op z)) = s 0 (B.σ 0 (B.δ 1 z)) ∧
    (Arr Spaces).δ 1 (s 1 (B.map keepStart.op z)) = s 0 (B.σ 0 (B.δ 0 z)) ∧
    (Arr Spaces).δ 0 (s 1 (B.map keepEnd.op z)) = s 0 z ∧
    (Arr Spaces).δ 0 (s 1 (B.map keepStart.op z)) = s 0 z := by
  have l := h 0 1 (SimplexCategory.δ 1) inside (by decide) (by decide)
  have r := h 0 1 (SimplexCategory.δ 0) outside (by decide) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · exact (l _).symm.trans (congrArg (s 0) (collapseMap z _ _ 1 (by decide)))
  · exact (l _).symm.trans (congrArg (s 0) (collapseMap z _ _ 0 (by decide)))
  · exact (r _).symm.trans (congrArg (s 0) (keepMap z _ _ (by decide)))
  · exact (r _).symm.trans (congrArg (s 0) (keepMap z _ _ (by decide)))

lemma coordinatesExist (M : Model k) : Nonempty (Universal M) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  obtain ⟨pt,ht,s,hs,h₀,h₁,h⟩ := M.yoneda
  let arrowAt := fun {X Y : Site k} (f : Y ⟶ X) => s 0 (nerve.edgeMk f).edge
  have src {X Y : Site k} (f : Y ⟶ X) : (evalAt Spaces 1 0).app _ (arrowAt f) = pt := by
    unfold arrowAt
    rw [h₀]
    simp
  have tgt {X Y : Site k} (f : Y ⟶ X) : (evalAt Spaces 1 1).app _ (arrowAt f) =
      (value Y).app _ (reprAt M X) := by
    unfold arrowAt
    rw [h₁,show leftHalf 0 = SimplexCategory.δ 1 by decide,show rightHalf 0 = SimplexCategory.δ 0 by decide]
    change (evAll k).app _ (opObjEquiv.symm ((B k).δ 1 (nerve.edgeMk f).edge),
      M.j.app _ ((B k).δ 0 (nerve.edgeMk f).edge)) = _
    rw [(nerve.edgeMk f).src_eq,(nerve.edgeMk f).tgt_eq]
    change _ = (evAll k).app _ ((SSet.const (X := 𝟙_ SSet) (node Y)).app _ PUnit.unit,reprAt M X)
    rw [MotCompact.constZero]
    rfl
  let t : ∀ {X Y : Site k}, (Y ⟶ X) → Edge pt ((value Y).app _ (reprAt M X)) :=
    fun {_ _} f => ⟨simplex (arrowAt f),(simplexEnd _ 1).trans (src f),(simplexEnd _ 0).trans (tgt f)⟩
  obtain ⟨p⟩ : Nonempty (Vertex (Filtered.Obj pt)) := by
    change Nonempty (Vertex (Diagram.objectSpace pt))
    rw [ht]
    exact ⟨PUnit.unit⟩
  have id (X : Site k) : (B k).σ 0 (nerveEquiv.symm X) = (nerve.edgeMk (𝟙 X)).edge := by
    rw [nerve.edgeMk_id]; rfl
  refine ⟨⟨fun X => push (t (𝟙 X)) (π₀.mk p),?_,?_⟩⟩
  · intro X F
    obtain ⟨e,H,_,he,_,_,a,c,d⟩ := h (nerveEquiv.symm X) F
    apply universalAt (value X) ht p (t (𝟙 X)) e he H _ c d
    have w : Named (SSet.yonedaEquiv.symm (t (𝟙 X)).edge) = arrowAt (𝟙 X) := by
      obtain ⟨f,hf⟩ := MotFiltered.namedSurjective (arrowAt (𝟙 X))
      change Named (SSet.yonedaEquiv.symm (simplex (arrowAt (𝟙 X)))) = _
      rw [← hf,MotCompact.simplexNamed,Equiv.symm_apply_apply]
    rw [w]
    rw [id] at a
    exact a
  intro X Y f
  let z := (nerve.edgeMk f).edge
  obtain ⟨a,b,c,d⟩ := twistFaces s hs z
  unfold z at a b
  rw [(nerve.edgeMk f).src_eq,id] at a
  rw [(nerve.edgeMk f).tgt_eq,id] at b
  have ss (v : (B k) _⦋3⦌) : (Comparison.src _).app _ (s 1 v) = Spaces.σ 0 pt := by
    rw [Comparison.src,h₀]
    change Spaces.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op pt = _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl
  refine (movePoint (t (𝟙 X)) (t f) (along (reprAt M X) f) _
    (ss ((B k).map keepStart.op z)) ?_ (congrArg simplex b) (congrArg simplex d) (π₀.mk p)).trans
    (movePoint (t (𝟙 Y)) (t f) ((jEdge M f).map (value Y)) _
      (ss ((B k).map keepEnd.op z)) ?_ (congrArg simplex a) (congrArg simplex c) (π₀.mk p)).symm
  · rw [MotMappingCore.Pointwise.Comparison.tgt,h₁,
      keepMap z (leftHalf 1) keepStart (by decide),
      collapseMap z (rightHalf 1) keepStart 0 (by decide)]
    unfold z
    rw [(nerve.edgeMk f).tgt_eq,SSet.σ_naturality_apply]
    rfl
  · rw [MotMappingCore.Pointwise.Comparison.tgt,h₁,
      collapseMap z (leftHalf 1) keepEnd 1 (by decide),
      keepMap z (rightHalf 1) keepEnd (by decide)]
    unfold z
    rw [(nerve.edgeMk f).src_eq]
    rfl

def encode (u : Universal M) (X : Site k) (F : (B k).op ⟶ Spaces.{u}) :
    (mk (reprAt M X) ⟶ mk (Named F)) → sections F X :=
  transportπ (evalName F (node X)) ∘ coordinate X (u.p X)

lemma transportBij {x y : Vertex Spaces.{u}} (e : x = y) : Function.Bijective (transportπ e) := by
  subst y
  exact Function.bijective_id

lemma encodeBij (u : Universal M) (X : Site k) (F : (B k).op ⟶ Spaces.{u}) :
    Function.Bijective (encode u X F) :=
  (transportBij _).comp (u.bij X _)

lemma encodeRes (u : Universal M) (f : Y ⟶ X) (F : (B k).op ⟶ Spaces.{u})
    (a : mk (reprAt M X) ⟶ mk (Named F)) :
    encode u Y F (homMk (jEdge M f) ≫ a) = res F f (encode u X F a) := by
  unfold encode Function.comp
  rw [← u.natural]
  exact pushEq _ _ (alongName F f) (evalName F (node X)) _ _

lemma encodeImage (u : Universal M) (E : TestArrow M D)
    (a : mk (reprAt M X) ⟶ mk (Named E.source)) :
    encode u X E.target (a ≫ homMk E.edge) = E.image X (encode u X E.source a) := by
  unfold encode Function.comp
  rw [coordinateComp]
  exact pushEq (E.edge.map (value X)) (atStage E.edge (node X)) rfl (evalName _ _) _ _

def Factors {C : SSet.{u+1}} {x y z : Vertex C} (f : mk x ⟶ mk z) (g : Edge y z) :=
  ∃ a : mk x ⟶ mk y, a ≫ homMk g = f

lemma solvedIff (u : Universal M) (E : TestArrow M D) (f : Y ⟶ X)
    (a : mk (reprAt M X) ⟶ mk (Named E.target)) :
    E.solved (encode u X E.target a) f ↔ Factors (homMk (jEdge M f) ≫ a) E.edge := by
  unfold TestArrow.solved
  rw [← encodeRes]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨b,rfl⟩ := (encodeBij u Y E.source).surjective v
    exact ⟨b,(encodeBij u Y E.target).injective ((encodeImage u E b).trans h)⟩
  · rintro ⟨b,h⟩
    exact ⟨_,(encodeImage u E b).symm.trans (congrArg (encode u Y E.target) h)⟩

def Represented (M : Model k) (D : Family k) : Prop :=
  ∀ (E : TestArrow M D) (s : Frame k) (a : mk (reprAt M s.X) ⟶ mk (Named E.target)),
    Factors (homMk (jEdge M s.j) ≫ a) E.edge →
    Factors (homMk (jEdge M s.p) ≫ a) E.edge →
    ∀ d : Diagonal.Data E, ∃ z : mk (reprAt M s.W) ⟶ mk d.d.val.1,
      ∀ (t : Frame k) (r : Refinement s t),
        Factors (homMk (jEdge M r.w) ≫ z) d.map → Factors (homMk (jEdge M r.i) ≫ a) E.edge

lemma transfer {A B : Vertex (P k)} (e : Edge A B) (F : TestArrow M D) (h : F.edge.edge = e.edge)
    (z : mk (reprAt M X) ⟶ mk B) :
    ∃ z' : mk (reprAt M X) ⟶ mk (Named F.target),
      ∀ {Y : Site k} (f : Y ⟶ X), Factors (homMk (jEdge M f) ≫ z') F.edge →
        Factors (homMk (jEdge M f) ≫ z) e := by
  have l := e.src_eq.symm.trans ((congrArg ((P k).δ 1) h.symm).trans F.edge.src_eq)
  have r := e.tgt_eq.symm.trans ((congrArg ((P k).δ 0) h.symm).trans F.edge.tgt_eq)
  subst A B
  rw [show e = F.edge from Edge.ext h.symm]
  exact ⟨z,fun _ p => p⟩

lemma siteOfRepresented (hD : Colimits D) (g : Represented M D) : SiteGluing M D := by
  obtain ⟨u⟩ := coordinatesExist M
  intro E s y l r
  obtain ⟨a,rfl⟩ := (encodeBij u _ _).surjective y
  obtain ⟨d⟩ := Diagonal.existsData E
  obtain ⟨z,hz⟩ := g E s a ((solvedIff u E _ _).mp l) ((solvedIff u E _ _).mp r) d
  obtain ⟨F,hF⟩ := Diagonal.test E hD d
  obtain ⟨w,hw⟩ := transfer d.map F hF z
  refine ⟨F,encode u _ _ w,fun t i h => (solvedIff u E _ _).mpr ?_⟩
  exact hz t i (hw i.w ((solvedIff u F _ _).mp h))

namespace Coherence
open Mot.MappingUniversal
open MotMappingCore.Pointwise.Comparison
open MotMappingPointwise (pt edgeOf ident readIdent)
variable {A C J : SSet.{u+1}} {f g : A ⟶ C}

def ray (a : Vertex (paths f g)) : Edge (f.app _ a.val.1) (g.app _ a.val.1) :=
  edgeOf (SSet.const (bar a))
    ((barEnds a pt).1.trans (SSet.const_comp _ _))
    ((barEnds a pt).2.trans (SSet.const_comp _ _))

lemma natural [A.Quasicategory] {a b : Vertex (paths f g)} (e : mk a ⟶ mk b)
    [ (paths f g).Quasicategory ] :
    homMk (ray a) ≫ mapHo g (mapHo (base f g) e) =
      mapHo f (mapHo (base f g) e) ≫ homMk (ray b) := by
  obtain ⟨r,hr⟩ := representative e
  change Edge a b at r
  rw [← hr]
  let w := Slice.nameEdge r ≫ act (leg f g)
  apply Slice.commute (ray a) ((r.map (base f g)).map g) ((r.map (base f g)).map f) (ray b) w
  · unfold w
    rw [src,ev,← show src _ = evalAt (paths f g) 1 0 from rfl,(Slice.nameEnds r).1,SSet.const_comp]
    rfl
  · unfold w
    rw [(arrSides _).2,readAct,readAct,Slice.readName]
    rfl
  · unfold w
    rw [(arrSides _).1,readAct,readAct,Slice.readName]
    rfl
  · unfold w
    rw [tgt,ev,← show tgt _ = evalAt (paths f g) 1 1 from rfl,(Slice.nameEnds r).2,SSet.const_comp]
    rfl

lemma fixedHo [A.Quasicategory] (y : Vertex C) {x z : Vertex A} (e : mk x ⟶ mk z) :
    ∀ (i : (SSet.const (X := A) y).app _ x = y)
      (j : (SSet.const (X := A) y).app _ z = y),
    mapHo (SSet.const y) e ≫ eqToHom (congrArg mk j) = eqToHom (congrArg mk i) := by
  obtain ⟨r,hr⟩ := representative e
  change Edge x z at r
  rw [← hr]
  intro i j
  have h : (r.map (SSet.const y)).edge = (Edge.id y).edge := by
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    rfl
  suffices ∀ {u v : Vertex C} (d : Edge u v), d.edge = (Edge.id y).edge →
      ∀ (i : u = y) (j : v = y), homMk d ≫ eqToHom (congrArg mk j) = eqToHom (congrArg mk i) from
    this _ h i j
  rintro _ _ d hd rfl rfl
  rw [show d = Edge.id _ from Edge.ext hd,homMk_id]
  simp

variable {y : Vertex C}
abbrev H (y : Vertex C) := Slice.OverTarget y
abbrev pr (y : Vertex C) := Slice.forget y

def arrow (a : Vertex (H y)) : Edge a.val.1 y :=
  edgeOf (SSet.const (bar a)) (by rw [(barEnds a pt).1,Category.comp_id])
    (by rw [(barEnds a pt).2,SSet.comp_const])

lemma triangleH [C.Quasicategory] {a b : Vertex (H y)} (e : mk a ⟶ mk b) :
    mapHo (pr y) e ≫ homMk (arrow b) = homMk (arrow a) := by
  have : (H y).Quasicategory := pathsQuasi _ _
  obtain ⟨r,hr⟩ := representative e
  change Edge a b at r
  rw [← hr]
  let w := Slice.nameEdge r ≫ act (Slice.line y)
  have s : readSimplex (w ≫ src _) = (arrow a).edge := by
    unfold w
    rw [src,ev,← show src _ = evalAt (H y) 1 0 from rfl,(Slice.nameEnds r).1,SSet.const_comp]
    rfl
  have t : readSimplex (w ≫ tgt _) = (arrow b).edge := by
    unfold w
    rw [tgt,ev,← show tgt _ = evalAt (H y) 1 1 from rfl,(Slice.nameEnds r).2,SSet.const_comp]
    rfl
  have u := Slice.commute (arrow a) (.id y) (r.map (pr y)) (arrow b) w s (by
    unfold w Slice.line
    rw [(arrSides _).2,readAct]
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl)
    (by unfold w Slice.line; rw [(arrSides _).1,readAct,readAct,Slice.readName]; rfl) t
  rw [homMk_id,Category.comp_id] at u
  exact u.symm

lemma liftH [C.Quasicategory] {a b : Vertex (H y)}
    (r : Edge a.val.1 b.val.1) (h : homMk r ≫ homMk (arrow b) = homMk (arrow a)) :
    ∃ q : Edge a b, (q.map (pr y)).edge = r.edge := by
  obtain ⟨t⟩ := triangle r (arrow b) (arrow a) h
  obtain ⟨m,hm⟩ := MotCompact.readSurjective (C := C) (n := 2) t.simplex
  let l : pt ⟶ Arr C := SSet.const (bar a)
  let d := Slice.nameEdge r
  have m₁ : m ≫ edgeRestriction C 1 = l := by
    apply MotCompact.readInjective
    rw [← readFace,hm]; exact t.d₁
  obtain ⟨z,p,q⟩ := Square.glue (deg 1 l) m ((degId 1 l 1 (.inl rfl)).trans m₁.symm)
  have s : z ≫ act (src C) = d ≫ act (𝟙 C) := by
    rw [← Square.left,q,act,CategoryTheory.Functor.map_id,Category.comp_id]
    apply MotCompact.readInjective
    rw [← readFace,hm,Slice.readName]; exact t.d₂
  have v : z ≫ act (tgt C) = d ≫ act (SSet.const y) := by
    rw [← Square.right,p]
    exact degConst 1 l d y 0 (by unfold l; rw [atI,← show tgt C = evalAt C 1 1 from rfl,
      (barEnds a pt).2,SSet.comp_const]) (.inr ⟨rfl,rfl⟩)
  obtain ⟨e,he,hz⟩ := bundle d z s v
  have u : e ≫ src _ = SSet.const a := by
    apply over_ext
    · exact (ev e (pr y) 0).symm.trans (by rw [he,SSet.const_comp]; exact (Slice.nameEnds r).1)
    · exact (ev e (Slice.line y) 0).symm.trans (by
        rw [hz,SSet.const_comp,← show src _ = evalAt (Arr C) 1 0 from rfl,← Square.bottom,p,degId 1 l 2 (.inr rfl)]; rfl)
  have w : e ≫ tgt _ = SSet.const b := by
    apply over_ext
    · exact (ev e (pr y) 1).symm.trans (by rw [he,SSet.const_comp]; exact (Slice.nameEnds r).2)
    · exact (ev e (Slice.line y) 1).symm.trans (by
        rw [hz,SSet.const_comp,← show tgt _ = evalAt (Arr C) 1 1 from rfl,← Square.top,q]
        apply MotCompact.readInjective
        rw [← readFace,hm]; exact t.d₀)
  refine ⟨edgeOf e u w,?_⟩
  change (pr y).app _ (readSimplex e) = r.edge
  rw [← readAct,he]
  exact Slice.readName r

abbrev diag (J : SSet.{u+1}) (x : Vertex C) := (diagonal J C).app _ x

lemma flipConst (a : Vertex (Arr C)) (J : SSet.{u+1}) :
    Pointwise.flip J C 1 ((diagonal J C).app _ (simplex a)) = SSet.const a := by
  rw [Pointwise.flip_def,← SSet.yonedaEquiv_symm_comp, MotCompact.simplex,
    Equiv.symm_apply_apply,diagonal,uncurry_natural_left,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry]
  have w := uncurry_natural_left (toUnit J) (SSet.const (X := pt) a)
  rw [SSet.comp_const] at w
  exact w.symm

lemma flipLegs (d : J ⟶ C) (c : Vertex (cocones d)) :
    Pointwise.flip J C 1 (simplex c.val.2) = legs d c := by
  rw [Pointwise.flip_def,MotCompact.simplex,Equiv.symm_apply_apply]; rfl

def edgeFrom (a : Vertex (Arr C)) {x y : Vertex C}
    (s : (src C).app _ a = x) (t : (tgt C).app _ a = y) : Edge x y :=
  ⟨simplex a,(simplexEnd _ 1).trans s,(simplexEnd _ 0).trans t⟩

def down (x : Vertex (H y)) : Edge x.val.1 y := arrow x

def coconeEdge (d : J ⟶ C) (c : Vertex (cocones d)) :
    Edge (Named d) (diag J (apex d c)) :=
  edgeOf (SSet.const (bar c))
    ((barEnds c pt).1.trans ((congrArg (SSet.const (X := pt) (apex d c) ≫ ·) (show fixedDiagram d = SSet.const (Named d) from (constName _ _).symm)).trans (SSet.comp_const _ _)))
    (by rw [(barEnds c pt).2,SSet.const_comp]; rfl)

lemma flipSquare {x₀ x₁ x₂ x₃ : Vertex (Mapping J C)}
    (a : Edge x₀ x₁) (b : Edge x₁ x₃)
    (c : Edge x₀ x₂) (d : Edge x₂ x₃) (z : J ⟶ Arr (Arr C))
    (ha : Pointwise.flip J C 1 a.edge = z ≫ src _)
    (hb : Pointwise.flip J C 1 b.edge = z ≫ act (tgt _))
    (hc : Pointwise.flip J C 1 c.edge = z ≫ act (src _))
    (hd : Pointwise.flip J C 1 d.edge = z ≫ tgt _) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let V := Mapping J C
  let v := (Pointwise.flip J C 2).symm (Square.tri z 0)
  have l : V.δ 2 v = a.edge := by
    unfold V v
    rw [face_flip,Square.bottom,← ha,Equiv.symm_apply_apply]
  have r : V.δ 0 v = b.edge := by
    unfold V v
    rw [face_flip,Square.right,← hb,Equiv.symm_apply_apply]
  let w : Edge x₀ x₃ := ⟨V.δ 1 v,by
    erw [← δ_comp_δ_apply (i := 1) (j := 1) (by decide) v,l,a.src_eq],by
    erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide) v,r,b.tgt_eq]⟩
  have f : a.CompStruct b w := ⟨v,l,r,rfl⟩
  have g : c.CompStruct d w := by
    refine Edge.CompStruct.mk ((Pointwise.flip J C 2).symm (Square.tri z 1)) ?_ ?_ ?_
    · rw [face_flip,Square.left,← hc,Equiv.symm_apply_apply]
    · rw [face_flip,Square.top,← hd,Equiv.symm_apply_apply]
    · change _ = (Mapping J C).δ 1 ((Pointwise.flip J C 2).symm (Square.tri z 0))
      rw [face_flip,face_flip,Square.seam]
  exact (homMk_comp_homMk f).trans (homMk_comp_homMk g).symm

def Excision (d : J ⟶ C) (c : Vertex (cocones d)) (z : Vertex C) : Prop :=
  Function.Bijective (fun a : mk (apex d c) ⟶ mk z =>
    homMk (coconeEdge d c) ≫ mapHo (diagonal J C) a)

lemma universalCocone [C.Quasicategory] (d : J ⟶ C) (c : Vertex (cocones d)) (z : Vertex C)
    (h : Mot.IsColimit d c) : Excision d c z := by
  have := MotMappingCore.exponentials.2 J C
  obtain ⟨e,H,he,h₂,h₀,h₁⟩ := (universalMaps d z).1 c h
  apply homBijection e he
  intro a
  change homMk (coconeEdge d c) ≫ homMk ((edge a).map (diagonal J C)) = _
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (readSimplex (SSet.const a ≫ H)) ?_ ?_ ?_
  · rw [readFace,Category.assoc,h₂,SSet.comp_const]; rfl
  · rw [readFace,Category.assoc,h₀,← Category.assoc]; exact readAct _ _
  · rw [readFace,Category.assoc,h₁,← Category.assoc,SSet.const_comp]; rfl

lemma coconeComm (d : J ⟶ C) {a b : Vertex (cocones d)} (e : Edge a b) :
    homMk (coconeEdge d a) ≫ mapHo (diagonal J C) (homMk (e.map (first _ _))) =
      homMk (coconeEdge d b) := by
  let w := Slice.nameEdge e ≫ act (leg (fixedDiagram d) (diagonal J C))
  have h := Slice.commute (coconeEdge d a) ((e.map (first _ _)).map (diagonal J C))
    (.id (Named d)) (coconeEdge d b) w (by
      unfold w
      rw [src,ev,← show src _ = evalAt (cocones d) 1 0 from rfl,(Slice.nameEnds e).1,SSet.const_comp]
      rfl) (by unfold w; rw [(arrSides _).2,readAct,readAct,Slice.readName]; rfl)
    (by
      unfold w
      rw [(arrSides _).1,readAct]
      have t : fixedDiagram d = SSet.const (Named d) := (constName _ _).symm
      generalize readSimplex _ = z
      rw [t]
      change (Mapping J C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (Named d) = _
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl)
    (by unfold w; rw [tgt,ev,← show tgt _ = evalAt (cocones d) 1 1 from rfl,
      (Slice.nameEnds e).2,SSet.const_comp]; rfl)
  rw [homMk_id,Category.id_comp] at h
  exact h

lemma localPre [C.Quasicategory] {x w z : Vertex C} (e : Edge x w)
    (h : Relations.Orthogonal e.edge z) :
    Function.Bijective (fun f : mk w ⟶ mk z => homMk e ≫ f) := by
  have p := (MotLocal.orthoPoint e.edge z).mpr h
  rw [show (src C).app _ (MotLocal.point e.edge) = x from
    (MotLocal.pointEnd e.edge 1).trans e.src_eq,
    show (tgt C).app _ (MotLocal.point e.edge) = w from
    (MotLocal.pointEnd e.edge 0).trans e.tgt_eq] at p
  exact MotCompact.precomposeBijective e (MotLocal.point e.edge)
    ((MotCompact.simplexNamed _).trans (Equiv.apply_symm_apply _ _)).symm p

lemma squareExcision (M : Model k) {d : Span ⟶ B k} (c : Vertex (cocones d)) (h : Square c)
    {z : Vertex (P k)} (hz : ConeTest.IsLocal M z) :
    Excision (d ≫ M.j) ((MotMappingPointwise.mapCocone d M.j).app _ c) z := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  let m := M.squares d c h
  have eq : (MotMappingPointwise.mapCocone d M.j).app _ c = m.target :=
    (Subtype.ext (Prod.ext m.image.1 m.image.2)).symm
  rw [eq]
  have hp := localPre (m.factor.map (first _ _))
    ((MotLocal.descent m z).mpr (((M.descent z).mp hz).2 d c h))
  have w := (universalCocone (d ≫ M.j) m.source z m.colimit).comp hp
  unfold Excision at *
  convert w using 1
  funext a
  change _ = homMk (coconeEdge _ m.source) ≫ mapHo _ (_ ≫ a)
  rw [← coconeComm _ m.factor,Category.assoc]
  unfold mapHo
  rw [CategoryTheory.Functor.map_comp]

lemma endNamed (e : J ⟶ Arr C) (i : Fin 2) {F : J ⟶ C}
    (h : e ≫ evalAt C 1 i.rev = F) :
    (Mapping J C).δ i ((Pointwise.flip J C 1).symm e) = Named F := by
  apply (Pointwise.flip J C 0).injective
  rw [flip_ends,← Category.assoc,h,Pointwise.flip_def,yonedaEquiv_symm_zero,constName,
    name,uncurry_natural_left,uncurry_curry,diagonal,← curry_natural_left]
  rfl

lemma diagNamed (x : Vertex C) : diag J x = Named (SSet.const x) := by
  have w : SSet.const (X := pt) x ≫ diagonal J C = name (SSet.const x) := by
    apply uncurry_injective
    rw [diagonal,uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    rfl
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit
  simpa [diag,Named] using h

def assemble {F : J ⟶ C} {x : Vertex C} (e : J ⟶ Arr C)
    (l : e ≫ src _ = F) (r : e ≫ tgt _ = SSet.const x) :
    Edge (Named F) (diag J x) :=
  Edge.mk ((Pointwise.flip J C 1).symm e) (endNamed e 1 l)
    ((endNamed e 0 r).trans (diagNamed x).symm)

def targetEdge {F : J ⟶ H y} {d : J ⟶ C} (h : F ≫ pr y = d) :
    Edge (Named d) (diag J y) :=
  assemble (F ≫ Slice.line y) (by rw [(endsOf F).1,Category.comp_id]; exact h)
    (by rw [(endsOf F).2,SSet.comp_const])

lemma projected {F : J ⟶ H y} {d : J ⟶ C} (h : F ≫ pr y = d)
    (a : Vertex (H y)) (T : J ⟶ Arr (H y))
    (l : T ≫ src _ = F) (r : T ≫ tgt _ = SSet.const a) :
    ∃ e : Edge (Named d) (diag J a.val.1),
      Pointwise.flip J C 1 e.edge = T ≫ act (pr y) ∧
      homMk e ≫ mapHo (diagonal J C) (homMk (arrow a)) =
        homMk (targetEdge h) := by
  have l' : (T ≫ act (pr y)) ≫ src _ = d := by
    rw [src,ev,← show src _ = evalAt (H y) 1 0 from rfl,l,h]
  have r' : (T ≫ act (pr y)) ≫ tgt _ = SSet.const a.val.1 := by
    rw [tgt,ev,← show tgt _ = evalAt (H y) 1 1 from rfl,r,SSet.const_comp]; rfl
  let e := assemble _ l' r'
  let z := T ≫ act (Slice.line y)
  have w : Pointwise.flip J C 1 e.edge = T ≫ act (pr y) := Equiv.apply_symm_apply _ _
  refine ⟨e,w,?_⟩
  have m := flipSquare (targetEdge h) (Edge.id _) e ((arrow a).map (diagonal J C)) z
    (by unfold z; rw [src,ev,← show src _ = evalAt (H y) 1 0 from rfl,l]
        exact Equiv.apply_symm_apply _ _)
    (by
      unfold z Slice.line
      rw [(arrSides _).2]
      have q : (T ≫ act (base (𝟙 C) (SSet.const y))) ≫ act (SSet.const y) =
          SSet.const (Named (SSet.const (X := Δ[1]) y)) := by
        apply uncurry_injective
        rw [act,uncurry_natural_right,SSet.comp_const,constName,name,uncurry_natural_left,
          uncurry_curry,SSet.comp_const,SSet.comp_const]
      rw [q,← flipConst,MotCompact.simplexNamed]
      rw [show SSet.yonedaEquiv (SSet.const (X := Δ[1]) y) = C.σ 0 y from by
        change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = _
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl,
        SSet.σ_naturality_apply]
      rfl)
    (by unfold z Slice.line; rw [(arrSides _).1,act,act,CategoryTheory.Functor.map_id,Category.comp_id]; exact w)
    (by unfold z; rw [tgt,ev,← show tgt _ = evalAt (H y) 1 1 from rfl,r,SSet.const_comp]
        exact flipConst (bar a) J)
  rw [homMk_id,Category.comp_id] at m
  exact m.symm

lemma descend [C.Quasicategory] {F : J ⟶ H y} {d : J ⟶ C} (h : F ≫ pr y = d)
    {a b : Vertex (H y)} (c : Vertex (cocones d)) (ha : apex d c = a.val.1)
    (T : J ⟶ Arr (H y)) (l : T ≫ src _ = F) (r : T ≫ tgt _ = SSet.const a)
    (w : T ≫ act (pr y) = legs d c)
    (U : J ⟶ Arr (H y)) (s : U ≫ src _ = F) (t : U ≫ tgt _ = SSet.const b)
    (hy : Excision d c y) (hb : Excision d c b.val.1) :
    Factors (homMk (arrow a)) (arrow b) := by
  obtain ⟨e,he,ea⟩ := projected h a T l r
  obtain ⟨q,_,eq⟩ := projected h b U s t
  have z : e.edge = (coconeEdge d c).edge :=
    (Pointwise.flip J C 1).injective (he.trans (w.trans (flipLegs d c).symm))
  obtain ⟨m,hm⟩ := hb.surjective (homMk q)
  suffices ∀ (x : Vertex C) (v : Edge x y) (p : Edge (Named d) (diag J x)),
      x = apex d c → p.edge = (coconeEdge d c).edge →
      homMk p ≫ mapHo (diagonal J C) (homMk v) = homMk (targetEdge h) →
      Factors (homMk v) (arrow b) from this _ _ _ ha.symm z ea
  rintro x v p rfl ep hp
  rw [show p = coconeEdge d c from Edge.ext ep] at hp
  refine ⟨m,hy.injective ?_⟩
  have comp : mapHo (diagonal J C) (m ≫ homMk (arrow b)) =
      mapHo (diagonal J C) m ≫ mapHo (diagonal J C) (homMk (arrow b)) :=
    CategoryTheory.Functor.map_comp _ _ _
  change homMk (coconeEdge d c) ≫ mapHo _ m = homMk q at hm
  rw [comp,← Category.assoc,hm,eq]
  exact hp.symm

def pin {x : Vertex C} (e : Edge x y) : Vertex (H y) :=
  (pack (f := 𝟙 C) (g := SSet.const y) (SSet.const x) (Slice.nameEdge e)
    (by rw [Category.comp_id]; exact (Slice.nameEnds e).1)
    (by rw [SSet.comp_const]; exact (Slice.nameEnds e).2)).app _ PUnit.unit

lemma pinEq {x : Vertex C} (e : Edge x y) :
    (pin e).val.1 = x ∧ (arrow (pin e)).edge = e.edge := by
  constructor
  · exact MotCompact.constZero (T := pt) PUnit.unit x
  · change simplex ((Slice.nameEdge e).app _ PUnit.unit) = _
    unfold Slice.nameEdge
    rw [MotCompact.constZero]
    exact Slice.readName e

lemma object [C.Quasicategory] {x : Vertex C} (e : mk x ⟶ mk y) :
    ∃ a : Vertex (H y), ∃ h : a.val.1 = x, eqToHom (congrArg mk h) ≫ e = homMk (arrow a) := by
  obtain ⟨r,hr⟩ := representative e
  change Edge x y at r
  refine ⟨pin r,(pinEq r).1,?_⟩
  rw [← hr]
  suffices ∀ {z : Vertex C} (l : Edge z y) (i : z = x), l.edge = r.edge →
      eqToHom (congrArg mk i) ≫ homMk r = homMk l from this _ (pinEq r).1 (pinEq r).2
  rintro _ l rfl hl
  rw [show l = r from Edge.ext hl]; simp

lemma arrowLift [C.Quasicategory] (a b : Vertex (H y)) {x z : Vertex C}
    (ha : a.val.1 = x) (hb : b.val.1 = z)
    (e : Edge x z)
    (h : homMk e ≫ eqToHom (congrArg mk hb.symm) ≫ homMk (arrow b) =
      eqToHom (congrArg mk ha.symm) ≫ homMk (arrow a)) :
    ∃ v : Edge a b, (v.map (pr y)).edge = e.edge := by
  subst x z
  simp only [eqToHom_refl,Category.id_comp] at h
  exact liftH e h

lemma spanLegs [C.Quasicategory] (F : Span ⟶ C) {x u v z : Vertex C}
    (a : Edge x u) (b : Edge x v)
    (l : SSet.yonedaEquiv (branch 2 (by decide) ≫ F) = a.edge)
    (r : SSet.yonedaEquiv (branch 1 (by decide) ≫ F) = b.edge)
    (p : mk u ⟶ mk z) (q : mk v ⟶ mk z) (h : homMk a ≫ p = homMk b ≫ q) :
    ∃ t : Span ⟶ Arr C, t ≫ src C = F ∧ t ≫ tgt C = SSet.const z := by
  obtain ⟨W,i,hi⟩ := object (homMk a ≫ p)
  obtain ⟨U,j,hj⟩ := object p
  obtain ⟨V,k,hk⟩ := object q
  obtain ⟨e,he⟩ := arrowLift W U i j a (by rw [← hj,← hi]; simp)
  obtain ⟨g,hg⟩ := arrowLift W V i k b (by rw [← hk,← hi,h]; simp)
  have s : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm g.edge := by
    rw [Edge.δ_one_yonedaEquiv_symm,Edge.δ_one_yonedaEquiv_symm]
  let d := horn₂₀.isPushout.desc _ _ s
  refine ⟨d ≫ Slice.line z,?_,by rw [(endsOf d).2,SSet.comp_const]⟩
  rw [(endsOf d).1,Category.comp_id]
  apply horn₂₀.isPushout.hom_ext
  · apply SSet.yonedaEquiv.injective
    unfold d
    rw [← Category.assoc,horn₂₀.isPushout.inl_desc,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact he.trans l.symm
  · apply SSet.yonedaEquiv.injective
    unfold d
    rw [← Category.assoc,horn₂₀.isPushout.inr_desc,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact hg.trans r.symm

variable {X Y : Site k} {Z : Vertex (P k)}

abbrev restrictionBase (M : Model k) (X : Site k) :=
  nerveMap (Over.forget X) ≫ M.j

structure Chart (M : Model k) (X : Site k) (Z : Vertex (P k)) where
  line : nerve (Over X) ⟶ Arr (P k)
  l : line ≫ src _ = restrictionBase M X
  r : line ≫ tgt _ = SSet.const Z

def Chart.Q (q : Chart M X Z) : nerve (Over X) ⟶ H Z :=
  pack (restrictionBase M X) q.line (by rw [Category.comp_id,q.l]) (by rw [SSet.comp_const,q.r])

abbrev Chart.atObj (q : Chart M X Z) (a : Over X) := q.Q.app (op ⦋0⦌) (nerveEquiv.symm a)
abbrev Chart.atMap (q : Chart M X Z) {a b : Over X} (f : a ⟶ b) :=
  (nerve.edgeMk f).map q.Q

lemma chartExists (M : Model k) (a : mk (reprAt M X) ⟶ mk Z) :
    ∃ q : Chart M X Z, ∀ b : Over X,
      homMk (arrow (q.atObj b)) = homMk (jEdge M b.hom) ≫ a := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  obtain ⟨e,he⟩ := representative a
  change Edge (reprAt M X) Z at e
  let u := curry (prism X ≫ M.j)
  have l : u ≫ src _ = restrictionBase M X := by
    unfold u
    rw [src,← end_uncurry,uncurry_curry,← Category.assoc,prismStart]
  have r : u ≫ tgt _ = SSet.const (reprAt M X) := by
    unfold u
    rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc,prismEnd,SSet.const_comp]
  let v := toUnit (nerve (Over X)) ≫ Slice.nameEdge e
  have s : v ≫ src _ = SSet.const (reprAt M X) := by
    unfold v; rw [Category.assoc,(Slice.nameEnds e).1,SSet.comp_const]
  obtain ⟨t,t₂,t₀⟩ := Comparison.compose u v (r.trans s.symm)
  let q : Chart M X Z := ⟨t ≫ edgeRestriction _ 1,by rw [(faceEnds t).1,t₂,l],
    by rw [(faceEnds t).2.1,t₀]; unfold v; rw [Category.assoc,(Slice.nameEnds e).2,SSet.comp_const]⟩
  refine ⟨q,fun b => ?_⟩
  rw [← he]
  symm
  apply homMk_comp_homMk
  let j : Vertex (nerve (Over X)) := nerveEquiv.symm b
  refine Edge.CompStruct.mk (readSimplex (SSet.const j ≫ t)) ?_ ?_ ?_
  · rw [readFace,Category.assoc,t₂,readSimplex,uncurry_natural_left]
    unfold u
    rw [uncurry_curry]
    change M.j.app _ ((prism X).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      (nerve (Over X)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j)) = _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    exact congrArg (M.j.app _) (prismEdge X b)
  · rw [readFace,Category.assoc,t₀]
    unfold v
    rw [← Category.assoc,show SSet.const (X := pt) j ≫ toUnit _ = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    exact Slice.readName e
  · rw [readFace,Category.assoc,SSet.const_comp]
    rfl

lemma nerveEdge {I K : Type (u+1)} [Category.{u} I] [Category.{u} K]
    {a b : I} (f : a ⟶ b) (F : I ⥤ K) :
    (nerveMap F).app _ (nerve.edgeMk f).edge = (nerve.edgeMk (F.map f)).edge := by
  apply Functor.hext
  · intro i; fin_cases i <;> rfl
  · intro i j a; fin_cases i <;> fin_cases j
    all_goals first | rfl | exact heq_of_eq (F.map_id _) | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom a))

lemma Chart.over (q : Chart M X Z) {a b : Over X} (f : a ⟶ b) :
    (q.atMap f).map (pr Z) = jEdge M f.left := by
  apply Edge.ext
  exact congrArg (M.j.app _) (nerveEdge f (Over.forget X))

lemma Chart.comp (q : Chart M X Z) {a b c : Over X} (f : a ⟶ b) (g : b ⟶ c) :
    homMk (q.atMap f) ≫ homMk (q.atMap g) = homMk (q.atMap (f ≫ g)) :=
  homMk_comp_homMk (((nerve.nonempty_compStruct_iff f g (f ≫ g)).mpr rfl).some.map q.Q)

def restrictOver (i : Y ⟶ X) : Over Y ⥤ Over (Over.mk i) where
  obj a := Over.mk (Over.homMk a.hom rfl : (Over.map i).obj a ⟶ Over.mk i)
  map f := Over.homMk ((Over.map i).map f) (by apply Over.OverMorphism.ext; exact Over.w f)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def overPrism (i : Y ⟶ X) : Δ[1] ⊗ nerve (Over Y) ⟶ nerve (Over X) :=
  (Δ[1] ◁ nerveMap (restrictOver i)) ≫ prism (Over.mk i)

lemma overStart (i : Y ⟶ X) :
    atEnd 0 _ ≫ overPrism i = nerveMap (Over.map i) := by
  change nerveMap (restrictOver i) ≫ atEnd 0 _ ≫ prism _ = _
  rw [prismStart]
  rfl

lemma overEnd (i : Y ⟶ X) :
    atEnd 1 _ ≫ overPrism i = SSet.const (nerveEquiv.symm (Over.mk i)) := by
  change nerveMap (restrictOver i) ≫ atEnd 1 _ ≫ prism _ = _
  rw [prismEnd,SSet.comp_const]

lemma overForget (i : Y ⟶ X) :
    overPrism i ≫ nerveMap (Over.forget X) = prism Y := by
  let G := (𝟭 (Fin 2)).prod (restrictOver i)
  have w : G ⋙ collapse (Over.mk i) ⋙ Over.forget X = collapse Y := by
    apply Functor.hext
    · rintro ⟨n,a⟩; fin_cases n <;> rfl
    · rintro ⟨n,a⟩ ⟨m,b⟩ f
      fin_cases n <;> fin_cases m <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f.1))
  ext m z
  exact congrArg (((stdSimplex.objEquiv z.1).toOrderHom.monotone.functor.prod' z.2) ⋙ ·) w

lemma glueChart (s : Frame k) (i : s.X ⟶ X) (q : Chart M X Z)
    (b : Vertex (H Z)) (hz : ConeTest.IsLocal M Z) (hb : ConeTest.IsLocal M b.val.1)
    (p : mk (q.atObj ((Over.map i).obj (Over.mk s.j))) ⟶ mk b)
    (r : mk (q.atObj ((Over.map i).obj (Over.mk s.p))) ⟶ mk b)
    (w : homMk (q.atMap ((Over.map i).map s.leftMap)) ≫ p =
         homMk (q.atMap ((Over.map i).map s.rightMap)) ≫ r) :
    Factors (homMk (arrow (q.atObj (Over.mk i)))) (arrow b) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have : (H Z).Quasicategory := pathsQuasi _ _
  obtain ⟨d,l,t⟩ := spanOver s
  obtain ⟨c,hc,hx,hh⟩ := squareTest s d l t
  let f := d ≫ nerveMap (Over.forget s.X)
  let F := d ≫ nerveMap (Over.map i) ≫ q.Q
  have e {A B : Over s.X} (g : A ⟶ B) (a : Δ[1] ⟶ Span)
      (h : a ≫ d = SSet.yonedaEquiv.symm (nerve.edgeMk g).edge) :
      SSet.yonedaEquiv (a ≫ F) = (q.atMap ((Over.map i).map g)).edge := by
    unfold F
    rw [← Category.assoc,h,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact congrArg (q.Q.app _) (nerveEdge g (Over.map i))
  obtain ⟨U,u,v⟩ := spanLegs F _ _ (e s.leftMap _ l) (e s.rightMap _ t) p r w
  let T := curry ((Δ[1] ◁ d) ≫ overPrism i ≫ q.Q)
  have h : F ≫ pr Z = f ≫ M.j := rfl
  refine descend h ((MotMappingPointwise.mapCocone f M.j).app _ c) ?_ T ?_ ?_ ?_ U u v
    (squareExcision M c hc hz) (squareExcision M c hc hb)
  · exact congrArg (M.j.app _) hx
  · rw [src,← end_uncurry]
    unfold T
    rw [uncurry_curry]
    change d ≫ (atEnd 0 _ ≫ overPrism i) ≫ q.Q = _
    rw [overStart]
  · rw [tgt,← end_uncurry]
    unfold T
    rw [uncurry_curry]
    change d ≫ (atEnd 1 _ ≫ overPrism i) ≫ q.Q = _
    rw [overEnd,SSet.const_comp,SSet.comp_const]
  · rw [MotCompactTransport.legImage]
    apply uncurry_injective
    unfold T act
    rw [uncurry_natural_right,uncurry_natural_right,uncurry_curry,hh]
    change ((Δ[1] ◁ d) ≫ overPrism i ≫ nerveMap (Over.forget X) ≫ M.j) = _
    rw [← Category.assoc (overPrism i),overForget,Category.assoc]

def basePoint {x : Vertex C} (e : Edge x y) : Vertex (H y) :=
  ⟨(x,Named (SSet.yonedaEquiv.symm e.edge)),by
    have w : simplex (Named (SSet.yonedaEquiv.symm e.edge)) = e.edge := Slice.readName e
    apply Prod.ext
    · change x = (evalAt C 1 0).app _ _
      exact (e.src_eq.symm.trans (congrArg (C.δ 1) w.symm)).trans (simplexEnd _ 1)
    · change (SSet.const y).app _ x = (evalAt C 1 1).app _ _
      rw [MotCompact.constZero]
      exact (e.tgt_eq.symm.trans (congrArg (C.δ 0) w.symm)).trans (simplexEnd _ 0)⟩

lemma arrowBase {x : Vertex C} (e : Edge x y) : arrow (basePoint e) = e :=
  Edge.ext (Slice.readName e)

lemma localLift [C.Quasicategory] {x : Vertex C} (e : Edge x y) (a : Vertex (H y))
    (h : Factors (homMk (arrow a)) e) : Nonempty (mk a ⟶ mk (basePoint e)) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨r,hr⟩ := representative f
  change Edge a.val.1 x at r
  obtain ⟨v,_⟩ := liftH (a := a) (b := basePoint e) r (by rw [arrowBase,hr,hf])
  exact ⟨homMk v⟩

def Pairs (E : TestArrow M D) (d : Diagonal.Data E) : Prop :=
  ∀ (a : Vertex (H (Named E.target))) (p q : mk a ⟶ mk (basePoint E.edge)),
    ∃ z : mk a.val.1 ⟶ mk d.d.val.1,
      ∀ (b : Vertex (H (Named E.target))) (r : mk b ⟶ mk a),
        Factors (mapHo (pr (Named E.target)) r ≫ z) d.map → r ≫ p = r ≫ q


def cutLeft {s t : Frame k} (r : Refinement s t) :
    (Over.map r.i).obj (Over.mk t.j) ⟶ Over.mk s.j :=
  Over.homMk r.l r.left

def cutRight {s t : Frame k} (r : Refinement s t) :
    (Over.map r.i).obj (Over.mk t.p) ⟶ Over.mk s.p :=
  Over.homMk r.r r.right

def cutOverlap {s t : Frame k} (r : Refinement s t) :
    (Over.map r.i).obj (Over.mk (t.a ≫ t.j)) ⟶ Over.mk (s.a ≫ s.j) :=
  Over.homMk r.w (by
    change r.w ≫ s.a ≫ s.j = (t.a ≫ t.j) ≫ r.i
    rw [← Category.assoc,r.fst,Category.assoc,r.left,Category.assoc])

theorem representedOfPairs
    (h : ∀ (E : TestArrow M D) (d : Diagonal.Data E), Pairs E d) :
    Represented M D := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  intro E s a l r d
  obtain ⟨q,hq⟩ := chartExists M a
  obtain ⟨p⟩ := localLift E.edge (q.atObj (Over.mk s.j)) (by rw [hq]; exact l)
  obtain ⟨v⟩ := localLift E.edge (q.atObj (Over.mk s.p)) (by rw [hq]; exact r)
  obtain ⟨z,hz⟩ := h E d (q.atObj (Over.mk (s.a ≫ s.j)))
    (homMk (q.atMap s.leftMap) ≫ p) (homMk (q.atMap s.rightMap) ≫ v)
  refine ⟨z,fun t i w => ?_⟩
  have o := hz _ (homMk (q.atMap (cutOverlap i))) (by
    change Factors (homMk ((q.atMap (cutOverlap i)).map (pr _)) ≫ _) _
    rw [q.over]
    exact w)
  have g := glueChart t i.i q (basePoint E.edge) E.right E.left
    (homMk (q.atMap (cutLeft i)) ≫ p) (homMk (q.atMap (cutRight i)) ≫ v) (by
      have a₁ : cutOverlap i ≫ s.leftMap = (Over.map i.i).map t.leftMap ≫ cutLeft i :=
        Over.OverMorphism.ext i.fst
      have a₂ : cutOverlap i ≫ s.rightMap = (Over.map i.i).map t.rightMap ≫ cutRight i :=
        Over.OverMorphism.ext i.snd
      rw [← Category.assoc,← Category.assoc _ _ v,q.comp,q.comp,a₁,a₂] at o
      rw [← Category.assoc,← Category.assoc _ _ v,q.comp,q.comp]
      exact o)
  rw [hq,arrowBase] at g
  exact g

open CategoryTheory.Limits (equalizer)
open Mot.MappingUniversal.Square
open MotMappingPointwise (sideIndex rectify)

variable {T U : SSet.{u+1}}
lemma degPre (r : U ⟶ T) (i : Fin 2) (a : T ⟶ Arr C) :
    r ≫ deg i a = deg i (r ≫ a) := by
  apply uncurry_injective
  rw [uncurry_natural_left,deg,deg,uncurry_curry,uncurry_curry,uncurry_natural_left]
  rfl

def Condition (i : Fin 2) (w : T ⟶ Arr (Arr C)) :=
  tri w i.rev ≫ edgeRestriction C (sideIndex i) =
    deg i (tri w i ≫ edgeRestriction C (sideIndex i)) ≫ edgeRestriction C (sideIndex i)

def Standard (i : Fin 2) (w : T ⟶ Arr (Arr C)) :=
  tri w i.rev = deg i (tri w i ≫ edgeRestriction C 1)

structure Rectification (C : SSet.{u+1}) (i : Fin 2) where
  run : ∀ {T : SSet.{u+1}} (w : T ⟶ Arr (Arr C)), Condition i w → (T ⟶ Tri C)
  first : ∀ {T : SSet.{u+1}} (w : T ⟶ Arr (Arr C)) (h : Condition i w),
    run w h ≫ edgeRestriction C (sideIndex i) = tri w i ≫ edgeRestriction C (sideIndex i)
  second : ∀ {T : SSet.{u+1}} (w : T ⟶ Arr (Arr C)) (h : Condition i w),
    run w h ≫ edgeRestriction C (sideIndex i.rev) = tri w i ≫ edgeRestriction C (sideIndex i.rev)
  long : ∀ {T : SSet.{u+1}} (w : T ⟶ Arr (Arr C)) (h : Condition i w),
    run w h ≫ edgeRestriction C 1 = tri w i.rev ≫ edgeRestriction C (sideIndex i.rev)
  std : ∀ {T : SSet.{u+1}} (w : T ⟶ Arr (Arr C)) (h : Condition i w),
    Standard i w → run w h = tri w i
  nat : ∀ {T U : SSet.{u+1}} (w : T ⟶ Arr (Arr C)) (h : Condition i w)
    (r : U ⟶ T) (v : U ⟶ Arr (Arr C)) (k : Condition i v), r ≫ w = v → r ≫ run w h = run v k

lemma rectification (C : SSet.{u+1}) [C.Quasicategory] (i : Fin 2) :
    Nonempty (Rectification C i) := by
  let A := Arr (Arr C)
  let l := tri (𝟙 A) i.rev ≫ edgeRestriction C (sideIndex i)
  let r := deg i (tri (𝟙 A) i ≫ edgeRestriction C (sideIndex i)) ≫ edgeRestriction C (sideIndex i)
  let V := equalizer l r
  let j := equalizer.ι l r
  have c : Condition i j := by
    have e := equalizer.condition l r
    unfold l r at e
    rw [← Category.assoc,← Category.assoc j,← triPre,Category.comp_id,degPre,
      ← Category.assoc j,← triPre,Category.comp_id] at e
    exact e
  let b := tri j i.rev
  let a := tri j i
  let k := equalizer.ι b (deg i (a ≫ edgeRestriction C 1))
  have e : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 := by
    unfold a b
    fin_cases i
    · exact seam _
    · exact (seam _).symm
  obtain ⟨d,f,g,t,u⟩ := rectify k i a b (k ≫ a) e c rfl (by
    rw [show k ≫ b = k ≫ deg i (a ≫ edgeRestriction C 1) from equalizer.condition _ _,
      degPre,Category.assoc])
  have coeff {T : SSet.{u+1}} (w : T ⟶ A) (h : Condition i w) : ∃ p : T ⟶ V, p ≫ j = w := by
    have h' : w ≫ l = w ≫ r := by
      unfold l r
      rw [← Category.assoc,← Category.assoc w,← triPre,Category.comp_id,degPre,
        ← Category.assoc w,← triPre,Category.comp_id]
      exact h
    exact ⟨equalizer.lift w h',equalizer.lift_ι _ _⟩
  choose p hp using @coeff
  refine ⟨⟨fun {T} w h => p w h ≫ d,?_,?_,?_,?_,?_⟩⟩
  · intro T w h; rw [Category.assoc,f,← Category.assoc]; unfold a; rw [← triPre,hp]
  · intro T w h; rw [Category.assoc,g,← Category.assoc]; unfold a; rw [← triPre,hp]
  · intro T w h; rw [Category.assoc,t,← Category.assoc]; unfold b; rw [← triPre,hp]
  · intro T w h s
    have e' : p w h ≫ b = p w h ≫ deg i (a ≫ edgeRestriction C 1) := by
      unfold a b; rw [degPre,← Category.assoc,← triPre,← triPre,hp]; exact s
    have v : equalizer.lift _ e' ≫ k = p w h := equalizer.lift_ι _ _
    rw [← v,Category.assoc,u,← Category.assoc,v]
    unfold a; rw [← triPre,hp]
  · intro T U w h r v m e'
    have z : r ≫ p w h = p v m := by
      apply (cancel_mono j).mp; rw [Category.assoc,hp,hp,e']
    rw [← Category.assoc,z]

variable {x : Vertex C} (e : Edge x y)
abbrev fix (T : SSet.{u+1}) (e : Edge x y) := SSet.const (X := T) (Named (SSet.yonedaEquiv.symm e.edge))

lemma fixEnds (T : SSet.{u+1}) : fix T e ≫ src _ = SSet.const x ∧ fix T e ≫ tgt _ = SSet.const y := by
  have h : fix T e = toUnit T ≫ Slice.nameEdge e := (SSet.comp_const _ _).symm
  rw [h,Category.assoc,Category.assoc,(Slice.nameEnds e).1,(Slice.nameEnds e).2,SSet.comp_const,SSet.comp_const]
  exact ⟨rfl,rfl⟩

structure LiftTriangle (a : T ⟶ H y) (m : T ⟶ Tri C) : Prop where
  long : m ≫ edgeRestriction C 1 = a ≫ Slice.line y
  endEq : m ≫ edgeRestriction C 0 = fix T e

lemma degSame (i : Fin 2) (l r : T ⟶ Arr C)
    (h : l ≫ atI i _ = r ≫ atI i _) :
    deg i l ≫ edgeRestriction C (sideIndex i) = deg i r ≫ edgeRestriction C (sideIndex i) := by
  apply uncurry_injective
  rw [degFace,degFace]
  have k : stdSimplex.δ (sideIndex i) ≫ stdSimplex.σ.{u+1} i =
      SSet.const (stdSimplex.const 1 i _) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [k]
  rw [atI,← end_uncurry,← end_uncurry] at h
  exact congrArg (snd Δ[1] T ≫ ·) h

lemma fromTriangle {a : T ⟶ H y} {m : T ⟶ Tri C} (h : LiftTriangle e a m) :
    ∃ z : T ⟶ Arr (H y), z ≫ src _ = a ∧ z ≫ tgt _ = SSet.const (basePoint e) ∧
      tri (z ≫ act (Slice.line y)) 1 = m ∧
      tri (z ≫ act (Slice.line y)) 0 = deg 1 (a ≫ Slice.line y) := by
  let l := a ≫ Slice.line y
  let d := m ≫ edgeRestriction C 2
  obtain ⟨w,p,q⟩ := Square.glue (deg 1 l) m ((degId 1 l 1 (.inl rfl)).trans h.long.symm)
  have s : w ≫ act (src C) = d ≫ act (𝟙 C) := by
    rw [← Square.left,q,act,CategoryTheory.Functor.map_id,Category.comp_id]
  have t : w ≫ act (tgt C) = d ≫ act (SSet.const y) := by
    rw [← Square.right,p]
    exact degConst 1 l d y 0 (by unfold l; rw [atI,← show tgt C = evalAt C 1 1 from rfl,
      (endsOf a).2,SSet.comp_const]) (.inr ⟨rfl,rfl⟩)
  obtain ⟨z,hz,hw⟩ := bundle d w s t
  refine ⟨z,?_,?_,by rw [hw,q],by rw [hw,p]⟩
  · apply over_ext
    · exact (ev z (pr y) 0).symm.trans (by
        rw [hz]; unfold d; change _ ≫ src _ = _
        rw [← (faceEnds m).1,h.long,(endsOf a).1,Category.comp_id])
    · exact (ev z (Slice.line y) 0).symm.trans (by
        rw [hw,← show src _ = evalAt (Arr C) 1 0 from rfl,← bottom,p,degId 1 l 2 (.inr rfl)])
  · apply over_ext
    · exact (ev z (pr y) 1).symm.trans (by
        rw [hz]; unfold d; change _ ≫ tgt _ = _
        rw [(faceEnds m).2.2,h.endEq,(fixEnds e T).1,SSet.const_comp]; rfl)
    · exact (ev z (Slice.line y) 1).symm.trans (by
        rw [hw,SSet.const_comp,← show tgt _ = evalAt (Arr C) 1 1 from rfl,← top,q,h.endEq]; rfl)

lemma hExt {p q : T ⟶ Arr (H y)}
    (s : p ≫ act (Slice.line y) = q ≫ act (Slice.line y)) : p = q := by
  apply arrExt _ s
  have l := (arrSides p).1
  rw [s,(arrSides q).1] at l
  unfold act at l
  rw [CategoryTheory.Functor.map_id,Category.comp_id,Category.comp_id] at l
  exact l.symm

lemma triId (a : T ⟶ Arr C) (i : Fin 2) :
    tri (MotMappingPointwise.Border.still a) i = deg i.rev a := by
  apply uncurry_injective
  rw [tri,deg,uncurry_curry,uncurry_curry,raw,MotMappingPointwise.Border.still,
    uncurry_curry,uncurry_natural_left]
  have e : Pointwise.Prism.piece.{u+1} (n := 1) i ≫ fst _ _ = stdSimplex.σ i.rev := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [← e]
  rfl

lemma identLine (a : Vertex (H y)) (i : Fin 2) :
    tri (ident a ≫ act (Slice.line y)) i =
      deg i.rev (SSet.const (X := pt) (bar a)) := by
  rw [← triId]
  congr 1

lemma fixedRight {a : T ⟶ H y} {z : T ⟶ Arr (H y)}
    (_s : z ≫ src _ = a) (t : z ≫ tgt _ = SSet.const (basePoint e)) :
    Condition 1 (z ≫ act (Slice.line y)) := by
  change tri _ 0 ≫ edgeRestriction _ 0 = deg 1 (tri _ 1 ≫ edgeRestriction _ 0) ≫ edgeRestriction _ 0
  rw [Square.right,top,tgt,ev,← show tgt _ = evalAt (H y) 1 1 from rfl,t,SSet.const_comp]
  rw [(arrSides z).2]
  exact (degConst 1 (fix T e) _ y 0 (fixEnds e T).2 (.inr ⟨rfl,rfl⟩)).symm

lemma normalizeFamily (R : Rectification C 1) {a : T ⟶ H y} {z : T ⟶ Arr (H y)}
    (s : z ≫ src _ = a) (t : z ≫ tgt _ = SSet.const (basePoint e)) :
    LiftTriangle e a (R.run _ (fixedRight e s t)) := by
  constructor
  · rw [R.long]
    change tri _ 0 ≫ edgeRestriction _ 2 = _
    rw [bottom,src,ev,← show src _ = evalAt (H y) 1 0 from rfl,s]
  · rw [show (0 : Fin 3) = sideIndex 1 from rfl,R.first]
    change tri _ 1 ≫ edgeRestriction _ 0 = _
    rw [top,tgt,ev,← show tgt _ = evalAt (H y) 1 1 from rfl,t,SSet.const_comp]
    rfl

lemma across {P : SSet.{u+1}} {a : T ⟶ P} {b : Vertex P} {z : T ⟶ Arr P}
    (s : z ≫ src _ = a) (t : z ≫ tgt _ = SSet.const b)
    {i j : Vertex T} (f : Edge i j)
    {l r : Vertex P} (g : Edge l r)
    (hg : a.app _ f.edge = g.edge)
    (p : Edge l b) (q : Edge r b)
    (hp : readSimplex (SSet.const i ≫ z) = p.edge)
    (hq : readSimplex (SSet.const j ≫ z) = q.edge) :
    homMk p = homMk g ≫ homMk q := by
  let w := Slice.nameEdge f ≫ act z
  have m := Slice.commute p (.id b) g q w (by
    unfold w; rw [src,ev,← show src _ = evalAt T 1 0 from rfl,(Slice.nameEnds f).1]; exact hp)
    (by
      unfold w act
      rw [Category.assoc,← CategoryTheory.Functor.map_comp,t,readAct]
      change P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b = _
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl)
    (by
      unfold w act
      rw [Category.assoc,← CategoryTheory.Functor.map_comp,s,readAct,Slice.readName,hg])
    (by unfold w; rw [tgt,ev,← show tgt _ = evalAt T 1 1 from rfl,(Slice.nameEnds f).2]; exact hq)
  rw [homMk_id,Category.comp_id] at m
  exact m

abbrev I := (Δ[1] : SSet.{u+1})
abbrev start : Vertex I.{u} := stdSimplex.obj₀Equiv.symm 0
abbrev finish : Vertex I.{u} := stdSimplex.obj₀Equiv.symm 1
def unitEdge : Edge start.{u} finish.{u} :=
  Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (by decide) (by decide)

def tailMap {P : SSet.{u+1}} {a b : Vertex P} (f : Edge a b) : I ⟶ Arr P :=
  curry (MotYoneda.PrismComparison.later ≫ SSet.yonedaEquiv.symm f.edge)

lemma tailSides {P : SSet.{u+1}} {a b : Vertex P} (f : Edge a b) :
    tailMap f ≫ src _ = SSet.yonedaEquiv.symm f.edge ∧
    tailMap f ≫ tgt _ = SSet.const b ∧ SSet.const (X := pt) finish ≫ tailMap f = ident b := by
  have h : SSet.const (X := I) finish ≫ SSet.yonedaEquiv.symm f.edge = SSet.const b := by
    rw [SSet.const_comp]
    exact congrArg (SSet.const (X := I)) (show (SSet.yonedaEquiv.symm f.edge).app _ finish = b from
      by rw [show finish.{u} = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) by decide]; exact f.tgt_eq)
  have q : atEnd 0 I ≫ MotYoneda.PrismComparison.later.{u+1} = 𝟙 I := by
    ext m z; apply stdSimplex.ext; intro i; exact max_eq_right (Fin.zero_le _)
  have r : atEnd 1 I ≫ MotYoneda.PrismComparison.later.{u+1} = SSet.const finish := by
    ext m z; apply stdSimplex.ext; intro i; exact max_eq_left (Fin.le_last _)
  unfold tailMap
  refine ⟨by rw [src,← end_uncurry,uncurry_curry,← Category.assoc,q,Category.id_comp],
    by rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc,r,h],?_⟩
  apply uncurry_injective
  have e : (I ◁ SSet.const (X := pt) finish) ≫ MotYoneda.PrismComparison.later.{u+1} =
      (ρ_ I).hom ≫ SSet.const finish := by
    ext m z; apply stdSimplex.ext; intro i; exact max_eq_right (Fin.le_last _)
  rw [uncurry_natural_left,uncurry_curry,← Category.assoc,e,Category.assoc,h,
    SSet.comp_const,ident,uncurry_curry]

structure Represents {a : Vertex (H y)} (p : mk a ⟶ mk (basePoint e)) (m : pt ⟶ Tri C) : Prop
    extends LiftTriangle e (SSet.const a) m where
  realizes : ∃ (z : pt ⟶ Arr (H y)) (f : Edge a (basePoint e)),
    tri (z ≫ act (Slice.line y)) 1 = m ∧
    tri (z ≫ act (Slice.line y)) 0 = deg 1 (SSet.const a ≫ Slice.line y) ∧
    readSimplex z = f.edge ∧ homMk f = p

lemma endpoint {P : SSet.{u+1}} {a b : Vertex P} (e : Edge a b) :
    SSet.const (X := pt) start ≫ SSet.yonedaEquiv.symm e.edge = SSet.const a := by
  rw [SSet.const_comp,show start.{u} = stdSimplex.objEquiv.symm (SimplexCategory.δ 1) by decide]
  exact congrArg (SSet.const (X := pt)) e.src_eq

open MotMappingPointwise (identEnd)
lemma represents [C.Quasicategory] {a : Vertex (H y)} (p : mk a ⟶ mk (basePoint e)) :
    ∃ m, Represents e p m := by
  have : (H y).Quasicategory := pathsQuasi _ _
  obtain ⟨f,hf⟩ := representative p
  change Edge a (basePoint e) at f
  obtain ⟨R⟩ := rectification C 1
  obtain ⟨l,r,t⟩ := tailSides f
  have h := normalizeFamily e R l r
  let m := R.run _ (fixedRight e l r)
  obtain ⟨z,s,b,c,d⟩ := fromTriangle e h
  have stop : SSet.const (X := pt) finish ≫ z = ident (basePoint e) := by
    have v : SSet.const (X := pt) finish ≫ m = deg 0 (SSet.const (bar (basePoint e))) := by
      have k := fixedRight e (identEnd (basePoint e) 0) (identEnd (basePoint e) 1)
      unfold m
      rw [R.nat _ _ (SSet.const finish) _ k (by rw [← Category.assoc,t])]
      rw [R.std _ k,identLine]
      · rfl
      · change tri _ 0 = deg 1 (tri _ 1 ≫ edgeRestriction _ 1)
        rw [identLine,identLine,show (1 : Fin 2).rev = 0 by decide,degId 0 _ 1 (.inr rfl)]
        rfl
    apply hExt
    apply Square.ext
    · rw [Category.assoc,triPre,d,degPre,← Category.assoc,← l,← Category.assoc,t,identEnd,
        SSet.const_comp,identLine]; rfl
    · rw [Category.assoc,triPre,c,identLine]
      exact v
  let g : Edge a (basePoint e) := edgeOf (SSet.const start ≫ z)
    (by rw [Category.assoc,s,endpoint]) (by rw [Category.assoc,b,SSet.comp_const])
  have u := across s b unitEdge f (by exact Equiv.apply_symm_apply SSet.yonedaEquiv f.edge)
    g (.id _) rfl (by rw [stop,readIdent]; rfl)
  rw [homMk_id,Category.comp_id,hf] at u
  refine ⟨SSet.const start ≫ m,⟨⟨?_,?_⟩,SSet.const start ≫ z,g,?_,?_,rfl,u⟩⟩
  · rw [Category.assoc,show m ≫ edgeRestriction C 1 = _ from h.long,← Category.assoc,endpoint]
  · rw [Category.assoc,show m ≫ edgeRestriction C 0 = _ from h.endEq,fix,SSet.comp_const]
  · rw [Category.assoc,triPre,c]
  · rw [Category.assoc,triPre,d,degPre,← Category.assoc,endpoint]

open MotMappingPointwise.Border (swap swapSurj swapEnd swapLeft still stillEnd stillPre stillPost)

namespace Fork
abbrev K := forkShape.{u}
abbrev leftLeg : I.{u} ⟶ K := horn₂₂.ι₀₂
abbrev rightLeg : I.{u} ⟶ K := horn₂₂.ι₁₂
def Side (f : I.{u} ⟶ K) := f ≫ fold = 𝟙 _ ∧ f.app _ finish = tip
lemma leftSide : Side leftLeg.{u} := by
  constructor
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  · apply Subtype.ext; decide
lemma rightSide : Side rightLeg.{u} := by
  constructor
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  · apply Subtype.ext; decide

variable (e : Edge x y)
abbrev Dg := fold ≫ SSet.yonedaEquiv.symm e.edge
abbrev Cone := Mot.cones (Dg e)
abbrev pos : Cone e ⟶ C := first _ _
abbrev legsAt : K ⊗ Cone e ⟶ Arr C := swap (leg (diagonal K C) (fixedDiagram (Dg e)))
abbrev vertexAt : Cone e ⟶ Arr C := CartesianMonoidalCategory.lift (SSet.const tip) (𝟙 _) ≫ legsAt e

lemma legSrc : legsAt e ≫ src C = snd _ _ ≫ pos e := by
  have s := (endsOf (𝟙 (Cone e))).1
  rw [Category.id_comp,Category.id_comp] at s
  unfold legsAt
  rw [src,swapEnd,← show src _ = evalAt (Mapping K C) 1 0 from rfl,s,uncurry_natural_left]
  unfold diagonal
  rw [uncurry_curry]
  rfl

lemma legTgt : legsAt e ≫ tgt C = fst _ _ ≫ Dg e := by
  have s := (endsOf (𝟙 (Cone e))).2
  rw [Category.id_comp,Category.id_comp] at s
  unfold legsAt
  rw [tgt,swapEnd,← show tgt _ = evalAt (Mapping K C) 1 1 from rfl,s]
  unfold fixedDiagram name
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  rfl

lemma tipTgt : (Dg e).app _ tip = y := by
  have h : fold.{u}.app _ tip = finish := by apply stdSimplex.objEquiv.injective; decide
  change (SSet.yonedaEquiv.symm e.edge).app _ (fold.app _ tip) = _
  rw [h,show finish.{u} = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) by decide]
  exact e.tgt_eq

def anchor : Cone e ⟶ H y :=
  pack (pos e) (vertexAt e)
    (by rw [vertexAt,Category.assoc,legSrc,Category.comp_id]; rfl)
    (by rw [vertexAt,Category.assoc,legTgt,SSet.comp_const,← Category.assoc,
          lift_fst,SSet.const_comp,tipTgt])

def panel (f : I ⟶ K) : Cone e ⟶ Arr (Arr C) := curry ((f ▷ Cone e) ≫ legsAt e)

lemma panelLeft (f : I ⟶ K) : panel e f ≫ act (src C) = still (pos e) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,panel,uncurry_curry,Category.assoc,legSrc,still,uncurry_curry]
  rfl

lemma panelRight {f : I ⟶ K} (h : Side f) : panel e f ≫ act (tgt C) = fix _ e := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,panel,uncurry_curry,Category.assoc,legTgt,← Category.assoc,
    show f ▷ Cone e ≫ fst _ _ = fst _ _ ≫ f from rfl,Category.assoc,Dg,← Category.assoc f,h.1,
    Category.id_comp,fix,constName,name,uncurry_natural_left,uncurry_curry]
  rfl

lemma panelTop {f : I ⟶ K} (h : Side f) : panel e f ≫ tgt _ = anchor e ≫ Slice.line y := by
  rw [tgt,← end_uncurry,panel,uncurry_curry,← Category.assoc]
  change CartesianMonoidalCategory.lift (SSet.const finish ≫ f) (𝟙 _) ≫ legsAt e = _
  rw [SSet.const_comp,h.2]
  rfl

lemma admissible (f : I ⟶ K) : Condition 0 (panel e f) := by
  change tri _ 1 ≫ edgeRestriction _ 2 = deg 0 (tri _ 0 ≫ edgeRestriction _ 2) ≫ edgeRestriction _ 2
  rw [Square.left,panelLeft,bottom]
  have a : (panel e f ≫ src _) ≫ src _ = pos e := by
    rw [src,src,← ev,← show src C = evalAt C 1 0 from rfl,panelLeft,stillEnd]
  apply uncurry_injective
  rw [degFace,still,uncurry_curry,show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ.{u+1} 0 =
    SSet.const start from by apply SSet.yonedaEquiv.injective;apply stdSimplex.objEquiv.injective;decide]
  rw [src,← end_uncurry] at a
  rw [← a]
  rfl

lemma rotated (B : Rectification C 0) {f : I ⟶ K} (h : Side f) :
    LiftTriangle e (anchor e) (B.run _ (admissible e f)) := by
  constructor
  · rw [B.long]
    change tri _ 1 ≫ edgeRestriction _ 0 = _
    rw [top,panelTop e h]
  · rw [show (0 : Fin 3) = sideIndex (0 : Fin 2).rev from rfl,B.second]
    change tri _ 0 ≫ edgeRestriction _ 0 = _
    rw [Square.right,panelRight e h]

variable {e}
structure Panel (a : Vertex (H y)) (e : Edge x y) (m : pt ⟶ Tri C) (w : pt ⟶ Arr (Arr C)) : Prop where
  low : tri w 0 = m
  high : tri w 1 = deg 0 (m ≫ edgeRestriction C 1)
  top : w ≫ tgt _ = SSet.const (bar a)
  left : w ≫ act (src C) = ident a.val.1
  right : w ≫ act (tgt C) = fix pt e

lemma panelOf {a : Vertex (H y)} {m : pt ⟶ Tri C} (h : LiftTriangle e (SSet.const a) m) :
    ∃ w, Panel a e m w := by
  obtain ⟨w,l,r⟩ := Square.glue m (deg 0 (m ≫ edgeRestriction C 1))
    (degId 0 _ 1 (.inr rfl)).symm
  have q : m ≫ edgeRestriction C 1 = SSet.const (bar a) := h.long.trans (SSet.const_comp _ _)
  refine ⟨w,l,r,?_,?_,?_⟩
  · rw [← Square.top,r,degId 0 _ 0 (.inl rfl),q]
  · rw [← Square.left,r,degConst 0 _ (ident x) a.val.1 2 _ (.inl ⟨rfl,rfl⟩)]
    · apply uncurry_injective
      rw [act,uncurry_natural_right,SSet.comp_const,ident,uncurry_curry]
    · rw [q]; exact ((barEnds a pt).1.trans (Category.comp_id _))
  · rw [← Square.right,l,h.endEq]

lemma realize (e : Edge x y) (a : Vertex (H y)) {m n : pt ⟶ Tri C}
    {w v : pt ⟶ Arr (Arr C)} (p : Panel a e m w) (q : Panel a e n v) :
    ∃ c : Vertex (Cone e), (anchor e).app _ c = a ∧
      SSet.const (X := pt) c ≫ panel e leftLeg = w ∧ SSet.const (X := pt) c ≫ panel e rightLeg = v := by
  let h := horn₂₂.isPushout.{u+1}.map (tensorRight pt)
  have same (w : pt ⟶ Arr (Arr C)) (hw : w ≫ tgt _ = SSet.const (bar a)) :
      (stdSimplex.δ 0 ▷ pt) ≫ uncurry w = SSet.const (bar a) := by
    rw [tgt,← end_uncurry] at hw
    rw [stdSimplex.δ_zero_eq_const]
    exact (congrArg (snd Δ[0] pt ≫ ·) hw).trans (SSet.comp_const _ _)
  have j := (same w p.top).trans (same v q.top).symm
  let t := h.desc (uncurry w) (uncurry v) j
  have l : (leftLeg ▷ pt) ≫ t = uncurry w := h.inl_desc _ _ _
  have r : (rightLeg ▷ pt) ≫ t = uncurry v := h.inr_desc _ _ _
  have sl : t ≫ src _ = SSet.const a.val.1 := by
    apply h.hom_ext
    · change (leftLeg ▷ pt) ≫ _ = _
      rw [← Category.assoc,l,← uncurry_natural_right,p.left,ident,uncurry_curry,SSet.comp_const]
    · change (rightLeg ▷ pt) ≫ _ = _
      rw [← Category.assoc,r,← uncurry_natural_right,q.left,ident,uncurry_curry,SSet.comp_const]
  have sr : t ≫ tgt _ = fst _ _ ≫ Dg e := by
    have aux {f : I ⟶ K} (hf : Side f) {w : pt ⟶ Arr (Arr C)}
        (l : (f ▷ pt) ≫ t = uncurry w) (b : w ≫ act (tgt C) = fix pt e) :
        (f ▷ pt) ≫ t ≫ tgt _ = (f ▷ pt) ≫ fst _ _ ≫ Dg e := by
      rw [← Category.assoc,l,← uncurry_natural_right,b,fix,constName,name,uncurry_natural_left,
        uncurry_curry,← Category.assoc (f ▷ pt),show f ▷ pt ≫ fst _ _ = fst _ _ ≫ f from rfl,
        Category.assoc,Dg,← Category.assoc f,hf.1,Category.id_comp]; rfl
    exact h.hom_ext (aux leftSide l p.right) (aux rightSide r q.right)
  obtain ⟨u,hu⟩ := swapSurj t
  have us : u ≫ src _ = SSet.const a.val.1 ≫ diagonal K C := by
    apply uncurry_injective
    erw [src,← swapEnd,hu,sl,uncurry_natural_left,
      diagonal,uncurry_curry]
    rfl
  have ut : u ≫ tgt _ = SSet.const a.val.1 ≫ fixedDiagram (Dg e) := by
    apply uncurry_injective
    erw [tgt,← swapEnd,hu,sr]
    unfold fixedDiagram name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    rfl
  let c : pt ⟶ Cone e := pack (SSet.const a.val.1) u us ut
  have wt : (K ◁ c) ≫ legsAt e = t := by
    rw [legsAt,← swapLeft]; exact hu
  have test (f : I ⟶ K) (w : pt ⟶ Arr (Arr C)) (hw : (f ▷ pt) ≫ t = uncurry w) :
      c ≫ panel e f = w := by
    apply uncurry_injective
    rw [uncurry_natural_left,panel,uncurry_curry,← hw,← wt]
    rfl
  have z : c ≫ anchor e = SSet.const a := by
    apply over_ext
    · exact (SSet.const_comp a (pr y)).symm
    · change c ≫ anchor e ≫ Slice.line y = _
      rw [← panelTop e leftSide,← Category.assoc,test _ _ l,p.top,SSet.const_comp]; rfl
  let b := c.app (op ⦋0⦌) PUnit.unit
  have bc : SSet.const (X := pt) b = c := Boundary.atPoint _
  refine ⟨b,?_,by rw [bc,test _ _ l],by rw [bc,test _ _ r]⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app z (op ⦋0⦌)) PUnit.unit
  rw [MotCompact.constZero] at eq
  exact eq

lemma panelAt (c : Vertex (Cone e)) (f : I ⟶ K) :
    (ρ_ I).inv ≫ uncurry (SSet.const (X := pt) c ≫ panel e f) =
      f ≫ Pointwise.flip K C 1 (simplex c.val.2) := by
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_natural_left,panel,uncurry_curry,
    uncurry_natural_left f,Pointwise.flip_def,MotCompact.simplex,Equiv.symm_apply_apply,uncurry_curry]
  have r : (I ◁ SSet.const (X := pt) c) ≫ (f ▷ Cone e) ≫ legsAt e =
      (f ▷ pt) ≫ swap (SSet.const (X := pt) c.val.2) := by
    change _ = (f ▷ pt) ≫ swap (SSet.const (X := pt) ((leg (diagonal K C) (fixedDiagram (Dg e))).app _ c))
    rw [← SSet.const_comp,swapLeft]
    rfl
  rw [r,uncurry_natural_left,MotMappingPointwise.Border.swap,uncurry_curry,uncurry_natural_left]
  rfl

abbrev initial (e : Edge x y) : Vertex (Cone e) :=
  (MotMappingPointwise.mapCone fold (SSet.yonedaEquiv.symm e.edge)).app _ (startCone fold)

lemma startRead :
    simplex (startCone fold.{u}).val.2 = SSet.yonedaEquiv (curry ((fold ▷ I) ≫ MotKan.shrink 1)) := by
  let a := curry ((fold.{u} ▷ I) ≫ MotKan.shrink 1)
  let b := curry ((ρ_ I).hom ≫ a)
  have h : SSet.const (X := pt) (startCone fold).val.2 = b := Boundary.atPoint b
  unfold MotCompact.simplex
  rw [h]
  unfold b
  rw [uncurry_curry,Iso.inv_hom_id_assoc]

lemma panelInitial (e : Edge x y) :
    SSet.const (X := pt) (initial e) ≫ panel e leftLeg =
      SSet.const (X := pt) (initial e) ≫ panel e rightLeg := by
  apply uncurry_injective
  apply (cancel_epi (ρ_ _).inv).mp
  rw [panelAt,panelAt]
  let G := SSet.yonedaEquiv.symm e.edge
  have h : simplex (initial e).val.2 =
      ((ihom K).map G).app _ (simplex (startCone fold).val.2) :=
    readAct (SSet.const (X := pt) (startCone fold).val.2) ((ihom K).map G) |>.trans rfl
  rw [h,startRead,Pointwise.flip_def,← SSet.yonedaEquiv_symm_comp,Equiv.symm_apply_apply,
    uncurry_natural_right,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  have q (f : I.{u} ⟶ K) (hf : Side f) :
      (I ◁ f) ≫ (β_ I K).hom ≫ (fold ▷ I) = (β_ I I).hom := by
    change (β_ I I).hom ≫ ((f ≫ fold) ▷ I) = _
    rw [hf.1,id_whiskerRight,Category.comp_id]
  simp only [← Category.assoc]
  rw [Category.assoc (I ◁ leftLeg) _ (fold ▷ I),Category.assoc (I ◁ rightLeg) _ (fold ▷ I),
    q leftLeg leftSide,q rightLeg rightSide]

structure Projection (e : Edge x y) (B : Rectification C 0) (f : I ⟶ K) where
  z : Cone e ⟶ Arr (H y)
  s : z ≫ src _ = anchor e
  t : z ≫ tgt _ = SSet.const (basePoint e)
  m : tri (z ≫ act (Slice.line y)) 1 = B.run _ (admissible e f)
  n : tri (z ≫ act (Slice.line y)) 0 = deg 1 (anchor e ≫ Slice.line y)

lemma projection (e : Edge x y) (B : Rectification C 0) {f : I ⟶ K} (h : Side f) :
    Nonempty (Projection e B f) := by
  obtain ⟨z,s,t,m,n⟩ := fromTriangle e (rotated e B h)
  exact ⟨⟨z,s,t,m,n⟩⟩

namespace Projection
variable {B : Rectification C 0} {f : I ⟶ K} (P : Projection e B f)

def atCone (c : Vertex (Cone e)) : Edge ((anchor e).app _ c) (basePoint e) :=
  edgeOf (SSet.const c ≫ P.z)
    (by rw [Category.assoc,P.s,SSet.const_comp]) (by rw [Category.assoc,P.t,SSet.comp_const])

lemma restrict {c d : Vertex (Cone e)} (u : Edge c d) :
    homMk (P.atCone c) = homMk (u.map (anchor e)) ≫ homMk (P.atCone d) :=
  across P.s P.t u (u.map (anchor e)) rfl _ _ rfl rfl

lemma highAt (c : Vertex (Cone e)) :
    tri ((SSet.const (X := pt) c ≫ P.z) ≫ act (Slice.line y)) 1 =
      SSet.const c ≫ B.run _ (admissible e f) := by
  rw [Category.assoc,triPre,P.m]

lemma lowAt (c : Vertex (Cone e)) :
    tri ((SSet.const (X := pt) c ≫ P.z) ≫ act (Slice.line y)) 0 =
      deg 1 (SSet.const ((anchor e).app _ c) ≫ Slice.line y) := by
  rw [Category.assoc,triPre,P.n,degPre,← Category.assoc,SSet.const_comp]

lemma recovers {c : Vertex (Cone e)} {m : pt ⟶ Tri C} {w : pt ⟶ Arr (Arr C)}
    {p : HomotopyCategory.mk ((anchor e).app _ c) ⟶ HomotopyCategory.mk (basePoint e)}
    (h : Represents e p m) (v : Panel ((anchor e).app _ c) e m w)
    (a : SSet.const (X := pt) c ≫ panel e f = w) : homMk (P.atCone c) = p := by
  obtain ⟨z,g,l,r,hz,hg⟩ := h.realizes
  have cond : Condition 0 w := by
    change tri w 1 ≫ edgeRestriction C 2 = deg 0 (tri w 0 ≫ edgeRestriction C 2) ≫ edgeRestriction C 2
    rw [v.high,v.low]
    exact degSame 0 _ _ (faceEnds m).1
  have eq : SSet.const (X := pt) c ≫ P.z = z := by
    apply hExt
    apply Square.ext
    · rw [P.lowAt,r]
    · rw [P.highAt,l,B.nat _ _ _ _ cond a,B.std _ cond,v.low]
      change tri w 1 = deg 0 (tri w 0 ≫ edgeRestriction C 1)
      rw [v.low,v.high]
  rw [← hg]
  apply congrArg homMk
  exact Edge.ext ((congrArg readSimplex eq).trans hz)
end Projection

lemma coincides {B : Rectification C 0} (p : Projection e B leftLeg) (q : Projection e B rightLeg) :
    p.atCone (initial e) = q.atCone (initial e) := by
  let r := SSet.const (X := pt) (initial e)
  have cond : Condition 0 (r ≫ panel e rightLeg) := by
    have admissible_as_eq := admissible e rightLeg
    unfold Condition at admissible_as_eq
    unfold Condition
    rw [triPre,triPre,Category.assoc,admissible_as_eq,← Category.assoc,degPre,Category.assoc]
  have z : r ≫ p.z = r ≫ q.z := by
    apply hExt
    apply Square.ext
    · unfold r; rw [p.lowAt,q.lowAt]
    · unfold r
      rw [p.highAt,q.highAt,B.nat _ _ _ _ cond (panelInitial e),B.nat _ _ _ _ cond rfl]
  exact Edge.ext (congrArg readSimplex z)

set_option maxHeartbeats 600000 in
theorem pairs [C.Quasicategory] (d : Vertex (Cone e)) (hd : ∀ c : Vertex (Cone e), Nonempty (Edge c d))
    (δ : Edge (initial e) d) (a : Vertex (H y)) (p q : mk a ⟶ mk (basePoint e)) :
    ∃ z : mk a.val.1 ⟶ mk d.val.1, ∀ (b : Vertex (H y)) (r : mk b ⟶ mk a),
      Factors (mapHo (pr y) r ≫ z) (δ.map (pos e)) → r ≫ p = r ≫ q := by
  obtain ⟨B⟩ := rectification C 0
  obtain ⟨P⟩ := projection e B leftSide
  obtain ⟨Q⟩ := projection e B rightSide
  obtain ⟨m,hp⟩ := represents e p
  obtain ⟨n,hq⟩ := represents e q
  obtain ⟨w,hw⟩ := panelOf hp.toLiftTriangle
  obtain ⟨v,hv⟩ := panelOf hq.toLiftTriangle
  obtain ⟨c,hc,l,t⟩ := realize e a hw hv
  subst a
  have ep := P.recovers hp hw l
  have eq := Q.recovers hq hv t
  obtain ⟨f⟩ := hd c
  refine ⟨homMk (f.map (pos e)),?_⟩
  rintro b r ⟨g,hg⟩
  have w : g ≫ mapHo (pr y) (homMk (δ.map (anchor e))) =
      mapHo (pr y) (r ≫ homMk (f.map (anchor e))) := by
    unfold mapHo
    rw [CategoryTheory.Functor.map_comp]
    exact hg
  obtain ⟨u,hu,_⟩ := Slice.factor (y := y) (a := b) (b := (anchor e).app _ d)
    (c := (anchor e).app _ (initial e)) (r ≫ homMk (f.map (anchor e)))
    (homMk (δ.map (anchor e))) g w
  rw [← ep,← eq,P.restrict f,Q.restrict f,← Category.assoc,← Category.assoc,← hu,
    Category.assoc,Category.assoc,P.restrict δ |>.symm,Q.restrict δ |>.symm,coincides P Q]
end Fork

theorem pairs (E : TestArrow M D) (d : Diagonal.Data E) : Pairs E d := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  exact Fork.pairs (e := E.edge) d.d (fun c => ConeTest.factor c d.d d.hd) d.factor

end Coherence
end SquareLifting

theorem componentSurjectivity (k : Type u) [Field k] (M : Model k) (D : Components.Family k)
    (hD : Colimits D) : ComponentSurj M D :=
  SquareLifting.surj hD (SquareLifting.siteOfRepresented hD
    (SquareLifting.Coherence.representedOfPairs SquareLifting.Coherence.pairs))

end GeoVolumeTwo.MotCoherentDetection
