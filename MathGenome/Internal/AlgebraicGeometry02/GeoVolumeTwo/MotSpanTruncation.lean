import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanTruncation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanEdges
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanRealization

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanTruncation
open Mot SSet MotMappingCore MotMappingCore.Pointwise Mot.MappingCore MotSpanEdges
open MotSpanEdges.Components MotFiltered.Pieces Opposite MotSpanRealization

namespace Interval
variable {K : SSet.{u+1}}
lemma prismCocone {D : SSet.{u+1}} (p : K ⟶ D) (y : Vertex D)
    (R : Δ[1] ⊗ K ⟶ D) (s : atEnd 0 K ≫ R = p) (t : atEnd 1 K ≫ R = SSet.const y) :
    Nonempty (Vertex (cocones p)) := by
  let w := curry ((β_ K Δ[1]).hom ≫ R)
  have side (i : Fin 2) : (evalAt _ 1 i).app _ (Named w) = Named (atEnd i K ≫ R) := by
    have q : name w ≫ evalAt _ 1 i = name (atEnd i K ≫ R) := by
      rw [← end_uncurry,name,uncurry_curry]
      apply uncurry_injective
      unfold w
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,name,uncurry_curry]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋0⦌)) PUnit.unit
  refine ⟨⟨(y,Named w),Prod.ext ?_ ?_⟩⟩
  · change Named p = (evalAt _ 1 0).app _ (Named w)
    rw [side,s]
  · change (diagonal K D).app _ y = (evalAt _ 1 1).app _ (Named w)
    rw [side,t,diagonalNamed]


def sweep : I.{u} ⊗ I ⟶ I where
  app n := ↾fun x => MotMappingExistence.Crossing.joinTime x.2 x.1
  naturality := by intros; rfl

lemma filtered : FilteredAt Cardinal.aleph0.{u} I.{u} := by
  refine ⟨?_,?_⟩
  · let e := stdSimplex.isoNerve.{u+1} (1 : ℕ)
    have : InnerFibration e.hom := ⟨innerFibrations.of_isIso _⟩
    exact quasicategory_of_innerFibration e.hom
  intro A h f
  refine prismCocone f (endpoint 1) ((Δ[1] ◁ f) ≫ sweep) ?_ ?_
  · ext n x; exact MotMappingExistence.Crossing.join_zero.{u,u} (f.app n x)
  · ext n x; exact MotMappingExistence.Crossing.join_one.{u,u,u} (f.app n x)

lemma intervalSmall : Small.{u} I.{u}.N := by infer_instance

lemma casesVertex (j : Vertex I.{u}) : j = endpoint 0 ∨ j = endpoint 1 := by
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  fin_cases i <;> simp [endpoint]

lemma onlyId (j : Vertex I.{u}) (e : Edge (endpoint 1) j) :
    ∃ h : j = endpoint 1, e.ofEq rfl h = Edge.id _ := by
  have eq : e.edge = (Edge.id (endpoint 1)).edge := by
    apply stdSimplex.objEquiv.injective
    ext i
    have := (stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le i)
    have h : (stdSimplex.objEquiv e.edge).toOrderHom 0 = 1 :=
      congrArg stdSimplex.obj₀Equiv e.src_eq
    exact le_antisymm (Fin.le_last _) (h.symm.trans_le this)
  exact ⟨e.tgt_eq.symm.trans ((congrArg (I.δ 0) eq).trans (Edge.id _).tgt_eq),Edge.ext eq⟩

lemma topInjective (F : I ⟶ Spaces.{u}) {j : Vertex I} (e : Edge (endpoint 1) j) :
    Function.Injective (send (e.map F)) := by
  obtain ⟨h,he⟩ := onlyId j e
  subst j
  rw [show e = Edge.id _ from he,Edge.map_id]
  intro a b h
  unfold send at h
  rwa [actionId,mapπ₀_id_apply,mapπ₀_id_apply] at h

theorem terminalLeg (F : I ⟶ Spaces.{u}) (c : Vertex (cocones F)) (hc : IsColimit F c)
    (r : Edge (F.app _ (endpoint 1)) (apex F c)) (hr : Filtered.Leg c _ r) :
    Function.Bijective (send r) := by
  obtain ⟨l,hl,s,g⟩ := MotFiltered.groups _ intervalSmall filtered F c hc
  rw [show r = l (endpoint 1) from Edge.ext (hr.trans (hl _).symm)]
  constructor
  · intro a b eq
    obtain ⟨j,e,h⟩ := (g _).1 a b eq
    exact topInjective F e h
  · intro y
    obtain ⟨j,z,rfl⟩ := s y
    rcases casesVertex j with rfl|rfl
    · exact ⟨_,legRelation c unitEdge _ _ (hl _) (hl _) z⟩
    · exact ⟨z,rfl⟩

variable (F : I ⟶ Spaces.{u})
abbrev objAt (i : Fin 2) := Filtered.Obj (F.app _ (endpoint i))

lemma computation {A : SSet.{u}} (i : objAt F 0 ⟶ A) (h : Realizes F A i)
    (h₀ : Truncated (objAt F 0)) (h₁ : Truncated (objAt F 1))
    (X : Space.{u}) (p : A ⟶ X.val) (hp : anodyneExtensions p) :
    Truncated X.val ∧ (Function.Injective (send (unitEdge.map F)) →
      Function.Injective (mapπ₀ (i ≫ p))) := by
  obtain ⟨c,hc,ha,l,hl,el⟩ := h X p hp
  have ht := MotSpanEdges.filteredTruncated intervalSmall filtered F c hc (by
    intro j
    rcases casesVertex j with rfl|rfl
    · exact h₀
    · exact h₁)
  rw [ha] at ht
  refine ⟨ht,fun hi x y e => hi ?_⟩
  obtain ⟨r,hr⟩ := MotFiltered.coconeLegs c
  apply (terminalLeg F c hc _ (hr _)).1
  rw [legRelation c unitEdge l _ hl (hr _) x,legRelation c unitEdge l _ hl (hr _) y]
  rw [← el,mapπ₀_comp_apply,mapπ₀_comp_apply] at e
  exact (Function.LeftInverse.injective (f := mapπ₀ (eqToHom ha))
    (g := mapπ₀ (eqToHom ha.symm)) (by
      intro z
      rw [← mapπ₀_comp_apply,eqToHom_trans,eqToHom_refl,mapπ₀_id_apply])) e

end Interval

namespace Extra
open MotSpanEdges.Sections MotSpanEdges.Discreteness
variable {A B X Y : SSet.{u}} {C : Type u}

/-- Disjointly adjoin a family of isolated points. -/
def add (A : SSet.{u}) (C : Type u) : SSet.{u} where
  obj m := A.obj m ⊕ C
  map f := ↾(Sum.map (A.map f) id)
  map_id m := by ext x; cases x <;> simp
  map_comp f g := by ext x; cases x <;> simp

def incl (A : SSet.{u}) (C : Type u) : A ⟶ add A C where
  app _ := ↾Sum.inl
  naturality := by intros; rfl

def extra (A : SSet.{u}) (C : Type u) : disc C ⟶ add A C where
  app _ := ↾Sum.inr
  naturality := by intros; rfl

def join (f : A ⟶ B) (g : disc C ⟶ B) : add A C ⟶ B where
  app m := ↾(Sum.elim (f.app m) (g.app m))
  naturality := by
    intro m n a
    ext x
    cases x with
    | inl x => exact NatTrans.naturality_apply f a x
    | inr x => exact NatTrans.naturality_apply g a x

lemma extAdd {f g : add A C ⟶ B} (h : incl A C ≫ f = incl A C ≫ g)
    (k : extra A C ≫ f = extra A C ≫ g) : f = g := by
  ext m x
  cases x with
  | inl x => exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x
  | inr x => exact ConcreteCategory.congr_hom (NatTrans.congr_app k m) x

def extend (f : A ⟶ B) (C : Type u) := join (f ≫ incl B C) (extra B C)

lemma square (f : A ⟶ B) (C : Type u) :
    IsPushout f (incl A C) (incl B C) (extend f C) := by
  refine IsPushout.mk' rfl ?_ ?_
  · intro T p q h k
    exact extAdd h (congrArg (extra A C ≫ ·) k)
  · intro T p q h
    refine ⟨join p (extra A C ≫ q),rfl,extAdd ?_ rfl⟩
    exact h

lemma cobase {i : A ⟶ B} {j : A ⟶ X} {p : B ⟶ Y} {q : X ⟶ Y}
    (s : IsPushout i j p q) (h : anodyneExtensions i) : anodyneExtensions q :=
  MorphismProperty.IsStableUnderCobaseChange.of_isPushout s.flip h

lemma discKan (D : Type u) : (disc D).KanComplex := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j,hj⟩ := exists_ne i
  let d : D := SSet.yonedaEquiv (f j hj)
  refine ⟨SSet.const (X := Δ[n+1]) (Y := disc D) d,fun k hk => ?_⟩
  rw [SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk)
  cases n with
  | zero =>
    have : j = k := by omega
    subst k
    rfl
  | succ n =>
    have val (g : Δ[n+1] ⟶ disc D) (l : Fin (n+2)) :
        SSet.yonedaEquiv (stdSimplex.δ l ≫ g) = SSet.yonedaEquiv g := by
      rw [SSet.yonedaEquiv_comp]
      exact (NatTrans.naturality_apply g (SimplexCategory.δ l).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n+1⦌)))
    rcases lt_trichotomy j k with e|e|e
    · simpa only [val] using congrArg SSet.yonedaEquiv (hf j k hj hk e)
    · subst k; rfl
    · simpa only [val] using congrArg SSet.yonedaEquiv (hf k j hk hj e).symm

open HomotopicalAlgebra (Fibration fibrations)

lemma cancelAnodyne [X.KanComplex] [B.KanComplex] (s : X ⟶ A) (i : A ⟶ B) [Mono i]
    (hs : anodyneExtensions s) (h : anodyneExtensions (s ≫ i)) : anodyneExtensions i := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData i
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have ht := MotKan.liftComposite (s ≫ q.i) q.p (anodyneExtensions.comp_mem _ _ hs q.hi)
    (by rw [Category.assoc,q.fac]; exact MotKan.anodyneIso _ h)
  have : HasLiftingProperty i q.p := ht _ inferInstance
  exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty q.fac) q.hi

def separate (D C : Type u) : disc (D ⊕ C) ≅ add (disc D) C where
  hom := { app := fun _ => ↾id
           naturality := by intro m n f; ext x; cases x <;> rfl }
  inv := { app := fun _ => ↾id
           naturality := by intro m n f; ext x; cases x <;> rfl }
  hom_inv_id := by rfl
  inv_hom_id := by rfl

def representatives (A : SSet.{u}) (C : Type u) : disc (π₀ A ⊕ C) ⟶ add A C :=
  (separate (π₀ A) C).hom ≫ extend (ofVertex (pick (A := A))) C

lemma repsAnodyne [A.KanComplex] (t : Truncated A) (C : Type u) :
    anodyneExtensions (representatives A C) :=
  anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (cobase (square _ C) (selection t))

lemma discAnodyne [B.KanComplex] (t : Truncated B) {D : Type u} (f : disc D ⟶ B)
    (h : Function.Bijective fun d : D => π₀.mk (f.app (op ⦋0⦌) d)) :
    anodyneExtensions f := by
  have : (disc D).KanComplex := discKan D
  have : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y e
    let j := (SimplexCategory.const ⦋0⦌ n.unop 0).op
    apply h.1
    change π₀.mk (f.app _ ((disc D).map j x)) = π₀.mk (f.app _ ((disc D).map j y))
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply,e]
  apply monoAnodyne f (constantTruncated _) t
  constructor
  · intro x y e
    obtain ⟨s,rfl⟩ := π₀.mk_surjective x
    obtain ⟨t,rfl⟩ := π₀.mk_surjective y
    exact congrArg π₀.mk (show s = t from h.1 e)
  · intro z
    obtain ⟨s,hs⟩ := h.2 z
    exact ⟨π₀.mk s,hs⟩

def missed (i : A ⟶ B) := {z : π₀ B // z ∉ Set.range (mapπ₀ i)}
def isolated (i : A ⟶ B) : disc (missed i) ⟶ B := ofVertex (fun z => pick z.val)

lemma isolatedLabel (i : A ⟶ B) (m) (c : missed i) :
    (label B).app m ((isolated i).app m c) = c.val := by
  let j := (SimplexCategory.const ⦋0⦌ m.unop 0).op
  have w := NatTrans.naturality_apply (isolated i ≫ label B) j c
  change (label B).app (op ⦋0⦌) ((isolated i).app (op ⦋0⦌) c) =
    (label B).app m ((isolated i).app m c) at w
  rw [← w,label_vertex,isolated,Sections.atVertex,picked]

lemma imageLabel (i : A ⟶ B) (m) (x : A.obj m) :
    (label B).app m (i.app m x) = mapπ₀ i ((label A).app m x) := by
  let j := (SimplexCategory.const ⦋0⦌ m.unop 0).op
  change π₀.mk (B.map j (i.app m x)) = mapπ₀ i (π₀.mk (A.map j x))
  rw [mapπ₀_mk,NatTrans.naturality_apply]

lemma augmentedMono (i : A ⟶ B) [Mono i] : Mono (join i (isolated i)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  have diff (x : A.obj m) (c : missed i) (h : i.app m x = (isolated i).app m c) : False :=
    c.property ⟨(label A).app m x,by rw [← imageLabel,h,isolatedLabel]⟩
  intro x y e
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl ((mono_iff_injective (i.app m)).mp inferInstance e)
    | inr c => exact (diff x c e).elim
  | inr c =>
    cases y with
    | inl x => exact (diff x c e.symm).elim
    | inr d =>
      apply congrArg Sum.inr
      apply Subtype.ext
      exact (isolatedLabel i m c).symm.trans
        ((congrArg ((label B).app m) e).trans (isolatedLabel i m d))

lemma augmented [A.KanComplex] [B.KanComplex] (i : A ⟶ B) [Mono i]
    (t : Truncated A) (s : Truncated B) (hi : Function.Injective (mapπ₀ i)) :
    anodyneExtensions (join i (isolated i)) := by
  have : Mono (join i (isolated i)) := augmentedMono i
  have : (disc (π₀ A ⊕ missed i)).KanComplex := discKan _
  apply cancelAnodyne (representatives A (missed i)) _ (repsAnodyne t _)
  apply discAnodyne s
  let f := representatives A (missed i) ≫ join i (isolated i)
  let g (x : π₀ A ⊕ missed i) := π₀.mk (f.app (op ⦋0⦌) x)
  have l (x : π₀ A) : g (.inl x) = mapπ₀ i x := by
    change mapπ₀ i (π₀.mk ((ofVertex (pick (A := A))).app (op ⦋0⦌) x)) = _
    rw [Sections.atVertex,picked]
  have r (c : missed i) : g (.inr c) = c.val := by
    change π₀.mk ((isolated i).app (op ⦋0⦌) c) = _
    rw [← label_vertex,isolatedLabel]
  change Function.Bijective g
  constructor
  · rintro (x|x) (y|y) e
    · rw [l,l] at e; exact congrArg Sum.inl (hi e)
    · rw [l,r] at e; exact (y.property ⟨x,e⟩).elim
    · rw [r,l] at e; exact (x.property ⟨y,e.symm⟩).elim
    · rw [r,r] at e; exact congrArg Sum.inr (Subtype.ext e)
  · intro z
    by_cases h : z ∈ Set.range (mapπ₀ i)
    · obtain ⟨x,rfl⟩ := h
      exact ⟨_,l x⟩
    · exact ⟨_,r ⟨z,h⟩⟩

lemma glue [X.KanComplex] [A.KanComplex] [B.KanComplex]
    {i : X ⟶ A} {k : X ⟶ B} [Mono k] {a : A ⟶ Y} {b : B ⟶ Y}
    (s : IsPushout i k a b) (tx : Truncated X) (ta : Truncated A) (tb : Truncated B)
    (hk : Function.Injective (mapπ₀ k)) {Z : SSet.{u}} [Z.KanComplex] (p : Y ⟶ Z)
    (hp : anodyneExtensions p) : Truncated Z := by
  let C := missed k
  let d := join a (isolated k ≫ b)
  let j := join k (isolated k)
  have sq : IsPushout (extend i C) j d b := by
    apply IsPushout.of_top (v₁₁ := incl X C) (v₁₂ := incl A C) (h₁₁ := i)
    · exact s
    · exact extAdd s.w rfl
    · exact square i C
  have hd := cobase sq.flip (augmented k tx tb hk)
  have : (disc (π₀ A ⊕ C)).KanComplex := discKan _
  exact ofIso (MotKan.anodyneIso _ (anodyneExtensions.comp_mem _ _ (repsAnodyne ta C)
    (anodyneExtensions.comp_mem _ _ hd hp))) (constantTruncated _)

open CategoryTheory.Limits in
lemma replaceBoth {i : X ⟶ A} {k : X ⟶ B} {a : A ⟶ Y} {b : B ⟶ Y}
    (s : IsPushout i k a b) {L N : SSet.{u}} (l : A ⟶ L) (r : B ⟶ N)
    (hl : anodyneExtensions l) (hr : anodyneExtensions r) :
    ∃ (R : SSet.{u}) (p : Y ⟶ R) (a' : L ⟶ R) (b' : N ⟶ R),
      anodyneExtensions p ∧ IsPushout (i ≫ l) (k ≫ r) a' b' := by
  have t := IsPushout.of_hasPushout l a
  have v := IsPushout.of_hasPushout (b ≫ pushout.inr l a) r
  exact ⟨_,_,_,_,anodyneExtensions.comp_mem _ _ (cobase t hl) (cobase v.flip hr),
    (s.paste_horiz t).paste_vert v⟩

end Extra

lemma branchData (H : I ⟶ Spaces.{u}) {W U : Vertex Spaces.{u}} (a : Edge W U)
    (ha : SSet.yonedaEquiv H = a.edge)
    (tw : Truncated (Filtered.Obj W)) (tu : Truncated (Filtered.Obj U)) :
    Truncated (Interval.objAt H 0) ∧ Truncated (Interval.objAt H 1) ∧
      (Mono (onComponents a) → Function.Injective (send (unitEdge.map H))) := by
  have e : (unitEdge.map H).edge = a.edge := ha
  have s : H.app _ (endpoint 0) = W :=
    (unitEdge.map H).src_eq.symm.trans ((congrArg (Spaces.δ 1) e).trans a.src_eq)
  have t : H.app _ (endpoint 1) = U :=
    (unitEdge.map H).tgt_eq.symm.trans ((congrArg (Spaces.δ 0) e).trans a.tgt_eq)
  subst W U
  have q : unitEdge.map H = a := Edge.ext e
  subst a
  exact ⟨tw,tu,(mono_iff_injective _).mp⟩

open Mot.Motivic

theorem truncation : Expected.{u} := by
  intro F W U V a b ha hb tw tu tv mono
  let L := branch 2 (by decide) ≫ F
  let N := branch 1 (by decide) ≫ F
  obtain ⟨t₀,t₁,_⟩ := branchData L a ha tw tu
  obtain ⟨s₀,s₁,hb'⟩ := branchData N b hb tw tv
  obtain ⟨w,A,B,R,i,k,f,g,s,hL,hN,m,hR⟩ := realization F
  have mk : Mono k := m (testCocone N)
  have hn : Realizes N B k := by
    have e : eqToHom (congrArg Filtered.Obj w.symm) ≫ k = k := Category.id_comp k
    rwa [e] at hN
  obtain ⟨T,η,h⟩ := MotKan.replacement.{u}
  have ka : (T.obj A).KanComplex := (h A).2.1
  have kb : (T.obj B).KanComplex := (h B).2.1
  have ta := (Interval.computation L i hL t₀ t₁ ⟨_,ka⟩ (η.app A) (h A).1).1
  obtain ⟨tb,inj⟩ := Interval.computation N k hn s₀ s₁ ⟨_,kb⟩ (η.app B) (h B).1
  obtain ⟨Y,p,u,v,hp,sq⟩ := Extra.replaceBoth s (η.app A) (η.app B) (h A).1 (h B).1
  have ky : (T.obj Y).KanComplex := (h Y).2.1
  have kw : (Interval.objAt L 0).KanComplex := ((L.app _ (endpoint 0)).ob 0).property
  have mb : Mono (η.app B) := MotMappingColimits.anodyneMono _ (h B).1
  have tz := Extra.glue sq t₀ ta tb (inj (hb' mono)) (η.app Y) (h Y).1
  obtain ⟨c,hc,e⟩ := hR ⟨_,ky⟩ (p ≫ η.app Y) (anodyneExtensions.comp_mem _ _ hp (h Y).1)
  exact ⟨c,hc,e.symm ▸ tz⟩

end GeoVolumeTwo.MotSpanTruncation
