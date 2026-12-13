import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaInterchange

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Pointwise.Comparison Transport Family Interchange

namespace Restriction
open Change

lemma levels {K : SSet.{v}} (h : Small.{u} K.N) : FunctorToTypes.Small.{u} K := by
  intro m
  let get : (Σ z : K.N, m.unop ⟶ ⦋z.dim⦌) → K.obj m :=
    fun z => K.map z.2.op z.1.simplex
  apply small_of_surjective (f := get)
  intro x
  obtain ⟨n,a,_,y,e⟩ := K.exists_nonDegenerate (n := m.unop.len) x
  exact ⟨⟨SSet.N.mk _ y.property,a⟩,e.symm⟩

def lower (K : SSet.{v}) [FunctorToTypes.Small.{u} K] :
    Change K (FunctorToTypes.shrink.{u} K) where
  atLevel m := equivShrink.{u} (K.obj m)
  natural := by
    intro n m i z
    change _ = equivShrink.{u} _ (K.map i ((equivShrink.{u} _).symm _))
    rw [Equiv.symm_apply_apply]

lemma matchedPost {X Y : SSet.{u}} {X' Y' : SSet.{v}}
    {a : Change X X'} {b : Change Y Y'} {p : X ⟶ Y} {q : X' ⟶ Y'}
    (h : Matched a b p q) :
    Matched ((delta ⦋1⦌).exp a) ((delta ⦋1⦌).exp b) (act p) (act q) := by
  have m := ((matId ((delta ⦋1⦌).exp a)).uncurry.comp h).curry
  rwa [← uncurry_natural_right, ← uncurry_natural_right,
    curry_uncurry, curry_uncurry, Category.id_comp, Category.id_comp] at m

theorem raisedEvaluation {B : SSet.{u+1}} (hB : Small.{u} B.N)
    {J : SSet.{max (u+1) v}} (hJ : Small.{u} J.N)
    (f : J ⟶ raise.{u+1,v}.obj (presheaves B))
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) (b : Vertex B.op) :
    let q := raise.{u+1,v}.map (Diagram.evaluate Spaces.{u} b)
    ∃ d : Vertex (Mot.cocones (f ≫ q)), Diagram.imageCocone q f c d ∧ IsColimit _ d := by
  intro q
  have hs := levels hJ
  let a := lower.{u} J
  let r : Change J (raise.{u,u+1}.obj (FunctorToTypes.shrink.{u} J)) :=
    { atLevel := fun n => (a.atLevel n).trans Equiv.ulift.symm
      natural := fun i z => congrArg ULift.up (a.natural i z) }
  have hj := r.smallN hs
  have hb : Small.{u} B.op.N := by
    let idOp : Change B.op B.op := ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩
    apply idOp.smallN
    intro n
    exact smallLevels hB n
  let s := (up.{u+1,v} (presheaves B)).symm
  let t := (up.{u+1,v} Spaces.{u}).symm
  let ev := Diagram.evaluate Spaces.{u} b
  let g := move r s f
  have m : Matched r s f g := matchMove _ _ _
  have mq : Matched s t q ev := (matUp ev).symm
  obtain ⟨d,hd,hc'⟩ := ((MotMapping.pointwise B.op hb).2.2 _ hj g).2 _ |>.mp
    (Change.colimit m hc) b
  let l := m.comp mq
  obtain ⟨e,he⟩ := ((coco l).atLevel _).surjective d
  subst d
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · apply (t.atLevel _).injective
    exact hd.1.trans (mq _ _).symm
  · have hl := l.legs e
    rw [legsImage hd] at hl
    have eq := hl.symm.unique ((m.legs c).comp (matchedPost mq)).symm
    rw [← legsName _ e,eq,turnPost,← namedPost,legsName]
  · intro z
    let w := (coco l).maps e z
    exact w.symm.contract (hc' ((coco l).atLevel _ z))


section Fibers
variable {A B C J T : SSet.{u}}

lemma sectionAnodyne (s : A ⟶ B) (p : B ⟶ A) (hs : s ≫ p = 𝟙 _)
    (ht : Mot.Kan.Trivial p) : anodyneExtensions s := by
  have : Mono s := mono_of_mono_fac hs
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) s ∂Δ[1].ι
  have : HomotopicalAlgebra.Fibration p := trivialFib p ht
  let q := Functor.PullbackObjObj.ofHasPullback internalHom s p
  have : HasLiftingProperty t.ι p := by
    rw [internalHomAdjunction₂.hasLiftingProperty_iff _ q]
    exact (MotKan.boundary _).mpr ((MotKan.restriction s p q).2 (.inr ht)) 1
  obtain ⟨H,h,k,e,_⟩ := relativePath s p t (𝟙 _) (p ≫ s) s (fst _ _ ≫ p)
    (by simp) (by rw [← Category.assoc,hs,Category.id_comp])
    (by simp) (by simp [hs]) (by rfl)
  intro E S r hr
  have : HomotopicalAlgebra.Fibration r := (HomotopicalAlgebra.fibration_iff _).mpr hr
  constructor
  intro a b sq
  let D := Subcomplex.range s
  let g := asIso (Subcomplex.toRange s)
  have eq : D.ι ≫ p ≫ s = D.ι := by
    apply (cancel_epi g.hom).mp
    change s ≫ p ≫ s = s
    rw [← Category.assoc,hs,Category.id_comp]
  have rel : (D.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ D.ι := by
    apply (cancel_epi (g.hom ▷ Δ[1])).mp
    rw [← Category.assoc,← comp_whiskerRight]
    exact e
  obtain ⟨L,_,l,w⟩ := MotKan.prism D r 1 (p ≫ a) (fst _ _ ≫ D.ι ≫ p ≫ a)
    (H ≫ b) (by change _ = ι₁ ≫ H ≫ b; rw [Category.assoc,sq.w,← Category.assoc ι₁,k,Category.assoc])
    (by rw [Category.assoc,Category.assoc,Category.assoc,sq.w,← Category.assoc p,← Category.assoc D.ι,eq,
          ← Category.assoc (D.ι ▷ _),rel,Category.assoc]) rfl
  have l' : (s ▷ _) ≫ L = fst _ _ ≫ a := by
    change ((g.hom ≫ D.ι) ▷ _) ≫ L = _
    rw [comp_whiskerRight,Category.assoc,l]
    change fst _ _ ≫ s ≫ p ≫ a = _
    rw [← Category.assoc s,hs,Category.id_comp]
  exact ⟨⟨ι₀ ≫ L,by rw [← ι₀_comp_assoc,l',ι₀_fst_assoc],
    by rw [Category.assoc,w,← Category.assoc,h,Category.id_comp]⟩⟩

lemma firstCorner (z : T ⟶ Tri C) :
    (z ≫ edgeRestriction C 2) ≫ src C = z ≫ evalAt C 2 0 := by
  rw [← end_uncurry,edgeRestriction,uncurry_pre_app,← Category.assoc]
  have h : z ≫ evalAt C 2 0 = (λ_ _).inv ≫ (atVertex 2 0 ▷ T) ≫ uncurry z := by
    have w := uncurry_natural_left z (𝟙 (Tri C))
    rw [Category.comp_id] at w
    rw [w,evalAt]
    rfl
  rw [h]
  rfl

variable (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))

abbrev idx : triangles x f c ⟶ J := first _ _
abbrev triMap : triangles x f c ⟶ Tri C := second _ _

lemma triConditions (z : T ⟶ triangles x f c) :
    (z ≫ triMap x f c) ≫ evalAt C 2 0 = SSet.const x ∧
    (z ≫ triMap x f c) ≫ edgeRestriction C 0 = (z ≫ idx x f c) ≫ Mot.legs _ c := by
  have w : (z ≫ triMap x f c) ≫ lift (evalAt C 2 0) (edgeRestriction C 0) =
      (z ≫ idx x f c) ≫ lift (SSet.const x) (Mot.legs f c) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro t
    exact (z.app n t).property.symm
  have a := congrArg (· ≫ fst _ _) w
  have b := congrArg (· ≫ snd _ _) w
  rw [Category.assoc _ (lift _ _),lift_fst,Category.assoc _ (lift _ _),lift_fst,comp_const] at a
  rw [Category.assoc _ (lift _ _),lift_snd,Category.assoc _ (lift _ _),lift_snd] at b
  exact ⟨a,b⟩

def makeTri (j : T ⟶ J) (z : T ⟶ Tri C)
    (h : (z ≫ edgeRestriction C 2) ≫ src C = SSet.const x)
    (k : z ≫ edgeRestriction C 0 = j ≫ Mot.legs f c) : T ⟶ triangles x f c :=
  pairOver j z (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,comp_const,Category.assoc,lift_fst,← firstCorner,h]
    · rw [Category.assoc,lift_snd,Category.assoc,lift_snd,k])

variable (hc : Mot.legs f c ≫ src C = f)
include hc

def incoming (hc : Mot.legs f c ≫ src C = f) : triangles x f c ⟶ paths (SSet.const x) f :=
  pack (idx x f c) (triMap x f c ≫ edgeRestriction C 2)
    (by rw [firstCorner,comp_const]; exact (triConditions x f c (𝟙 _)).1)
    (by
      have h : triMap x f c ≫ edgeRestriction C 0 = idx x f c ≫ Mot.legs f c :=
        (triConditions x f c (𝟙 _)).2
      rw [(faceEnds _).2.2,h,Category.assoc,hc])

lemma incomingTrivial [C.Quasicategory] : Mot.Kan.Trivial (incoming x f c hc) := by
  intro U V i hi
  have : Mono i := hi
  constructor
  intro a b sq
  let j := b ≫ base (SSet.const x) f
  let e := b ≫ leg (SSet.const x) f
  have hj : a ≫ idx x f c = i ≫ j := congrArg (· ≫ base (SSet.const x) f) sq.w
  have he : (a ≫ triMap x f c) ≫ edgeRestriction C 2 = i ≫ e :=
    congrArg (· ≫ leg (SSet.const x) f) sq.w
  obtain ⟨z,l,r,w⟩ := liftSpine i e (j ≫ Mot.legs f c) (a ≫ triMap x f c)
    (by rw [Category.assoc j,hc]; exact (endsOf b).2) he
    (by rw [(triConditions _ _ _ a).2,hj,Category.assoc])
  let d := makeTri x f c j z (by rw [l]; exact (endsOf b).1.trans (comp_const _ _)) r
  refine ⟨⟨d,over_ext hj.symm w,over_ext ?_ ?_⟩⟩
  · rfl
  · exact l

theorem chosenComposite [C.Quasicategory] (hp : PreservesAt x f c)
    (q : paths (SSet.const x) f ⟶ mappingSpace x c.val.1)
    (z : paths (SSet.const x) f ⟶ Tri C)
    (l : z ≫ edgeRestriction C 2 = leg (SSet.const x) f)
    (r : z ≫ edgeRestriction C 0 = base (SSet.const x) f ≫ Mot.legs _ c)
    (m : z ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _) :
    WeakEquivalence q := by
  let s := makeTri x f c (base _ _) z (by
    rw [l]
    exact (endsOf (𝟙 (paths (SSet.const x) f))).1.trans (comp_const _ _)) r
  have hs : s ≫ incoming x f c hc = 𝟙 _ := over_ext rfl l
  have ha := sectionAnodyne _ _ hs (incomingTrivial _ _ _ hc)
  obtain ⟨p,hp,h⟩ := hp
  have eq : q = s ≫ p := by
    apply over_ext
    · exact Subsingleton.elim _ _
    · change q ≫ forgetEndpoints _ _ = (s ≫ p) ≫ forgetEndpoints _ _
      rw [Category.assoc,hp,← m]
      rfl
  obtain ⟨X,Y,i,j,g,hi,hj,w,b,d⟩ := h
  exact ⟨X,Y,s ≫ i,j,g,anodyneExtensions.comp_mem _ _ ha hi,hj,
    by rw [Category.assoc,w,eq]; rfl,b,d⟩
end Fibers

theorem componentWeak {A C J : SSet.{u}} [C.Quasicategory]
    {i : A ⟶ C} {f : J ⟶ C} {c : Vertex (Mot.cocones f)}
    (D : ComparisonData i f c) (a : Vertex A)
    (h : PreservesAt (i.app _ a) f c) : WeakEquivalence (D.component a) := by
  obtain ⟨t,l,r,m⟩ := D.componentTriangles a
  exact chosenComposite _ f c (legEnds f c).1 h _ t l r m

section Tests
open GeoVolumeTwo.MotMappingCopowers
variable {A B C K : SSet.{u}}

abbrev Classes (A K : SSet.{u}) := Quot (@Step A K)

def pull (f : A ⟶ B) (K : SSet.{u}) : Classes B K → Classes A K :=
  Quot.map (f ≫ ·) (by
    rintro a b ⟨H,h,k⟩
    exact ⟨(f ▷ _) ≫ H,by rw [ι₀_comp_assoc,h],by rw [ι₁_comp_assoc,k]⟩)

lemma pullComp (f : A ⟶ B) (g : B ⟶ C) :
    pull (f ≫ g) K = pull f K ∘ pull g K := by
  funext a
  induction a using Quot.inductionOn with
  | _ b => exact congrArg (Quot.mk _) (Category.assoc f g b)

lemma pullAnodyne [K.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i) :
    Function.Bijective (pull i K) := by
  choose extn he using fun a : A ⟶ K => extendKan i hi a
  have extendStep (a b : B ⟶ K) (h : Step (i ≫ a) (i ≫ b)) : Step a b := by
    obtain ⟨H,l,r⟩ := h
    obtain ⟨q,_,u,v⟩ := pathExtension i hi a b (curry ((β_ _ _).hom ≫ H))
      (by rw [uncurry_curry]; exact l) (by rw [uncurry_curry]; exact r)
    exact ⟨(β_ _ _).hom ≫ uncurry q,u,v⟩
  let inv : Classes A K → Classes B K := Quot.map extn (by
    intro a b h
    apply extendStep
    rwa [he,he])
  refine Function.bijective_iff_has_inverse.mpr ⟨inv,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ a =>
      apply Quot.sound
      apply extendStep
      rw [he]
      exact ⟨fst _ _ ≫ i ≫ a,by rw [ι₀_fst_assoc],by rw [ι₁_fst_assoc]⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (he a)

lemma pullKan [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (h : WeakEquivalence f) :
    Function.Bijective (pull f K) := by
  obtain ⟨r,l,k⟩ := inverse f h
  refine Function.bijective_iff_has_inverse.mpr ⟨pull r K,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ a =>
      apply Quot.eq.mpr
      change Rel (r ≫ f ≫ a) a
      simpa only [Category.id_comp,Category.assoc] using
        (post (Relation.EqvGen.symm _ _ (.rel _ _ l)) a)
  · intro z
    induction z using Quot.inductionOn with
    | _ a =>
      apply Quot.eq.mpr
      change Rel (f ≫ r ≫ a) a
      simpa only [Category.id_comp,Category.assoc] using
        (post (Relation.EqvGen.symm _ _ (.rel _ _ k)) a)

def Tests (f : A ⟶ B) : Prop :=
  ∀ (K : SSet.{u}) [K.KanComplex], Function.Bijective (pull f K)

lemma testsWeak (f : A ⟶ B) : Tests f ↔ WeakEquivalence f := by
  constructor
  · intro h
    obtain ⟨R,η,hR⟩ := MotKan.replacement.{u}
    have := (hR A).2.1
    have := (hR B).2.1
    have t : Tests (R.map f) := by
      intro K _
      rw [← Function.Bijective.of_comp_iff' (pullAnodyne _ (hR A).1),
        ← pullComp,← η.naturality,pullComp]
      exact (h K).comp (pullAnodyne _ (hR B).1)
    obtain ⟨z,hz⟩ := (t (R.obj A)).2 (Quot.mk _ (𝟙 _))
    induction z using Quot.inductionOn with
    | _ r =>
      have l : Rel (R.map f ≫ r) (𝟙 _) := Quot.eqvGen_exact hz
      have k : Rel (r ≫ R.map f) (𝟙 _) := by
        apply Quot.eq.mp
        apply (t (R.obj B)).1
        apply Quot.eq.mpr
        simpa only [Category.assoc,Category.id_comp,Category.comp_id] using post l (R.map f)
      have w := (weakIso _).mp (isoOfInverse _ _ l k)
      exact ⟨⟨_,(hR A).2.1⟩,⟨_,(hR B).2.1⟩,η.app A,η.app B,R.map f,
        (hR A).1,(hR B).1,(η.naturality f).symm,w.1,w.2⟩
  · rintro ⟨X,Y,i,j,g,hi,hj,w,b,d⟩ K _
    have := X.property
    have := Y.property
    rw [← Function.Bijective.of_comp_iff _ (pullAnodyne (K := K) j hj),← pullComp,← w,pullComp]
    exact (pullAnodyne _ hi).comp (pullKan g ((weakIso _).mpr ⟨b,d⟩))

lemma Tests.comp {f : A ⟶ B} {g : B ⟶ C} (hf : Tests f) (hg : Tests g) :
    Tests (f ≫ g) := by
  intro K _
  rw [pullComp]
  exact (hf K).comp (hg K)

lemma Tests.cancel {f : A ⟶ B} {g : B ⟶ C} (hg : Tests g) (h : Tests (f ≫ g)) :
    Tests f := by
  intro K _
  rw [← Function.Bijective.of_comp_iff _ (hg K),← pullComp]
  exact h K

lemma testsTrivial {f : A ⟶ B} (h : Mot.Kan.Trivial f) : Tests f := by
  have : HasLiftingProperty (Limits.initial.to B) f :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let s : CommSq (Limits.initial.to _) (Limits.initial.to B) f (𝟙 B) := ⟨by simp⟩
  intro K _
  rw [← Function.Bijective.of_comp_iff' (pullAnodyne (K := K) _ (sectionAnodyne _ f s.fac_right h)),
    ← pullComp,s.fac_right]
  have e : pull (𝟙 B) K = id := by
    funext z
    induction z using Quot.inductionOn with
    | _ p => exact congrArg (Quot.mk _) (Category.id_comp p)
  rw [e]
  exact Function.bijective_id
end Tests

section Transfer
variable {C S J : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))

def diagonalMap : triangles x f c ⟶ mappingSpace x c.val.1 :=
  restrictTo (compositeEdge x f c)
    (by
      change (triMap x f c ≫ edgeRestriction C 1) ≫ src C = _
      rw [(faceEnds _).1,firstCorner]
      exact (triConditions _ _ _ (𝟙 _)).1)
    (by
      have h : triMap x f c ≫ edgeRestriction C 0 = idx x f c ≫ Mot.legs f c :=
        (triConditions _ _ _ (𝟙 _)).2
      change (triMap x f c ≫ edgeRestriction C 1) ≫ tgt C = _
      rw [(faceEnds _).2.1,h,Category.assoc,(legEnds f c).2,comp_const])

variable {x f c} (q : C ⟶ S) (y : Vertex S) (η : Vertex (Arr S))

/-- Coherent evaluation of incoming arrows by precomposition with a universal element. -/
structure EvaluationData (x : Vertex C) (f : J ⟶ C) where
  total : Evaluated x f ⟶ Evaluated y (f ≫ q)
  over : total ≫ base _ _ = base _ _
  triangles : Evaluated x f ⟶ Tri S
  left : triangles ≫ edgeRestriction S 2 = SSet.const η
  right : triangles ≫ edgeRestriction S 0 = leg _ _ ≫ act q
  diag : triangles ≫ edgeRestriction S 1 = total ≫ leg _ _

theorem evaluationData [S.Quasicategory] (x : Vertex C) (f : J ⟶ C)
    (hs : (src S).app _ η = y) (ht : (tgt S).app _ η = q.app _ x) :
    Nonempty (EvaluationData q y η x f) := by
  let a := leg (SSet.const x) f
  have h : a ≫ src C = SSet.const x :=
    (endsOf (𝟙 (Evaluated x f))).1.trans (comp_const _ _)
  have k : a ≫ tgt C = base (SSet.const x) f ≫ f := (endsOf (𝟙 (Evaluated x f))).2
  obtain ⟨z,l,r⟩ := Comparison.compose (SSet.const η) (a ≫ act q) (by
    rw [const_comp,ht,src,ev,show evalAt C 1 0 = src C from rfl,h,const_comp])
  have s : (z ≫ edgeRestriction S 1) ≫ src S = base (SSet.const x) f ≫ SSet.const y := by
    rw [(faceEnds z).1,l,const_comp,hs,comp_const]
  have t : (z ≫ edgeRestriction S 1) ≫ tgt S = base (SSet.const x) f ≫ f ≫ q := by
    rw [(faceEnds z).2.1,r,tgt,ev,show evalAt C 1 1 = tgt C from rfl,k,Category.assoc]
  exact ⟨⟨pack _ _ s t,rfl,z,l,r,rfl⟩⟩

theorem transfer [C.Quasicategory] [S.Quasicategory]
    (D : EvaluationData q y η x f) (hD : WeakEquivalence D.total)
    (e : mappingSpace x c.val.1 ⟶ mappingSpace y (q.app _ c.val.1))
    (t : mappingSpace x c.val.1 ⟶ Tri S)
    (he : WeakEquivalence e) (l : t ≫ edgeRestriction S 2 = SSet.const η)
    (r : t ≫ edgeRestriction S 0 = forgetEndpoints _ _ ≫ act q)
    (m : t ≫ edgeRestriction S 1 = e ≫ forgetEndpoints _ _)
    (d : Vertex (Mot.cocones (f ≫ q))) (hd : Diagram.imageCocone q f c d)
    (hp : PreservesAt y (f ≫ q) d) : PreservesAt x f c := by
  let a := incoming x f c (legEnds f c).1
  let b := diagonalMap x f c
  obtain ⟨z,zl,zr,zm⟩ := paste (triMap x f c ≫ (ihom Δ[2]).map q)
    (b ≫ t) (a ≫ D.triangles)
    (by rw [postFace,Category.assoc b,r]; rfl)
    (by rw [postFace,Category.assoc a,D.right]; rfl)
    (by rw [Category.assoc,l,comp_const,Category.assoc,D.left,comp_const])
  rw [Category.assoc,D.diag,← Category.assoc] at zl
  have h : triMap x f c ≫ edgeRestriction C 0 = idx x f c ≫ Mot.legs f c :=
    (triConditions _ _ _ (𝟙 _)).2
  have left : (z ≫ edgeRestriction S 2) ≫ src S = SSet.const y := by
    rw [zl]
    exact (endsOf (a ≫ D.total)).1.trans (comp_const _ _)
  have right : z ≫ edgeRestriction S 0 = idx x f c ≫ Mot.legs _ d := by
    rw [zr,postFace,h,Category.assoc,legsImage hd]
  let j := makeTri y _ d (idx x f c) z left right
  have hj : Tests j := by
    apply Tests.cancel (g := incoming y _ d (legEnds _ d).1)
      (testsTrivial (incomingTrivial _ _ _ _))
    have w : j ≫ incoming y _ d (legEnds _ d).1 = a ≫ D.total := by
      apply over_ext
      · change idx x f c = (a ≫ D.total) ≫ base _ _
        rw [Category.assoc,D.over]; rfl
      · exact zl
    rw [w]
    exact (testsTrivial (incomingTrivial _ _ _ _)).comp ((testsWeak _).mpr hD)
  unfold PreservesAt at hp
  rw [show apex (f ≫ q) d = q.app _ c.val.1 from hd.1] at hp
  obtain ⟨p,hp,wp⟩ := hp
  have wb : Tests b := by
    apply Tests.cancel ((testsWeak _).mpr he)
    have ht := hj.comp ((testsWeak _).mpr wp)

    have aux : ∀ (p' : triangles y (f ≫ q) d ⟶ mappingSpace y (q.app _ c.val.1)),
        p' ≫ forgetEndpoints _ _ = compositeEdge y _ d → Tests (j ≫ p') → Tests (b ≫ e) := by
      intro p' h' htest
      have w' : b ≫ e = j ≫ p' := by
        apply mapExt
        rw [Category.assoc j,h']
        rw [Category.assoc,m] at zm
        exact zm.symm
      rwa [w']
    exact aux p hp ht
  exact ⟨b,rfl,(testsWeak _).mp wb⟩


def UniversalElement (x : Vertex C) : Prop :=
  ∀ X : Vertex C, ∃ (e : mappingSpace x X ⟶ mappingSpace y (q.app _ X))
    (t : mappingSpace x X ⟶ Tri S),
    WeakEquivalence e ∧ t ≫ edgeRestriction S 2 = SSet.const η ∧
    t ≫ edgeRestriction S 0 = forgetEndpoints _ _ ≫ act q ∧
    t ≫ edgeRestriction S 1 = e ≫ forgetEndpoints _ _

lemma universalEnds (h : UniversalElement q y η x) :
    (src S).app _ η = y ∧ (tgt S).app _ η = q.app _ x := by
  obtain ⟨e,t,_,l,r,m⟩ := h x
  let a : (𝟙_ SSet) ⟶ mappingSpace x x := restrictTo (Border.still (SSet.const x))
    (Border.stillEnd _ 0) (Border.stillEnd _ 1)
  have s := (faceEnds t).1
  rw [l,m,(MappingUniversal.mem e).1,const_comp] at s
  have k := (faceEnds t).2.2
  have j := (MappingUniversal.mem (𝟙 (mappingSpace x x))).1
  rw [Category.id_comp] at j
  rw [l,r,const_comp,src,ev,show evalAt C 1 0 = src C from rfl,j,const_comp] at k
  have inj : Function.Injective (SSet.const (X := mappingSpace x x) (Y := S)) := by
    intro i j eq
    have u := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) (a.app _ PUnit.unit)
    have id0 : (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 _ := by apply Quiver.Hom.unop_inj; ext : 2; funext i; exact Subsingleton.elim (α := Fin 1) _ _
    change S.map (⦋0⦌.const ⦋0⦌ 0).op i = S.map (⦋0⦌.const ⦋0⦌ 0).op j at u
    rw [id0,S.map_id] at u
    exact u
  exact ⟨inj s.symm,inj k⟩

def atIndex (x : Vertex C) (f : J ⟶ C) (k : Vertex J) :
    mappingSpace x (f.app _ k) ⟶ Evaluated x f :=
  pack (SSet.const k) (forgetEndpoints _ _)
    (by rw [comp_const]; exact (MappingUniversal.mem (𝟙 (mappingSpace x (f.app _ k)))).1)
    (by rw [const_comp]; exact (MappingUniversal.mem (𝟙 (mappingSpace x (f.app _ k)))).2)

theorem evaluationFibers [C.Quasicategory] [S.Quasicategory] (h : UniversalElement q y η x)
    (D : EvaluationData q y η x f) (k : Vertex J) :
    ∃ e : mappingSpace x (f.app _ k) ⟶ mappingSpace y ((f ≫ q).app _ k),
      e ≫ atIndex y (f ≫ q) k = atIndex x f k ≫ D.total ∧ WeakEquivalence e := by
  let a := atIndex x f k
  let b := a ≫ D.total
  have w : b ≫ base _ _ = SSet.const k := by
    unfold b
    rw [Category.assoc,D.over]; rfl
  let e := restrictTo (b ≫ leg _ _)
    ((endsOf b).1.trans (comp_const _ _))
    ((endsOf b).2.trans (by rw [w,const_comp] : _ = SSet.const ((f ≫ q).app _ k)))
  refine ⟨e,over_ext w.symm rfl,?_⟩
  obtain ⟨p,t,hp,l,r,m⟩ := h (f.app _ k)
  have := mappingKan x (f.app _ k)
  apply Transport.comparisonWeak hp t (a ≫ D.triangles) m
  · rw [Category.assoc,D.diag]; rfl
  · rw [l,Category.assoc,D.left,comp_const]
  · rw [r,Category.assoc a,D.right]; rfl

end Transfer

section ChangeUniverse
open GeoVolumeTwo.MotMappingCopowers
variable {X Y : SSet.{u}} {X' Y' : SSet.{v}}
    {a : Change X X'} {b : Change Y Y'} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

lemma stepMatched (hf : Matched a b f f') (hg : Matched a b g g')
    (h : Step f g) : Step f' g' := by
  obtain ⟨H,l,r⟩ := h
  have m := matchMove (a.prod (delta ⦋1⦌)) b H
  have i : Matched a (a.prod (delta ⦋1⦌)) ι₀ ι₀ := fun _ _ => Prod.ext rfl rfl
  have j : Matched a (a.prod (delta ⦋1⦌)) ι₁ ι₁ := fun _ _ => Prod.ext rfl rfl
  have ml := i.comp m
  have mr := j.comp m
  rw [l] at ml
  rw [r] at mr
  exact ⟨_,ml.unique hf,mr.unique hg⟩

lemma weakMatched [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    (hf : Matched a b f f') (h : WeakEquivalence f) : WeakEquivalence f' := by
  obtain ⟨r,l,k⟩ := inverse f h
  have m := matchMove b a r
  apply isoOfInverse _ (move b a r)
  · exact .symm _ _ (.rel _ _ (stepMatched (matId a) (hf.comp m) k))
  · exact .symm _ _ (.rel _ _ (stepMatched (matId b) (m.comp hf) l))

lemma matchedFace (b : Change Y Y') (i : Fin 3) :
    Matched ((delta ⦋2⦌).exp b) ((delta ⦋1⦌).exp b)
      (edgeRestriction Y i) (edgeRestriction Y' i) := by
  have h : Matched ((delta ⦋1⦌).prod ((delta ⦋2⦌).exp b)) b
      (uncurry (edgeRestriction Y i)) (uncurry (edgeRestriction Y' i)) := by
    rw [edgeRestriction,edgeRestriction,← Category.id_comp ((MonoidalClosed.pre _).app Y),
        ← Category.id_comp ((MonoidalClosed.pre _).app Y'),uncurry_pre_app,uncurry_pre_app]
    exact Matched.comp (fun _ _ => Prod.ext rfl rfl) (matId ((delta ⦋2⦌).exp b)).uncurry
  have t := h.curry
  rwa [curry_uncurry,curry_uncurry] at t

theorem universalMatched [X.Quasicategory] [Y.Quasicategory] [X'.Quasicategory] [Y'.Quasicategory]
    (hf : Matched a b f f') {x : Vertex X} {y : Vertex Y} {η : Vertex (Arr Y)}
    (h : UniversalElement f y η x) :
    UniversalElement f' (b.atLevel _ y) (((delta ⦋1⦌).exp b).atLevel _ η) (a.atLevel _ x) := by
  intro z
  obtain ⟨z,rfl⟩ := (a.atLevel _).surjective z
  obtain ⟨e,t,he,l,r,m⟩ := h z
  rw [← hf _ z]
  let M := a.maps x z
  let N := b.maps y (f.app _ z)
  let T := (delta ⦋2⦌).exp b
  have u := matchMove M N e
  have v := matchMove M T t
  have := mappingKan x z
  have := mappingKan y (f.app _ z)
  have := mappingKan (a.atLevel _ x) (a.atLevel _ z)
  have := mappingKan (b.atLevel _ y) (b.atLevel _ (f.app _ z))
  refine ⟨_,move M T t,weakMatched u he,?_,?_,?_⟩
  · have w := v.comp (matchedFace b 2)
    rw [l] at w
    exact w.unique (matConst _ _ _)
  · have w := v.comp (matchedFace b 0)
    rw [r] at w
    exact w.unique (Matched.comp (fun _ _ => rfl) (matchedPost hf))
  · have w := v.comp (matchedFace b 1)
    rw [m] at w
    exact w.unique (u.comp (fun _ _ => rfl))

end ChangeUniverse

theorem raisedUniversal {B : SSet.{u+1}} (j : B ⟶ presheaves B) (hj : represents j)
    (a : Vertex (raise.{u+1,v}.obj (fullImage j : SSet))) :
    ∃ (b : Vertex B.op) (pt : Vertex Spaces.{u}),
      Diagram.objectSpace pt = 𝟙_ SSet ∧
      ∃ η, UniversalElement (raise.{u+1,v}.map (Diagram.evaluate Spaces.{u} b))
        ((up.{u+1,v} Spaces.{u}).atLevel _ pt) η ((inclusion.{u,v} j).app _ a) := by
  obtain ⟨pt,hpt,s,_,_,_,h⟩ := hj
  obtain ⟨a,rfl⟩ := ((up.{u+1,v} (fullImage j : SSet)).atLevel _).surjective a
  have ha : a.val ∈ Set.range (j.app (op ⦋0⦌)) := by
    have w := a.property (𝟙 _)
    rw [CategoryTheory.Functor.map_id] at w
    exact w
  obtain ⟨b,hb⟩ := ha
  let ev := Diagram.evaluate Spaces.{u} (SSet.opObjEquiv.symm b)
  have he : UniversalElement ev pt (s 0 (B.σ 0 b)) (j.app _ b) := by
    intro X
    obtain ⟨e,t,r,he,_,_,l,k,m⟩ := h b X
    exact ⟨e,t,he,l,k,m⟩
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := (up.{u+1,v} (presheaves B)).quasi
  have := (up.{u+1,v} Spaces.{u}).quasi
  rw [hb] at he
  exact ⟨_,pt,hpt,_,universalMatched (matUp.{u+1,v} ev) he⟩


/-- Fiberwise detection for the total spaces of two families of incoming arrows. -/
def TotalComparison : Prop :=
  ∀ {C S J : SSet.{u}} [C.Quasicategory] [S.Quasicategory]
    (x : Vertex C) (y : Vertex S) (f : J ⟶ C) (g : J ⟶ S)
    (r : Evaluated x f ⟶ Evaluated y g), r ≫ base _ _ = base _ _ →
    (∀ k : Vertex J, ∃ e : mappingSpace x (f.app _ k) ⟶ mappingSpace y (g.app _ k),
      e ≫ atIndex y g k = atIndex x f k ≫ r ∧ WeakEquivalence e) →
    WeakEquivalence r

/-- The point of Spaces computes the homotopy type of a total left fibration. -/
def PointPreservation : Prop :=
  ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
    ∀ (J : SSet.{max (u+1) v}), Small.{u} J.N →
    ∀ (g : J ⟶ raise.{u+1,v}.obj Spaces.{u}) (d : Vertex (Mot.cocones g)),
      IsColimit g d → PreservesAt ((up.{u+1,v} Spaces.{u}).atLevel _ pt) g d

theorem preservesRepresentable (total : TotalComparison.{max (u+1) v})
    (point : PointPreservation.{u,v}) {B : SSet.{u+1}} (hB : Small.{u} B.N)
    (j : B ⟶ presheaves B) (hj : represents j)
    {J : SSet.{max (u+1) v}} (hJ : Small.{u} J.N)
    (f : J ⟶ raise.{u+1,v}.obj (presheaves B))
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c)
    (a : Vertex (raise.{u+1,v}.obj (fullImage j : SSet))) :
    PreservesAt ((inclusion.{u,v} j).app _ a) f c := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := (up.{u+1,v} (presheaves B)).quasi
  have := (up.{u+1,v} Spaces.{u}).quasi
  obtain ⟨b,pt,hpt,η,h⟩ := raisedUniversal j hj a
  obtain ⟨s,t⟩ := universalEnds _ _ _ h
  obtain ⟨D⟩ := evaluationData _ _ _ _ f s t
  have w := total _ _ _ _ D.total D.over (evaluationFibers _ _ _ h D)
  obtain ⟨e,z,he,l,r,m⟩ := h c.val.1
  obtain ⟨d,hd,hd'⟩ := raisedEvaluation hB hJ f c hc b
  exact transfer _ _ _ D w e z he l r m d hd (point pt hpt J hJ _ d hd')

/-- Descent over the object coordinate, tested only on transformations into constants. -/
def ObjectDescent : Prop :=
  ∀ {A C E J : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (i : A ⟶ C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))
    (D : ComparisonData i f c), (∀ a, WeakEquivalence (D.component a)) →
    ∀ g : A ⟶ E, RestrictionTest D.restrict (objects i c.val.1 ≫ g)

section Simplex
open Contraction Border
variable {C S : SSet.{u}} {n : ℕ}

lemma atIndexMono {J : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (k : Vertex J) :
    Mono (atIndex x f k) := by
  constructor
  intro T a b h
  exact mapExt (congrArg (· ≫ leg (SSet.const x) f) h)

abbrev last (n : ℕ) : Vertex (Δ[n] : SSet.{u}) := stdSimplex.obj₀Equiv.symm (Fin.last n)

/-- Over a simplex the inclusion of the last fiber has a homotopy inverse.
The spine is lifted relative to that fiber to make the retraction strict. -/
theorem lastTests [C.Quasicategory] (x : Vertex C) (f : Δ[n] ⟶ C) :
    Tests (atIndex x f (last n)) := by
  let U := Evaluated x f
  let F := atIndex x f (last n)
  let p := base (SSet.const x) f
  let a := leg (SSet.const x) f
  let b := p ≫ curry (MappingUniversal.expand n)
  have : Mono F := atIndexMono _ _ _
  have asrc : a ≫ src C = SSet.const x := (endsOf (𝟙 U)).1.trans (comp_const _ _)
  have atgt : a ≫ tgt C = p ≫ f := (endsOf (𝟙 U)).2
  have bs : b ≫ src _ = p := by
    unfold b
    rw [Category.assoc,src,← end_uncurry,uncurry_curry]
    ext m y; apply stdSimplex.ext; intro; rfl
  have bt : b ≫ tgt _ = SSet.const (last n) := by
    unfold b
    rw [Category.assoc,tgt,← end_uncurry,uncurry_curry]; rfl
  have bf : F ≫ b ≫ act f = SSet.const (frozen Δ[1] (f.app _ (last n))) := by
    have h : F ≫ b = SSet.const (frozen Δ[1] (last n)) := by
      apply uncurry_injective
      unfold b
      rw [← Category.assoc,uncurry_natural_left,uncurry_curry,frozenEq]
      ext m y
      apply stdSimplex.ext
      intro k
      change (if stdSimplex.asOrderHom y.1 k = 0 then Fin.last n else Fin.last n) = Fin.last n
      split <;> rfl
    rw [← Category.assoc,h,const_comp,frozenAct]
  obtain ⟨t,tl,tr,tf⟩ := liftSpine F a (b ≫ act f) (deg 1 (F ≫ a))
    (by rw [atgt,src,ev,show b ≫ evalAt _ 1 0 = _ from bs])
    (degId 1 _ _ (.inr rfl))
    (by rw [bf]; apply deg1; rw [Category.assoc,atgt,← Category.assoc]; exact const_comp _ _)
  let e := t ≫ edgeRestriction C 1
  have es : e ≫ src C = SSet.const x := by unfold e; rw [(faceEnds t).1,tl,asrc]
  have et : e ≫ tgt C = SSet.const (f.app _ (last n)) := by
    unfold e
    rw [(faceEnds t).2.1,tr,tgt,ev,show b ≫ evalAt _ 1 1 = _ from bt,const_comp]
  let r := restrictTo e es et
  have fr : F ≫ r = 𝟙 _ := by
    apply mapExt
    change F ≫ t ≫ edgeRestriction _ 1 = forgetEndpoints _ _
    rw [← Category.assoc,tf,degId 1 _ 1 (.inl rfl)]
    rfl
  obtain ⟨w,w₀,w₁⟩ := Square.glue t (deg 0 e) (degId 0 e 1 (.inr rfl)).symm
  obtain ⟨H,hb,hl⟩ := bundle (f := SSet.const x) (g := f) b w
    (by rw [← Square.left,w₁,deg0 _ _ es,constantArrow])
    (by rw [← Square.right,w₀,tr])
  have h₀ : H ≫ src U = 𝟙 _ := by
    apply over_ext
    · change (H ≫ src U) ≫ p = p
      rw [src,← ev,hb]; exact bs
    · change (H ≫ src U) ≫ a = a
      rw [src,← ev,hl,← Square.bottom,w₀,tl]
  have h₁ : H ≫ tgt U = r ≫ F := by
    apply over_ext
    · change (H ≫ tgt U) ≫ p = r ≫ SSet.const (last n)
      rw [tgt,← ev,hb,comp_const]; exact bt
    · change (H ≫ tgt U) ≫ a = e
      rw [tgt,← ev,hl,← Square.top,w₁,degId 0 e 0 (.inl rfl)]
  intro K _
  refine Function.bijective_iff_has_inverse.mpr ⟨pull r K,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ d =>
      symm
      apply Quot.sound
      refine ⟨(β_ _ _).hom ≫ uncurry H ≫ d,?_,?_⟩
      · exact congrArg (· ≫ d) ((end_uncurry H 0).trans h₀)
      · exact congrArg (· ≫ d) ((end_uncurry H 1).trans h₁)
  · intro z
    induction z using Quot.inductionOn with
    | _ d => exact congrArg (Quot.mk _) (show F ≫ r ≫ d = d by rw [← Category.assoc,fr,Category.id_comp])

theorem totalSimplex [C.Quasicategory] [S.Quasicategory] (x : Vertex C) (y : Vertex S)
    (f : Δ[n] ⟶ C) (g : Δ[n] ⟶ S) (r : Evaluated x f ⟶ Evaluated y g)
    (h : ∀ k : Vertex (Δ[n] : SSet.{u}), ∃ e : mappingSpace x (f.app _ k) ⟶ mappingSpace y (g.app _ k),
      e ≫ atIndex y g k = atIndex x f k ≫ r ∧ WeakEquivalence e) :
    WeakEquivalence r := by
  obtain ⟨e,w,he⟩ := h (last n)
  apply (testsWeak _).mp
  intro K _
  rw [← Function.Bijective.of_comp_iff' (lastTests x f K),← pullComp,← w]
  exact (((testsWeak _).mpr he).comp (lastTests y g)) K


variable {J T : SSet.{u}}

/-- Pull the family back to any new index simplicial set. -/
def reindex (x : Vertex C) (f : J ⟶ C) (a : T ⟶ J) :
    Evaluated x (a ≫ f) ⟶ Evaluated x f :=
  pack (base _ _ ≫ a) (leg (SSet.const x) (a ≫ f))
    (by rw [comp_const]; exact (endsOf (𝟙 (Evaluated x (a ≫ f)))).1.trans (comp_const _ _))
    (by rw [Category.assoc]; exact (endsOf (𝟙 (Evaluated x (a ≫ f)))).2)

lemma reindexUniversal (x : Vertex C) (f : J ⟶ C) (a : T ⟶ J) {U : SSet.{u}}
    (b : U ⟶ T) (z : U ⟶ Evaluated x f) (h : z ≫ base _ _ = b ≫ a) :
    ∃! w : U ⟶ Evaluated x (a ≫ f), w ≫ base _ _ = b ∧ w ≫ reindex x f a = z := by
  let w : U ⟶ Evaluated x (a ≫ f) := pack b (z ≫ leg _ _)
    (by rw [(endsOf z).1,comp_const,comp_const])
    (by rw [(endsOf z).2,h,Category.assoc])
  refine ⟨w,⟨rfl,over_ext h.symm rfl⟩,?_⟩
  intro d hd
  exact over_ext hd.1 (congrArg (· ≫ leg (SSet.const x) f) hd.2)

theorem localComparison [C.Quasicategory] [S.Quasicategory] (x : Vertex C) (y : Vertex S)
    (f : J ⟶ C) (g : J ⟶ S) (r : Evaluated x f ⟶ Evaluated y g)
    (hr : r ≫ base _ _ = base _ _)
    (h : ∀ k : Vertex J, ∃ e : mappingSpace x (f.app _ k) ⟶ mappingSpace y (g.app _ k),
      e ≫ atIndex y g k = atIndex x f k ≫ r ∧ WeakEquivalence e)
    (a : Δ[n] ⟶ J) :
    ∃ s : Evaluated x (a ≫ f) ⟶ Evaluated y (a ≫ g),
      s ≫ base _ _ = base _ _ ∧
      s ≫ reindex y g a = reindex x f a ≫ r ∧ WeakEquivalence s := by
  obtain ⟨s,⟨hs,hs'⟩,_⟩ := reindexUniversal y g a (base (SSet.const x) (a ≫ f))
    (reindex x f a ≫ r) (by rw [Category.assoc,hr]; rfl)
  refine ⟨s,hs,hs',totalSimplex _ _ _ _ _ ?_⟩
  intro k
  obtain ⟨e,w,he⟩ := h (a.app _ k)
  have comm (D : SSet.{u}) (z : Vertex D) (p : J ⟶ D) :
      atIndex z (a ≫ p) k ≫ reindex z p a = atIndex z p (a.app _ k) := by
    apply over_ext
    · exact const_comp k a
    · rfl
  refine ⟨e,?_,he⟩
  apply over_ext
  · change e ≫ SSet.const k = (atIndex x (a ≫ f) k ≫ s) ≫ base (SSet.const y) (a ≫ g)
    rw [Category.assoc,hs,comp_const]; rfl
  · have w' : (e ≫ atIndex y (a ≫ g) k) ≫ reindex y g a =
        (atIndex x (a ≫ f) k ≫ s) ≫ reindex y g a := by
      rw [Category.assoc,comm,w,Category.assoc,hs',← Category.assoc,comm]
    exact congrArg (· ≫ leg (SSet.const y) g) w'

end Simplex
namespace Descent
open HomotopicalAlgebra (Fibration)
variable {B J K L T U V : SSet.{u}}

/-- A family of spaces with restriction along arbitrary changes of base. -/
structure DiagramOn (B : SSet.{u}) where
  obj : {K : SSet.{u}} → (K ⟶ B) → SSet.{u}
  res : ∀ {K L : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K), obj a ⟶ obj (i ≫ a)
  rid : ∀ {K : SSet.{u}} (a : K ⟶ B), res a (𝟙 _) = 𝟙 _
  rcomp : ∀ {K L U : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K) (j : U ⟶ L),
    res a i ≫ res (i ≫ a) j = res a (j ≫ i)

variable (F G : DiagramOn B)

structure Sheaf : Prop where
  sep : ∀ {K T : SSet.{u}} (a : K ⟶ B) (p q : T ⟶ F.obj a),
    (∀ (n : SimplexCategory) (s : stdSimplex.obj n ⟶ K), p ≫ F.res a s = q ≫ F.res a s) → p = q
  glue : ∀ {K T : SSet.{u}} (a : K ⟶ B)
    (p : ∀ (n : SimplexCategory) (s : stdSimplex.obj n ⟶ K), T ⟶ F.obj (s ≫ a)),
    (∀ {m n : SimplexCategory} (i : m ⟶ n) (s : stdSimplex.obj n ⟶ K),
      p n s ≫ F.res (s ≫ a) (stdSimplex.map i) = p m (stdSimplex.map i ≫ s)) →
    ∃ q : T ⟶ F.obj a, ∀ n s, q ≫ F.res a s = p n s

structure Comparison where
  map : ∀ {K : SSet.{u}} (a : K ⟶ B), F.obj a ⟶ G.obj a
  sq : ∀ {K L : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K),
    map a ≫ G.res a i = F.res a i ≫ map (i ≫ a)

variable {F G} (p : Comparison F G)

namespace Lifts
variable (a : J ⟶ B) (j : U ⟶ T) (x : U ⟶ F.obj a) (y : T ⟶ G.obj a)

def Sol (s : K ⟶ J) := { d : T ⟶ F.obj (s ≫ a) //
  j ≫ d = x ≫ F.res a s ∧ d ≫ p.map (s ≫ a) = y ≫ G.res a s }

def restrict (s : K ⟶ J) (i : L ⟶ K) (d : Sol p a j x y s) : Sol p a j x y (i ≫ s) :=
  ⟨d.val ≫ F.res _ i, (congrArg (· ≫ F.res (s ≫ a) i) d.property.1).trans
    (congrArg (x ≫ ·) (F.rcomp a s i)), (congrArg (d.val ≫ ·) (p.sq (s ≫ a) i).symm).trans
    ((congrArg (· ≫ G.res (s ≫ a) i) d.property.2).trans (congrArg (y ≫ ·) (G.rcomp a s i)))⟩

lemma twice (s : K ⟶ J) (i : L ⟶ K) (l : V ⟶ L) (d : Sol p a j x y s) :
    restrict p a j x y _ l (restrict p a j x y s i d) = restrict p a j x y s (l ≫ i) d :=
  Subtype.ext (congrArg (d.val ≫ ·) (F.rcomp _ _ _))

abbrev Cell (n : SimplexCategory) := Σ s : stdSimplex.obj n ⟶ J, Sol p a j x y s

def change {m n : SimplexCategory} (i : m ⟶ n) (z : Cell p a j x y n) :
    Cell p a j x y m := ⟨_,restrict p a j x y z.1 (stdSimplex.map i) z.2⟩

def complex : SSet.{u} where
  obj n := Cell p a j x y n.unop
  map i := ↾(change p a j x y i.unop)
  map_id := by
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨s,d⟩
    change change _ _ _ _ _ (𝟙 n.unop) ⟨s,d⟩ = _
    unfold change
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (Sigma.mk s) (Subtype.ext (show d.val ≫ F.res _ (𝟙 _) = d.val by
      rw [F.rid,Category.comp_id]))
  map_comp := by
    intro n m l i k
    apply ConcreteCategory.hom_ext
    rintro ⟨s,d⟩
    change change _ _ _ _ _ (k.unop ≫ i.unop) ⟨s,d⟩ = change p a j x y k.unop
      (change p a j x y i.unop ⟨s,d⟩)
    unfold change
    simp only [twice]
    rfl

def project : complex p a j x y ⟶ J where
  app _ := ↾fun z => SSet.yonedaEquiv z.1
  naturality := by
    intro n m i
    apply ConcreteCategory.hom_ext
    exact fun z => (SSet.yonedaEquiv_naturality i.unop z.1).symm

def encode (s : K ⟶ J) (d : Sol p a j x y s) : K ⟶ complex p a j x y where
  app _ := ↾fun z => ⟨_,restrict p a j x y s (SSet.yonedaEquiv.symm z) d⟩
  naturality := by
    intro n m i
    apply ConcreteCategory.hom_ext
    intro z
    change (⟨_,restrict p a j x y s (SSet.yonedaEquiv.symm (K.map i z)) d⟩ :
      Cell p a j x y m.unop) = ⟨_,restrict p a j x y _ (stdSimplex.map i.unop)
        (restrict p a j x y s (SSet.yonedaEquiv.symm z) d)⟩
    rw [twice,show SSet.yonedaEquiv.symm (K.map i z) = _ from (SSet.yonedaEquiv_symm_naturality_left i.unop z).symm]
    rfl

lemma encodeOver (s : K ⟶ J) (d : Sol p a j x y s) :
    encode p a j x y s d ≫ project p a j x y = s := by
  ext n z
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ s) = _
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  rfl

lemma encodeRes (s : K ⟶ J) (i : L ⟶ K) (d : Sol p a j x y s) :
    i ≫ encode p a j x y s d = encode p a j x y _ (restrict p a j x y s i d) := by
  ext n z
  change (⟨_,restrict p a j x y s (SSet.yonedaEquiv.symm (i.app n z)) d⟩ :
    Cell p a j x y n.unop) = ⟨_,restrict p a j x y _ (SSet.yonedaEquiv.symm z)
      (restrict p a j x y s i d)⟩
  rw [twice,← SSet.yonedaEquiv_symm_comp]; rfl

lemma decode (hf : Sheaf F) (hg : Sheaf G) (s : K ⟶ J)
    (z : K ⟶ complex p a j x y) (hz : z ≫ project p a j x y = s) :
    ∃ d : Sol p a j x y s, encode p a j x y s d = z := by
  have piece (n : SimplexCategory) (t : stdSimplex.obj n ⟶ K) :
      ∃ d : Sol p a j x y (t ≫ s), (⟨_,d⟩ : Cell p a j x y n) = SSet.yonedaEquiv (t ≫ z) := by
    have h : (SSet.yonedaEquiv (t ≫ z) : Cell p a j x y n).1 = t ≫ s := by
      apply SSet.yonedaEquiv.injective
      change (project p a j x y).app _ (SSet.yonedaEquiv (t ≫ z)) = _
      rw [← SSet.yonedaEquiv_comp,Category.assoc,hz]
    generalize SSet.yonedaEquiv (t ≫ z) = v at h ⊢
    obtain ⟨v,d⟩ := v
    change v = _ at h
    subst v
    exact ⟨d,rfl⟩
  choose d hd using piece
  have compat {m n : SimplexCategory} (i : m ⟶ n) (t : stdSimplex.obj n ⟶ K) :
      (d n t).val ≫ F.res _ (stdSimplex.map i) = (d m (stdSimplex.map i ≫ t)).val := by
    have e := congrArg (change p a j x y i) (hd n t)
    change (⟨_,restrict p a j x y _ (stdSimplex.map i) (d n t)⟩ : Cell p a j x y m) =
      (complex p a j x y).map i.op (SSet.yonedaEquiv (t ≫ z)) at e
    rw [SSet.yonedaEquiv_naturality] at e
    have e' := e.trans (hd m (stdSimplex.map i ≫ t)).symm
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e').2)
  obtain ⟨w,hw⟩ := hf.glue (s ≫ a) (fun n t => (d n t).val) compat
  have l : j ≫ w = x ≫ F.res a s := by
    apply hf.sep
    intro n t
    exact (congrArg (j ≫ ·) (hw n t)).trans ((d n t).property.1.trans
      (congrArg (x ≫ ·) (F.rcomp a s t).symm))
  have r : w ≫ p.map (s ≫ a) = y ≫ G.res a s := by
    apply hg.sep
    intro n t
    exact (congrArg (w ≫ ·) (p.sq (s ≫ a) t)).trans
      ((congrArg (· ≫ p.map _) (hw n t)).trans
        ((d n t).property.2.trans (congrArg (y ≫ ·) (G.rcomp a s t).symm)))
  let u : Sol p a j x y s := ⟨w,l,r⟩
  refine ⟨u,?_⟩
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro v
  have e := hd n.unop (SSet.yonedaEquiv.symm v)
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] at e
  exact (congrArg (Sigma.mk (β := fun t => Sol p a j x y t) (SSet.yonedaEquiv.symm v ≫ s))
    (show restrict p a j x y s _ u = d _ _ from Subtype.ext (hw _ _))).trans e

lemma solve (hf : Sheaf F) (hg : Sheaf G)
    (step : ∀ n (v : J.nonDegenerate n),
      Function.Surjective (restrict p a j x y (SSet.yonedaEquiv.symm v.val) ∂Δ[n].ι)) :
    ∃ d : T ⟶ F.obj a, j ≫ d = x ∧ d ≫ p.map a = y := by
  have lift : ∃ z : J ⟶ complex p a j x y, z ≫ project p a j x y = 𝟙 J := by
    apply skeletalLift
    intro n v b h
    rw [Category.comp_id] at h
    obtain ⟨u,rfl⟩ := decode p a j x y hf hg _ b h
    obtain ⟨d,hd⟩ := step n v u
    rw [Category.comp_id]
    exact ⟨encode p a j x y _ d,(encodeRes p a j x y _ _ d).trans
      (congrArg (encode p a j x y _) hd),encodeOver p a j x y _ d⟩
  obtain ⟨z,hz⟩ := lift
  obtain ⟨d,_⟩ := decode p a j x y hf hg _ z hz
  exact ⟨d.val,d.property.1.trans (by rw [F.rid,Category.comp_id]),
    d.property.2.trans (by rw [G.rid,Category.comp_id])⟩
end Lifts

open GeoVolumeTwo.MotMappingPointwise.Border
open GeoVolumeTwo.MotMappingExistence
open CategoryTheory.Limits
namespace Paths
variable {X Y X' Y' : SSet.{u}} (f : X ⟶ Y)

abbrev P := fiberProduct f (src Y)
abbrev left := first f (src Y)
abbrev edge := second f (src Y)
abbrev right := edge f ≫ tgt Y

lemma eqn : edge f ≫ src Y = left f ≫ f := (fiberProductSquare f _).w.symm

/-- Transposition identifies lifting against the mapping path projection
with the homotopy lifting test of MotKan. -/
lemma trivial [X.KanComplex] [Y.KanComplex] :
    Kan.Trivial (right f) ↔ WeakEquivalence f := by
  rw [← MotKan.homotopyTest,← MotKan.boundary]
  constructor
  · intro h n a b H h₀ h₁
    let q := curry ((β_ _ _).hom ≫ H)
    have hq : q ≫ src Y = a ≫ f := by
      unfold q; rw [src,← end_uncurry,uncurry_curry]
      exact h₀
    let d : (∂Δ[n] : SSet) ⟶ P f := pairOver a q hq.symm
    have : HasLiftingProperty ∂Δ[n].ι (right f) := h n
    have sq : CommSq d ∂Δ[n].ι (right f) b := by
      constructor
      change q ≫ tgt Y = _
      unfold q; rw [tgt,← end_uncurry,uncurry_curry]; exact h₁
    let w := sq.lift ≫ edge f
    refine ⟨sq.lift ≫ left f,(β_ _ _).hom ≫ uncurry w,?_,?_,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · exact (end_uncurry w 0).trans (by unfold w; rw [Category.assoc,eqn,Category.assoc])
    · exact (end_uncurry w 1).trans sq.fac_right
    · have e : ∂Δ[n].ι ≫ w = q := by unfold w; rw [← Category.assoc,sq.fac_left]; rfl
      have k := congrArg uncurry e
      unfold q at k
      rw [uncurry_natural_left,uncurry_curry] at k
      exact congrArg ((β_ _ _).hom ≫ ·) k
  · intro h n
    constructor
    intro a b sq
    let w := a ≫ edge f
    obtain ⟨d,H,l,u,v,k⟩ := h n (a ≫ left f) b ((β_ _ _).hom ≫ uncurry w)
      ((end_uncurry w 0).trans (by change (a ≫ edge f) ≫ src Y = _; rw [Category.assoc,eqn,Category.assoc]))
      ((end_uncurry w 1).trans sq.w)
    let z := curry ((β_ _ _).hom ≫ H)
    have t : z ≫ src Y = d ≫ f := by unfold z; rw [src,← end_uncurry,uncurry_curry]; exact u
    refine ⟨⟨pairOver d z t.symm,over_ext l ?_,?_⟩⟩
    · change ∂Δ[n].ι ≫ z = w
      apply uncurry_injective
      unfold z
      rw [uncurry_natural_left,uncurry_curry]
      exact congrArg ((β_ _ _).hom ≫ ·) k
    · change z ≫ tgt Y = _
      unfold z; rw [tgt,← end_uncurry,uncurry_curry]; exact v

variable {f} {g : X' ⟶ Y'} {r : X ⟶ X'} {s : Y ⟶ Y'}
def pullbackMap (w : f ≫ s = r ≫ g) : P f ⟶ P g :=
  pairOver (left f ≫ r) (edge f ≫ act s) (by
    rw [Category.assoc,← w,← Category.assoc,← eqn]; exact (ev (edge f) s 0).symm)

lemma natural (w : f ≫ s = r ≫ g) :
    pullbackMap w ≫ right g = right f ≫ s := ev (edge f) s 1

def joint (w : f ≫ s = r ≫ g) : P f ⟶ fiberProduct s (right g) :=
  pairOver (right f) (pullbackMap w) (natural w).symm

lemma extendEdge [Fibration s] (i : U ⟶ T) (hi : anodyneExtensions i)
    (a : U ⟶ Arr Y) (b : T ⟶ Arr Y') (l k : T ⟶ Y)
    (h₀ : a ≫ src Y = i ≫ l) (h₁ : a ≫ tgt Y = i ≫ k)
    (e₀ : b ≫ src Y' = l ≫ s) (e₁ : b ≫ tgt Y' = k ≫ s)
    (h : a ≫ act s = i ≫ b) :
    ∃ d : T ⟶ Arr Y, i ≫ d = a ∧ d ≫ act s = b ∧ d ≫ src Y = l ∧ d ≫ tgt Y = k := by
  let R := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι s
  let proj : Arr Y ⟶ R.pt := R.π
  let lproj : R.pt ⟶ Mapping Border.bd Y := R.fst
  let rproj : R.pt ⟶ Arr Y' := R.snd
  have pl : proj ≫ lproj = (MonoidalClosed.pre ∂Δ[1].ι).app Y := R.π_fst
  have pr : proj ≫ rproj = act s := R.π_snd
  have comm : pairEnds l k ≫ (ihom Border.bd).map s = b ≫ (MonoidalClosed.pre ∂Δ[1].ι).app Y' :=
    (pairPost _ _ _).trans ((pairIff _ _ b).mpr ⟨e₀,e₁⟩).symm
  let z := R.isPullback.lift _ _ comm
  have zl : z ≫ lproj = pairEnds l k := R.isPullback.lift_fst _ _ _
  have zr : z ≫ rproj = b := R.isPullback.lift_snd _ _ _
  have : HasLiftingProperty i proj := hi _ ((HomotopicalAlgebra.fibration_iff _).mp
    (MotKan.restriction _ _ R).1)
  have sq : CommSq a i proj z := by
    constructor
    apply R.hom_ext
    · change _ ≫ lproj = _ ≫ lproj
      rw [Category.assoc,pl,Category.assoc _ z,zl,pairPre]
      exact (pairIff _ _ a).mpr ⟨h₀,h₁⟩
    · change _ ≫ rproj = _ ≫ rproj
      rw [Category.assoc,pr,Category.assoc _ z,zr]; exact h
  have eq := congrArg (· ≫ lproj) sq.fac_right
  have eq' := congrArg (· ≫ rproj) sq.fac_right
  rw [Category.assoc,pl,zl] at eq
  rw [Category.assoc,pr,zr] at eq'
  exact ⟨sq.lift,sq.fac_left,eq',(pairIff _ _ _).mp eq⟩

lemma jointFib [Fibration r] [Fibration s] (w : f ≫ s = r ≫ g) : Fibration (joint w) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A D i hi
  have ha : anodyneExtensions i := fun _ _ _ h => h _ hi
  have : HasLiftingProperty i r := ha _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  constructor
  intro x y sq
  let b := y ≫ second s (right g)
  let d := y ≫ first s (right g)
  have u : x ≫ right f = i ≫ d := congrArg (· ≫ first _ _) sq.w
  have v : x ≫ pullbackMap w = i ≫ b := congrArg (· ≫ second _ _) sq.w
  have h : CommSq (x ≫ left f) i r (b ≫ left g) := ⟨congrArg (· ≫ left g) v⟩
  have bg : (b ≫ edge g) ≫ src Y' = (h.lift ≫ f) ≫ s := by
    rw [Category.assoc,eqn,Category.assoc h.lift,w,← Category.assoc h.lift,h.fac_right,Category.assoc]; rfl
  have be : (b ≫ edge g) ≫ tgt Y' = d ≫ s :=
    congrArg (y ≫ ·) (fiberProductSquare s (right g)).w.symm
  obtain ⟨l,il,ls,l₀,l₁⟩ := extendEdge (s := s) i ha (x ≫ edge f) (b ≫ edge g) (h.lift ≫ f) d
    (by rw [Category.assoc,eqn,← Category.assoc i,h.fac_left]; rfl) u bg be
    (congrArg (· ≫ edge g) v)
  let t : D ⟶ P f := pairOver h.lift l l₀.symm
  refine ⟨⟨t,over_ext h.fac_left il,over_ext l₁ ?_⟩⟩
  change t ≫ pullbackMap w = b
  exact over_ext h.fac_right ls

lemma relative [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    [Fibration r] [Fibration s] (w : f ≫ s = r ≫ g)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) (j : U ⟶ T) [Mono j]
    (x : U ⟶ P f) (y : T ⟶ Y) (z : T ⟶ P g)
    (e : x ≫ right f = j ≫ y) (d : x ≫ pullbackMap w = j ≫ z)
    (k : y ≫ s = z ≫ right g) :
    ∃ l : T ⟶ P f, j ≫ l = x ∧ l ≫ right f = y ∧ l ≫ pullbackMap w = z := by
  have ht := (trivial f).mpr hf
  have hu : Kan.Trivial (first s (right g)) := by
    unfold Kan.Trivial
    exact MorphismProperty.of_isPullback (fiberProductSquare s (right g)).flip ((trivial g).mpr hg)
  have := trivialFib _ hu
  have := trivialFib _ ht
  have : (P f).KanComplex := HomotopicalAlgebra.isFibrant_of_fibration (right f)
  have : (fiberProduct s (right g)).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (first s (right g))
  have hj : Kan.Trivial (joint w) := (MotKan.equivalence _).mpr
    ⟨jointFib w,(testsWeak _).mp ((testsTrivial hu).cancel (testsTrivial ht))⟩
  have : HasLiftingProperty j (joint w) := hj _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq x j (joint w) (pairOver y z k) := ⟨over_ext e d⟩
  exact ⟨sq.lift,sq.fac_left,congrArg (· ≫ first _ _) sq.fac_right,
    congrArg (· ≫ second _ _) sq.fac_right⟩
end Paths

open Paths
def model : DiagramOn B where
  obj a := P (p.map a)
  res a i := pullbackMap (p.sq a i)
  rid a := by
    apply over_ext
    · change left (p.map a) ≫ F.res a (𝟙 _) = left (p.map a)
      rw [F.rid,Category.comp_id]
    · change edge (p.map a) ≫ act (G.res a (𝟙 _)) = edge (p.map a)
      rw [G.rid,act,CategoryTheory.Functor.map_id,Category.comp_id]
  rcomp a i k := by
    apply over_ext
    · exact congrArg (left (p.map a) ≫ ·) (F.rcomp a i k)
    · exact congrArg (edge (p.map a) ≫ ·)
        (((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map (G.rcomp a i k)))

def projection : Comparison (model p) G where
  map a := right (p.map a)
  sq a i := (natural (p.sq a i)).symm

lemma sheafModel (hf : Sheaf F) (hg : Sheaf G) : Sheaf (model p) where
  sep a x y h := by
    apply over_ext
    · apply hf.sep
      exact fun n s => congrArg (· ≫ left (p.map (s ≫ a))) (h n s)
    · apply uncurry_injective
      apply hg.sep
      intro n s
      rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (congrArg (· ≫ edge (p.map (s ≫ a))) (h n s))
  glue := by
    intro K T a d h
    let l := fun n (s : stdSimplex.obj n ⟶ K) => d n s ≫ left (p.map (s ≫ a))
    let e := fun n (s : stdSimplex.obj n ⟶ K) => d n s ≫ edge (p.map (s ≫ a))
    obtain ⟨u,hu⟩ := hf.glue a l (fun i s =>
      congrArg (· ≫ left (p.map (stdSimplex.map i ≫ s ≫ a))) (h i s))
    obtain ⟨v,hv⟩ := hg.glue a (fun n s => uncurry (e n s)) (by
      intro m n i s
      rw [← uncurry_natural_right]
      exact congrArg uncurry (congrArg (· ≫ edge (p.map (stdSimplex.map i ≫ s ≫ a))) (h i s)))
    have he (n) (s : stdSimplex.obj n ⟶ K) : curry v ≫ act (G.res a s) = e n s := by
      apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_curry,hv]
    have eq : u ≫ p.map a = curry v ≫ src _ := by
      apply hg.sep
      intro n s
      rw [Category.assoc,p.sq,← Category.assoc u,hu,src,← ev,he]
      exact congrArg (d n s ≫ ·) (eqn (p.map (s ≫ a))).symm
    exact ⟨pairOver u _ eq,fun n s => over_ext (hu n s) (he n s)⟩

def Regular (D : DiagramOn B) : Prop :=
  (∀ {K : SSet.{u}} (b : K ⟶ B), (D.obj b).KanComplex) ∧
    ∀ {K L : SSet.{u}} (b : K ⟶ B) (i : L ⟶ K) [Mono i], Fibration (D.res b i)

lemma extendSolution (rf : Regular F) (rg : Regular G)
    (a : J ⟶ B) (j : U ⟶ T) [Mono j] (x : U ⟶ (model p).obj a) (y : T ⟶ G.obj a)
    (h : x ≫ (projection p).map a = j ≫ y) (b : K ⟶ J) (i : L ⟶ K) [Mono i]
    (w : WeakEquivalence (p.map (b ≫ a))) (w' : WeakEquivalence (p.map (i ≫ b ≫ a))) :
    Function.Surjective (Lifts.restrict (projection p) a j x y b i) := by
  intro z
  have := rf.1 (b ≫ a)
  have := rg.1 (b ≫ a)
  have := rf.1 (i ≫ b ≫ a)
  have := rg.1 (i ≫ b ≫ a)
  have := rf.2 (b ≫ a) i
  have := rg.2 (b ≫ a) i
  obtain ⟨t,l,r,s⟩ := Paths.relative (p.sq (b ≫ a) i) w w' j
    (x ≫ (model p).res a b) (y ≫ G.res a b) z.val
    ((congrArg (x ≫ ·) ((projection p).sq a b).symm).trans (congrArg (· ≫ G.res a b) h))
    ((congrArg (x ≫ ·) ((model p).rcomp a b i)).trans z.property.1.symm)
    ((congrArg (y ≫ ·) (G.rcomp a b i)).trans z.property.2.symm)
  exact ⟨⟨t,l,r⟩,Subtype.ext s⟩

lemma glueWeak (hf : Sheaf F) (hg : Sheaf G) (rf : Regular F) (rg : Regular G)
    (a : J ⟶ B)
    (w : ∀ n (b : J.nonDegenerate n), let c := SSet.yonedaEquiv.symm b.val ≫ a
      WeakEquivalence (p.map c) ∧ WeakEquivalence (p.map (∂Δ[n].ι ≫ c))) :
    WeakEquivalence (p.map a) := by
  have := rf.1 a
  have := rg.1 a
  apply (Paths.trivial _).mp
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro x y sq
  obtain ⟨d,l,r⟩ := Lifts.solve (projection p) a ∂Δ[n].ι x y (sheafModel p hf hg) hg
    (fun m b => extendSolution p rf rg a _ x y sq.w _ _ (w m b).1 (w m b).2)
  exact ⟨⟨d,l,r⟩⟩

theorem descent (hf : Sheaf F) (hg : Sheaf G) (rf : Regular F) (rg : Regular G)
    (w : ∀ n : ℕ, ∀ b : Δ[n] ⟶ B, WeakEquivalence (p.map b)) (a : J ⟶ B) :
    WeakEquivalence (p.map a) := by
  have bdry : ∀ n : ℕ, ∀ b : Δ[n] ⟶ B, WeakEquivalence (p.map (∂Δ[n].ι ≫ b)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b
      apply glueWeak p hf hg rf rg
      exact fun m z => ⟨w m _,ih m (SSet.dim_lt_of_nonDegenerate _ z n) _⟩
  exact glueWeak p hf hg rf rg a (fun m _ => ⟨w m _,bdry m _⟩)

end Descent

namespace MappingTest
open GeoVolumeTwo.MotMappingPointwise.Family Transport
open GeoVolumeTwo.MotMappingCopowers hiding turn
variable {X Y K T : SSet.{u}}

lemma flipStep {a b : T ⟶ Mapping X K} (h : Step a b) : Step (turn a) (turn b) := by
  obtain ⟨H,l,r⟩ := h
  let swap : T ⊗ (X ⊗ Δ[1]) ⟶ X ⊗ (T ⊗ Δ[1]) :=
    (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom
  let L := curry (swap ≫ uncurry H)
  refine ⟨L,?_,?_⟩
  · apply uncurry_injective
    unfold L turn
    rw [uncurry_natural_left,uncurry_curry,uncurry_curry,← l,uncurry_natural_left]
    rfl
  · apply uncurry_injective
    unfold L turn
    rw [uncurry_natural_left,uncurry_curry,uncurry_curry,← r,uncurry_natural_left]
    rfl

def exchange (T X K : SSet.{u}) : Classes T (Mapping X K) ≃ Classes X (Mapping T K) where
  toFun := Quot.map turn (fun _ _ => flipStep)
  invFun := Quot.map turn (fun _ _ => flipStep)
  left_inv z := by
    induction z using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (turnTwice a)
  right_inv z := by
    induction z using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (turnTwice a)

lemma turnRes (a : T ⟶ Mapping Y K) (f : X ⟶ Y) :
    turn (a ≫ (MonoidalClosed.pre f).app K) = f ≫ turn a := by
  rw [← Relative.turnPrecomp a f,turnTwice]

def postClasses (f : X ⟶ Y) (T : SSet.{u}) : Classes T X → Classes T Y :=
  Quot.map (· ≫ f) (by
    rintro a b ⟨H,l,r⟩
    exact ⟨H ≫ f,by rw [← Category.assoc,l],by rw [← Category.assoc,r]⟩)

lemma postWeak [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : WeakEquivalence f) :
    Function.Bijective (postClasses f T) := by
  obtain ⟨r,l,k⟩ := inverse f hf
  refine Function.bijective_iff_has_inverse.mpr ⟨postClasses r T,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ a =>
      symm
      apply Quot.eq.mpr
      change Rel a ((a ≫ f) ≫ r)
      simpa only [Category.assoc,Category.comp_id] using preRel a (.rel _ _ k)
  · intro z
    induction z using Quot.inductionOn with
    | _ a =>
      symm
      apply Quot.eq.mpr
      change Rel a ((a ≫ r) ≫ f)
      simpa only [Category.assoc,Category.comp_id] using preRel a (.rel _ _ l)

lemma postDetect [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    (hf : ∀ (T : SSet.{u}), Function.Bijective (postClasses f T)) : WeakEquivalence f := by
  obtain ⟨z,hz⟩ := (hf Y).2 (Quot.mk _ (𝟙 _))
  induction z using Quot.inductionOn with
  | _ r =>
    have hr : Rel (r ≫ f) (𝟙 _) := Quot.eqvGen_exact hz
    apply isoOfInverse f r _ hr
    apply Quot.eq.mp
    apply (hf X).1
    apply Quot.eq.mpr
    simpa only [Category.id_comp,Category.comp_id,Category.assoc] using preRel f hr

lemma exchangeIff (f : X ⟶ Y) :
    Function.Bijective (postClasses ((MonoidalClosed.pre f).app K) T) ↔
    Function.Bijective (pull f (Mapping T K)) := by
  have e : exchange T X K ∘ postClasses ((MonoidalClosed.pre f).app K) T =
      pull f (Mapping T K) ∘ exchange T Y K := by
    funext z
    induction z using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (turnRes a f)
  rw [← Function.Bijective.of_comp_iff' (exchange T X K).bijective,e,
    Function.Bijective.of_comp_iff _ (exchange T Y K).bijective]

lemma preWeak (f : X ⟶ Y) (hf : WeakEquivalence f) (K : SSet.{u}) [K.KanComplex] :
    WeakEquivalence ((MonoidalClosed.pre f).app K) := by
  have := exponentials.1 X K
  have := exponentials.1 Y K
  apply postDetect
  intro T
  have := exponentials.1 T K
  exact (exchangeIff f).mpr ((testsWeak _).mpr hf _)

lemma preDetect (f : X ⟶ Y)
    (hf : ∀ K : SSet.{u}, K.KanComplex → WeakEquivalence ((MonoidalClosed.pre f).app K)) :
    WeakEquivalence f := by
  apply (testsWeak _).mp
  intro K hK
  have := exponentials.1 X K
  have := exponentials.1 Y K
  let I : SSet.{u} := 𝟙_ SSet
  let i := diagonal I K
  let r := Diagram.evaluate K (J := I) PUnit.unit
  have h : i ≫ r = 𝟙 K := Contraction.diagEval _ _
  have w := (exchangeIff (T := I) f).mp (postWeak _ (hf K hK))
  have ret (A : SSet.{u}) (z : Classes A K) : postClasses r A (postClasses i A z) = z := by
    induction z using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (show (a ≫ i) ≫ r = a by rw [Category.assoc,h,Category.comp_id])
  have nat {A D : SSet.{u}} (p : A ⟶ D) (z : Classes Y A) :
      postClasses p X (pull f A z) = pull f D (postClasses p Y z) := by
    induction z using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (Category.assoc f a p)
  constructor
  · intro a b eq
    have t := congrArg (postClasses i X) eq
    rw [nat,nat] at t
    exact (ret Y a).symm.trans ((congrArg (postClasses r Y) (w.1 t)).trans (ret Y b))
  · intro z
    obtain ⟨a,ha⟩ := w.2 (postClasses i X z)
    exact ⟨postClasses r Y a,by rw [← nat,ha,ret]⟩

end MappingTest

namespace Descent

open GeoVolumeTwo.MotMappingPointwise.Family Transport
variable {B J K L T U V : SSet.{u}}

/-- A choice of pullbacks, strictly functorial in the base. -/
structure Bundle (B : SSet.{u}) where
  val : {K : SSet.{u}} → (K ⟶ B) → SSet.{u}
  proj : ∀ {K : SSet.{u}} (a : K ⟶ B), val a ⟶ K
  inc : ∀ {K L : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K), val (i ≫ a) ⟶ val a
  id : ∀ {K : SSet.{u}} (a : K ⟶ B), inc a (𝟙 _) = 𝟙 _
  comp : ∀ {K L T : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K) (j : T ⟶ L),
    inc (i ≫ a) j ≫ inc a i = inc a (j ≫ i)
  over : ∀ {K L : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K),
    inc a i ≫ proj a = proj (i ≫ a) ≫ i
  pb : ∀ {K L T : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K) (b : T ⟶ L) (z : T ⟶ val a),
    z ≫ proj a = b ≫ i → ∃! t : T ⟶ val (i ≫ a),
      t ≫ proj (i ≫ a) = b ∧ t ≫ inc a i = z

namespace Bundle
variable (D : Bundle B)

lemma ext (a : K ⟶ B) (i : L ⟶ K) {x y : T ⟶ D.val (i ≫ a)}
    (h : x ≫ D.proj _ = y ≫ D.proj _) (w : x ≫ D.inc a i = y ≫ D.inc a i) : x = y :=
  (D.pb a i (y ≫ D.proj _) (y ≫ D.inc a i) (by rw [Category.assoc,D.over,Category.assoc])).unique
    ⟨h,w⟩ ⟨rfl,rfl⟩

lemma mono (a : K ⟶ B) (i : L ⟶ K) [Mono i] : Mono (D.inc a i) := by
  constructor
  intro T x y e
  apply D.ext a i _ e
  apply (cancel_mono i).mp
  rw [Category.assoc,Category.assoc,← D.over,← Category.assoc,e,Category.assoc]

def canonical (a : K ⟶ B) (z : T ⟶ D.val a) : T ⟶ D.val ((z ≫ D.proj a) ≫ a) :=
  (D.pb a (z ≫ D.proj a) (𝟙 T) z (Category.id_comp _).symm).choose

lemma can (a : K ⟶ B) (z : T ⟶ D.val a) :
    D.canonical a z ≫ D.proj _ = 𝟙 T ∧ D.canonical a z ≫ D.inc a (z ≫ D.proj a) = z :=
  (D.pb a (z ≫ D.proj a) (𝟙 T) z (Category.id_comp _).symm).choose_spec.1

lemma canPre (a : K ⟶ B) (z : T ⟶ D.val a) (i : U ⟶ T) :
    D.canonical a (i ≫ z) ≫ D.inc ((z ≫ D.proj a) ≫ a) i = i ≫ D.canonical a z := by
  apply D.ext a (z ≫ D.proj a)
  · exact (congrArg (D.canonical a (i ≫ z) ≫ ·) (D.over ((z ≫ D.proj a) ≫ a) i)).trans
      ((congrArg (· ≫ i) (D.can a (i ≫ z)).1).trans
        ((Category.id_comp i).trans ((Category.comp_id i).symm.trans
          (congrArg (i ≫ ·) (D.can a z).1.symm))))
  · exact (congrArg (D.canonical a (i ≫ z) ≫ ·) (D.comp a (z ≫ D.proj a) i)).trans
      ((D.can a (i ≫ z)).2.trans (congrArg (i ≫ ·) (D.can a z).2.symm))

lemma mapExt (a : K ⟶ B) (p q : D.val a ⟶ T)
    (h : ∀ (n : SimplexCategory) (s : stdSimplex.obj n ⟶ K),
      D.inc a s ≫ p = D.inc a s ≫ q) : p = q := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  let z := SSet.yonedaEquiv.symm x
  have w : z ≫ p = z ≫ q := by
    calc
      _ = D.canonical a z ≫ D.inc a (z ≫ D.proj a) ≫ p :=
        congrArg (· ≫ p) (D.can a z).2.symm
      _ = _ := (congrArg (D.canonical a z ≫ ·) (h n.unop _)).trans
        (congrArg (· ≫ q) (D.can a z).2)
  have u := congrArg SSet.yonedaEquiv w
  unfold z at u
  rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] at u
  exact u

def maps (T : SSet.{u}) : DiagramOn B where
  obj a := Mapping (D.val a) T
  res a i := (MonoidalClosed.pre (D.inc a i)).app T
  rid a := by rw [D.id]; erw [MonoidalClosed.pre_id]; rfl
  rcomp a i j := by rw [← D.comp,pre_map]; rfl

lemma regular (T : SSet.{u}) [T.KanComplex] : Regular (D.maps T) := by
  refine ⟨fun a => exponentials.1 _ _,?_⟩
  intro K L a i hi
  have := D.mono a i
  change HomotopicalAlgebra.Fibration ((MonoidalClosed.pre (D.inc a i)).app T)
  infer_instance

lemma realize {A : SSet.{u}}
    (v : ∀ {n : SimplexCategory}, (stdSimplex.obj n ⟶ A) → (stdSimplex.obj n ⟶ T))
    (hv : ∀ {m n : SimplexCategory} (i : m ⟶ n) (z : stdSimplex.obj n ⟶ A),
      v (stdSimplex.map i ≫ z) = stdSimplex.map i ≫ v z) :
    ∃ f : A ⟶ T, ∀ {n} (z : stdSimplex.obj n ⟶ A), z ≫ f = v z := by
  let f : A ⟶ T :=
    { app _ := ↾fun x => SSet.yonedaEquiv (v (SSet.yonedaEquiv.symm x))
      naturality := by
        intro n m i
        apply ConcreteCategory.hom_ext; intro x
        change SSet.yonedaEquiv (v (SSet.yonedaEquiv.symm (A.map i x))) =
          T.map i (SSet.yonedaEquiv (v (SSet.yonedaEquiv.symm x)))
        rw [show SSet.yonedaEquiv.symm (A.map i x) = _ from
          (SSet.yonedaEquiv_symm_naturality_left i.unop x).symm,hv]
        exact (SSet.yonedaEquiv_naturality i.unop _).symm }
  refine ⟨f,?_⟩
  intro n z
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (v (SSet.yonedaEquiv.symm (SSet.yonedaEquiv z))) = _
  rw [Equiv.symm_apply_apply]

lemma mapGlue (a : K ⟶ B)
    (p : ∀ n (s : stdSimplex.obj n ⟶ K), D.val (s ≫ a) ⟶ T)
    (hp : ∀ {m n : SimplexCategory} (i : m ⟶ n) (s : stdSimplex.obj n ⟶ K),
      D.inc (s ≫ a) (stdSimplex.map i) ≫ p n s = p m (stdSimplex.map i ≫ s)) :
    ∃ q : D.val a ⟶ T, ∀ n s, D.inc a s ≫ q = p n s := by
  let v := fun {n : SimplexCategory} (z : stdSimplex.obj n ⟶ D.val a) =>
    D.canonical a z ≫ p n (z ≫ D.proj a)
  obtain ⟨q,hq⟩ := realize (@v) (by
    intro m n i z
    exact (congrArg (D.canonical a (stdSimplex.map i ≫ z) ≫ ·) (hp i (z ≫ D.proj a)).symm).trans
      (congrArg (· ≫ p n (z ≫ D.proj a)) (D.canPre a z (stdSimplex.map i))))
  refine ⟨q,?_⟩
  intro n s
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
  let z := SSet.yonedaEquiv.symm x
  obtain ⟨i,hi⟩ := stdSimplex.map_surjective (z ≫ D.proj (s ≫ a))
  have aux (b : stdSimplex.obj m.unop ⟶ K) (hb : b = stdSimplex.map i ≫ s)
      (c : stdSimplex.obj m.unop ⟶ D.val (b ≫ a))
      (l : c ≫ D.proj _ = 𝟙 _) (r : c ≫ D.inc a b = z ≫ D.inc a s) :
      c ≫ p _ b = z ≫ p _ s := by
    subst b
    have w : c ≫ D.inc (s ≫ a) (stdSimplex.map i) = z := by
      apply D.ext a s
      · exact (congrArg (c ≫ ·) (D.over (s ≫ a) (stdSimplex.map i))).trans
          ((congrArg (· ≫ stdSimplex.map i) l).trans ((Category.id_comp _).trans hi))
      · exact (congrArg (c ≫ ·) (D.comp a s (stdSimplex.map i))).trans r
    exact (congrArg (c ≫ ·) (hp i s).symm).trans (congrArg (· ≫ p n s) w)
  have w : z ≫ D.inc a s ≫ q = z ≫ p _ s := by
    have e : (z ≫ D.inc a s) ≫ D.proj a = stdSimplex.map i ≫ s := by
      rw [Category.assoc,D.over,hi,Category.assoc]
    exact (hq (z ≫ D.inc a s)).trans (aux _ e _ (D.can a _).1 (D.can a _).2)
  have u := congrArg SSet.yonedaEquiv w
  unfold z at u
  rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] at u
  exact u

lemma sheaf (T : SSet.{u}) : Sheaf (D.maps T) where
  sep := by
    intro K U a p q h
    change U ⟶ Mapping (D.val a) T at p q
    have eq : turn p = turn q := by
      apply D.mapExt a
      intro n s
      exact (MappingTest.turnRes p (D.inc a s)).symm.trans
        ((congrArg turn (h n s)).trans (MappingTest.turnRes q (D.inc a s)))
    exact (turnTwice p).symm.trans ((congrArg turn eq).trans (turnTwice q))
  glue := by
    intro K U a p h
    change ∀ n (s : stdSimplex.obj n ⟶ K), U ⟶ Mapping (D.val (s ≫ a)) T at p
    obtain ⟨z,hz⟩ := D.mapGlue a (fun n s => turn (p n s)) (by
      intro m n i s
      exact (MappingTest.turnRes (p n s) (D.inc (s ≫ a) (stdSimplex.map i))).symm.trans
        (congrArg turn (h i s)))
    refine ⟨turn z,?_⟩
    intro n s
    change turn z ≫ (MonoidalClosed.pre (D.inc a s)).app T = p n s
    rw [← Relative.turnPrecomp,turnTwice,hz,turnTwice]
end Bundle

namespace Bundle
variable {D E : Bundle B}

structure Map (D E : Bundle B) where
  app : ∀ {K : SSet.{u}} (a : K ⟶ B), D.val a ⟶ E.val a
  nat : ∀ {K L : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K),
    app (i ≫ a) ≫ E.inc a i = D.inc a i ≫ app a

def Map.pre (r : Map D E) (T : SSet.{u}) : Comparison (E.maps T) (D.maps T) where
  map a := (MonoidalClosed.pre (r.app a)).app T
  sq a i := by
    have e := congrArg (fun f => (MonoidalClosed.pre f).app T) (r.nat a i).symm
    simp only [pre_map,NatTrans.comp_app] at e
    exact e

theorem Map.weak (r : Map D E)
    (w : ∀ (n : ℕ) (b : Δ[n] ⟶ B), WeakEquivalence (r.app b)) (a : K ⟶ B) :
    WeakEquivalence (r.app a) := by
  apply MappingTest.preDetect
  intro T hT
  exact descent (r.pre T) (E.sheaf T) (D.sheaf T) (E.regular T) (D.regular T)
    (fun n b => MappingTest.preWeak _ (w n b) T) a

variable (D E : Bundle B) (r : D.val (𝟙 B) ⟶ E.val (𝟙 B))
  (hr : r ≫ E.proj _ = D.proj _)

def induced (hr : r ≫ E.proj _ = D.proj _) (a : K ⟶ B) :
    D.val a ⟶ E.val a :=
  (E.pb (𝟙 B) a (D.proj a) (D.inc (𝟙 B) a ≫ r)
    (by rw [Category.assoc,hr]; exact D.over _ _)).choose

include hr
lemma sides (a : K ⟶ B) :
    induced D E r hr a ≫ E.proj a = D.proj a ∧
    induced D E r hr a ≫ E.inc (𝟙 B) a = D.inc (𝟙 B) a ≫ r :=
  (E.pb (𝟙 B) a (D.proj a) (D.inc (𝟙 B) a ≫ r)
    (by rw [Category.assoc,hr]; exact D.over _ _)).choose_spec.1

def rebase (hr : r ≫ E.proj _ = D.proj _) : Map D E where
  app a := induced D E r hr a
  nat a i := by
    apply E.ext (𝟙 B) a
    · exact (congrArg (induced D E r hr (i ≫ a) ≫ ·) (E.over a i)).trans
        ((congrArg (· ≫ i) (sides D E r hr _).1).trans
          ((D.over a i).symm.trans (congrArg (D.inc a i ≫ ·) (sides D E r hr a).1.symm)))
    · exact (congrArg (induced D E r hr (i ≫ a) ≫ ·) (E.comp (𝟙 B) a i)).trans
        ((sides D E r hr (i ≫ a)).2.trans ((congrArg (· ≫ r) (D.comp (𝟙 B) a i).symm).trans
          (congrArg (D.inc a i ≫ ·) (sides D E r hr a).2.symm)))

theorem localToGlobal
    (h : ∀ (n : ℕ) (a : Δ[n] ⟶ B), ∃ d : D.val a ⟶ E.val a,
      d ≫ E.proj a = D.proj a ∧ d ≫ E.inc (𝟙 B) a = D.inc (𝟙 B) a ≫ r ∧ WeakEquivalence d) :
    WeakEquivalence r := by
  have w : ∀ (n : ℕ) (a : Δ[n] ⟶ B), WeakEquivalence ((rebase D E r hr).app a) := by
    intro n a
    obtain ⟨d,l,k,t⟩ := h n a
    have e : (rebase D E r hr).app a = d :=
      E.ext (𝟙 B) a ((sides D E r hr a).1.trans l.symm) ((sides D E r hr a).2.trans k.symm)
    rwa [e]
  have e : (rebase D E r hr).app (𝟙 _) = r := by
    have t := (sides D E r hr (𝟙 B)).2
    rw [E.id,D.id] at t
    exact t
  exact e ▸ (rebase D E r hr).weak w (𝟙 B)
end Bundle

open Interchange
def evaluated {C : SSet.{u}} (x : Vertex C) (f : B ⟶ C) : Bundle B where
  val a := Evaluated x (a ≫ f)
  proj _ := base _ _
  inc a i := reindex x (a ≫ f) i
  id _ := rfl
  comp _ _ _ := rfl
  over _ _ := rfl
  pb a i b z h := reindexUniversal x (a ≫ f) i b z h

theorem totalComparison : TotalComparison.{u} := by
  intro C S J _ _ x y f g r hr h
  exact Bundle.localToGlobal (evaluated x f) (evaluated y g) r hr
    (fun _ a => localComparison x y f g r hr h a)

end Descent

namespace Objects
open Border Contraction Descent
variable {A B C J E X Y T U V : SSet.{u}}

def PullsBack (p : X ⟶ A) : Prop :=
  ∀ {T U : SSet.{u}} (j : U ⟶ T) [Mono j] (z : T ⟶ X) (a : T ⟶ Arr A),
    a ≫ tgt A = z ≫ p → j ≫ a = still (j ≫ z ≫ p) →
    ∃ d : T ⟶ Arr X, d ≫ act p = a ∧ d ≫ tgt X = z ∧ j ≫ d ≫ src X = j ≫ z

lemma liftIncoming [C.Quasicategory] (f g : A ⟶ C)
    (j : U ⟶ T) [Mono j] (z : T ⟶ paths f g) (a : T ⟶ Arr A)
    (ht : a ≫ tgt A = z ≫ base f g) (h : j ≫ a = still (j ≫ z ≫ base f g))
    (k : a ≫ act g = still (z ≫ base f g ≫ g)) :
    ∃ d : T ⟶ Arr (paths f g), d ≫ act (base f g) = a ∧
      d ≫ tgt _ = z ∧ j ≫ d ≫ src _ = j ≫ z := by
  let e := z ≫ leg f g
  have s : e ≫ src C = (z ≫ base f g) ≫ f := (endsOf z).1
  have t : e ≫ tgt C = (z ≫ base f g) ≫ g := (endsOf z).2
  obtain ⟨b,l,r,v⟩ := liftSpine j (a ≫ act f) e (deg 0 (j ≫ e))
    (by rw [tgt,ev,show a ≫ evalAt _ 1 1 = _ from ht,s])
    (by rw [degOther 0 _ 2 (.inl ⟨rfl,rfl⟩),← Category.assoc j a,h,stillPost]
        change still ((j ≫ e) ≫ src C) = _
        rw [Category.assoc,s,Category.assoc,Category.assoc j,Category.assoc z])
    (degId 0 _ 0 (.inl rfl))
  let c := b ≫ edgeRestriction C 1
  obtain ⟨w,u,v'⟩ := Square.glue (deg 1 c) b (degId 1 _ 1 (.inl rfl))
  obtain ⟨d,hb,hl⟩ := bundle (f := f) (g := g) a w
    (by rw [← Square.left,v',l])
    (by rw [← Square.right,u,degOther 1 _ 0 (.inr ⟨rfl,rfl⟩),k]
        change still ((b ≫ edgeRestriction _ 1) ≫ tgt C) = _
        rw [(faceEnds _).2.1,r,t,Category.assoc])
  refine ⟨d,hb,over_ext ?_ ?_,over_ext ?_ ?_⟩
  · change (d ≫ tgt _) ≫ base f g = _
    rw [tgt,← ev,hb]; exact ht
  · change (d ≫ tgt _) ≫ leg f g = _
    rw [tgt,← ev,hl,← Square.top,v',r]
    rfl
  · change (j ≫ d ≫ src _) ≫ base f g = _
    rw [Category.assoc,src,← ev,hb,← Category.assoc,h,stillEnd]
    rfl
  · change (j ≫ d ≫ src _) ≫ leg f g = _
    rw [Category.assoc,src,← ev,hl,← Square.bottom,u,degId 1 _ 2 (.inr rfl)]
    change j ≫ b ≫ edgeRestriction C 1 = _
    rw [← Category.assoc,v,degId 0 _ 1 (.inr rfl)]
    rfl

lemma elementsBack [C.Quasicategory] (i : A ⟶ C) (x : Vertex C) :
    PullsBack (objects i x) := by
  intro T U j _ z a ht h
  apply liftIncoming i (SSet.const x) j z a ht h
  rw [constantArrow,comp_const,comp_const]
  apply uncurry_injective
  rw [frozenEq,still,uncurry_curry,comp_const]

lemma totalBack [C.Quasicategory] (i : A ⟶ C) (f : J ⟶ C) :
    PullsBack (obj i f) := by
  intro T U j _ z a ht h
  let b := still (z ≫ index i f)
  let d := curry (lift (uncurry a) (uncurry b))
  have da : d ≫ act (fst A J) = a := by
    apply uncurry_injective; unfold d; rw [act,uncurry_natural_right,uncurry_curry,lift_fst]
  have db : d ≫ act (snd A J) = b := by
    apply uncurry_injective; unfold d; rw [act,uncurry_natural_right,uncurry_curry,lift_snd]
  let F := fst A J ≫ i
  let G := snd A J ≫ f
  have t : d ≫ tgt _ = z ≫ base F G := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [tgt,← ev,da]; exact ht
    · rw [tgt,← ev,db]; exact stillEnd _ 1
  have w : j ≫ d = still (j ≫ z ≫ base F G) := by
    apply uncurry_injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (show (j ≫ d) ≫ act (fst A J) = still _ ≫ act (fst A J) by
        rw [Category.assoc,da,h,stillPost]; rfl)
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (show (j ≫ d) ≫ act (snd A J) = still _ ≫ act (snd A J) by
        rw [Category.assoc,db,stillPost]; exact stillPre _ _)
  obtain ⟨e,l,r,k⟩ := liftIncoming F G j z d t w (by
    unfold G
    rw [← actComp,db]; exact stillPost _ _)
  refine ⟨e,?_,r,k⟩
  change e ≫ act (base F G ≫ fst _ _) = _
  rw [← actComp,l,da]

variable {n : ℕ}
abbrev zero (n : ℕ) : Vertex (Δ[n] : SSet.{u}) := stdSimplex.obj₀Equiv.symm 0

lemma firstTests (p : X ⟶ A) (hp : PullsBack p) (a : Δ[n] ⟶ A)
    (F : U ⟶ X) (hF : F ≫ p = SSet.const (a.app _ (zero n)))
    (univ : ∀ {T : SSet.{u}} (z : T ⟶ X), z ≫ p = SSet.const (a.app _ (zero n)) →
      ∃! t : T ⟶ U, t ≫ F = z) :
    Tests (pairOver (f := a) (g := p) (SSet.const (zero n)) F ((const_comp _ _).trans hF.symm)) := by
  let j := pairOver (f := a) (g := p) (SSet.const (zero n)) F ((const_comp _ _).trans hF.symm)
  let s := first a p
  let z := second a p
  have js : j ≫ s = SSet.const (zero n) := rfl
  have jz : j ≫ z = F := rfl
  have : Mono j := by
    constructor
    intro T l r e
    apply (univ (l ≫ F) (by rw [Category.assoc,hF,comp_const])).unique rfl
    exact congrArg (· ≫ z) e.symm
  let b := s ≫ curry ((β_ _ _).hom ≫ MotKan.shrink n)
  have bs : b ≫ src _ = SSet.const (zero n) := by
    unfold b
    rw [Category.assoc,src,← end_uncurry,uncurry_curry]
    ext m y; apply stdSimplex.ext; intro; rfl
  have bt : b ≫ tgt _ = s := by
    unfold b
    rw [Category.assoc,tgt,← end_uncurry,uncurry_curry]
    ext m y; apply stdSimplex.ext; intro; rfl
  have jb : j ≫ b = still (j ≫ s) := by
    apply uncurry_injective
    unfold b
    rw [← Category.assoc,js,uncurry_natural_left,uncurry_curry,still,uncurry_curry]
    ext m y; apply stdSimplex.ext; intro k
    change (if stdSimplex.asOrderHom y.1 k = 0 then (0 : Fin (n+1)) else 0) = 0
    split <;> rfl
  have w : s ≫ a = z ≫ p := (fiberProductSquare a p).w
  obtain ⟨d,l,r,t⟩ := hp j z (b ≫ act a)
    (by rw [tgt,ev]; exact (congrArg (· ≫ a) bt).trans w)
    (by rw [← Category.assoc,jb,stillPost,Category.assoc,w])
  obtain ⟨v,hv,_⟩ := univ (d ≫ src X) (by
    rw [src,← ev,l,ev]
    exact (congrArg (· ≫ a) bs).trans (const_comp _ _))
  have jv : j ≫ v = 𝟙 _ := by
    apply (univ F hF).unique _ (Category.id_comp _)
    rw [Category.assoc,hv,t,jz]
  let H := curry (pairOver (f := a) (g := p) (uncurry b) (uncurry d) (by
    rw [← uncurry_natural_right,← uncurry_natural_right,l]))
  have Hs : H ≫ act s = b := by
    apply uncurry_injective
    unfold H
    rw [uncurry_natural_right,uncurry_curry]; rfl
  have Hz : H ≫ act z = d := by
    apply uncurry_injective
    unfold H
    rw [uncurry_natural_right,uncurry_curry]; rfl
  have h₀ : H ≫ src _ = v ≫ j := by
    apply over_ext
    · change (H ≫ src _) ≫ s = (v ≫ j) ≫ s
      rw [src,← ev,Hs,Category.assoc v,js,comp_const]; exact bs
    · change (H ≫ src _) ≫ z = (v ≫ j) ≫ z
      rw [src,← ev,Hz,Category.assoc,jz,hv]
  have h₁ : H ≫ tgt _ = 𝟙 _ := by
    apply over_ext
    · change (H ≫ tgt _) ≫ s = s
      rw [tgt,← ev,Hs]; exact bt
    · change (H ≫ tgt _) ≫ z = z
      rw [tgt,← ev,Hz]; exact r
  intro K _
  refine Function.bijective_iff_has_inverse.mpr ⟨pull v K,?_,?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ f =>
      apply Quot.sound
      refine ⟨(β_ _ _).hom ≫ uncurry H ≫ f,?_,?_⟩
      · exact congrArg (· ≫ f) ((end_uncurry H 0).trans h₀)
      · exact congrArg (· ≫ f) ((end_uncurry H 1).trans h₁)
  · intro q
    induction q using Quot.inductionOn with
    | _ f => exact congrArg (Quot.mk _) (show j ≫ v ≫ f = f by rw [← Category.assoc,jv,Category.id_comp])

def fibers (p : X ⟶ A) : Bundle A where
  val a := fiberProduct a p
  proj a := first a p
  inc a i := pairOver (first (i ≫ a) p ≫ i) (second (i ≫ a) p)
    (by rw [Category.assoc,(fiberProductSquare _ _).w])
  id _ := by apply over_ext <;> rfl
  comp _ _ _ := rfl
  over _ _ := rfl
  pb a i b z h := by
    let t := pairOver (f := i ≫ a) (g := p) b (z ≫ second a p) (by
      rw [Category.assoc,← (fiberProductSquare a p).w,← Category.assoc z,h,Category.assoc])
    refine ⟨t,⟨rfl,over_ext h.symm rfl⟩,?_⟩
    intro u hu
    exact over_ext hu.1 (congrArg (· ≫ second a p) hu.2)

def onFibers (p : X ⟶ A) (q : Y ⟶ A) (r : X ⟶ Y) (hr : r ≫ q = p) :
    Bundle.Map (fibers p) (fibers q) where
  app a := pairOver (first a p) (second a p ≫ r)
    (by erw [Category.assoc,hr,(fiberProductSquare _ _).w]; rfl)
  nat _ _ := rfl

theorem weakOnFibers [C.Quasicategory] (i : A ⟶ C) (f : J ⟶ C)
    (c : Vertex (Mot.cocones f)) (D : ComparisonData i f c)
    (h : ∀ a, WeakEquivalence (D.component a)) (a : T ⟶ A) :
    WeakEquivalence ((onFibers _ _ D.restrict D.over).app a) := by
  apply Bundle.Map.weak
  intro n b
  let x := b.app _ (zero n)
  let F := atObject i f x
  let G : mappingSpace (i.app _ x) c.val.1 ⟶ elements i c.val.1 :=
    pack (SSet.const x) (forgetEndpoints _ _)
      (by rw [const_comp]; exact (MappingUniversal.mem (𝟙 _)).1)
      (by rw [comp_const]; exact (MappingUniversal.mem (𝟙 _)).2)
  have hf := firstTests _ (totalBack i f) b F (atObjectObj i f x)
    (fun z e => atObjectUniversal i f x z e)
  have hg := firstTests _ (elementsBack i c.val.1) b G rfl (by
    intro T z e
    obtain ⟨s,t⟩ := endsOf z
    rw [e,const_comp] at s
    rw [comp_const] at t
    refine ⟨restrictTo _ s t,over_ext e.symm rfl,fun u hu => ?_⟩
    exact mapExt (congrArg (· ≫ arrows i _) hu))
  have eq : D.component x ≫ G = F ≫ D.restrict := by
    apply over_ext
    · change D.component x ≫ SSet.const x = (F ≫ D.restrict) ≫ objects i c.val.1
      rw [comp_const,Category.assoc,D.over]; rfl
    · rfl
  apply (testsWeak _).mp
  intro K _
  erw [← Function.Bijective.of_comp_iff' (hf K),← pullComp]
  have e : pairOver (f := b) (g := obj i f) (SSet.const (zero n)) F
        ((const_comp _ _).trans (atObjectObj i f x).symm) ≫ (onFibers _ _ D.restrict D.over).app b =
      D.component x ≫ pairOver (f := b) (g := objects i c.val.1) (SSet.const (zero n)) G
        ((const_comp _ _).trans (show G ≫ objects i c.val.1 = SSet.const x from rfl).symm) := by
    apply over_ext
    · exact (comp_const (D.component x) (zero n)).symm
    · exact eq.symm
  erw [e]
  exact (((testsWeak _).mpr (h x)).comp hg) K

/-- Remaining mapping-space test for a map universally weak over the base. -/
def SectionTest : Prop :=
  ∀ {A X Y E : SSet.{u}} [E.Quasicategory] (p : X ⟶ A) (q : Y ⟶ A)
    (r : X ⟶ Y) (hr : r ≫ q = p),
    (∀ {T : SSet.{u}} (a : T ⟶ A), WeakEquivalence ((onFibers p q r hr).app a)) →
    ∀ g : A ⟶ E, RestrictionTest r (q ≫ g)

theorem objectDescent (test : SectionTest.{u}) : ObjectDescent.{u} := by
  intro A C E J _ _ i f c D h
  exact test _ _ D.restrict D.over (fun a => weakOnFibers i f c D h a)

end Objects

namespace Transformations
open Border Descent
open HomotopicalAlgebra (Fibration)
variable {A B C D E K L J T U V : SSet.{u}}

abbrev To (h : K ⟶ E) (y : Vertex E) :=
  mappingSpace (Named h) ((diagonal K E).app _ y)

variable {h : K ⟶ E} {g : L ⟶ E} {y : Vertex E}

def family (a : T ⟶ To h y) : T ⟶ Mapping K (Arr E) :=
  curry (swap (a ≫ forgetEndpoints _ _))

lemma ext {a b : T ⟶ To h y} (e : family a = family b) : a = b :=
  mapExt (swapInj (curry_injective e))

lemma ends (a : T ⟶ To h y) :
    family a ≫ (ihom K).map (src E) = SSet.const (Named h) ∧
    family a ≫ (ihom K).map (tgt E) = SSet.const ((diagonal K E).app _ y) := by
  constructor
  · apply uncurry_injective
    rw [uncurry_natural_right,family,uncurry_curry,src,swapEnd]
    exact congrArg uncurry (mem a).1
  · apply uncurry_injective
    rw [uncurry_natural_right,family,uncurry_curry,tgt,swapEnd]
    exact congrArg uncurry (mem a).2

lemma realize (b : T ⟶ Mapping K (Arr E))
    (s : b ≫ (ihom K).map (src E) = SSet.const (Named h))
    (t : b ≫ (ihom K).map (tgt E) = SSet.const ((diagonal K E).app _ y)) :
    ∃ a : T ⟶ To h y, family a = b := by
  obtain ⟨a,w⟩ := swapSurj (uncurry b)
  have hs : a ≫ src _ = SSet.const (Named h) := by
    apply uncurry_injective
    rw [src,← swapEnd,w,← uncurry_natural_right]; exact congrArg uncurry s
  have ht : a ≫ tgt _ = SSet.const ((diagonal K E).app _ y) := by
    apply uncurry_injective
    rw [tgt,← swapEnd,w,← uncurry_natural_right]; exact congrArg uncurry t
  exact ⟨restrictTo a hs ht,(congrArg curry w).trans (curry_uncurry b)⟩

def restrict (r : L ⟶ K) (w : r ≫ h = g) (y : Vertex E) : To h y ⟶ To g y :=
  restrictTo (forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre r).app E))
    (by
      have s := (mem (𝟙 (To h y))).1
      rw [Category.id_comp] at s
      rw [src,ev,show forgetEndpoints _ _ ≫ evalAt _ 1 0 = _ from s,const_comp,namedPre,w])
    (by
      have t := (mem (𝟙 (To h y))).2
      rw [Category.id_comp] at t
      rw [tgt,ev,show forgetEndpoints _ _ ≫ evalAt _ 1 1 = _ from t,const_comp,preDiagApp])

lemma familyRestrict (a : T ⟶ To h y) (r : L ⟶ K) (w : r ≫ h = g) :
    family (a ≫ restrict r w y) = family a ≫ (MonoidalClosed.pre r).app _ := by
  apply uncurry_injective
  rw [uncurry_pre_app,family,family,uncurry_curry,uncurry_curry,← swapPre]
  rfl

lemma inducedIff (p : C ⟶ D) (x z : Vertex C) (u v : Vertex D)
    (a : mappingSpace x z ⟶ mappingSpace u v)
    (e : a ≫ forgetEndpoints u v = forgetEndpoints x z ≫ act p)
    (l : p.app _ x = u) (r : p.app _ z = v)
    (P : ∀ {X : SSet.{u}}, (mappingSpace x z ⟶ X) → Prop) :
    P a ↔ P (onMaps p x z) := by
  subst u v
  rw [show a = onMaps p x z from mapExt e]

lemma weakIff (r : L ⟶ K) (w : r ≫ h = g) (y : Vertex E) :
    WeakEquivalence (restrict r w y) ↔ WeakEquivalence
      (onMaps ((MonoidalClosed.pre r).app E) (Named h) ((diagonal K E).app _ y)) :=
  inducedIff _ _ _ _ _ _ rfl ((namedPre r h).trans (congrArg Named w)) (preDiagApp r y)
    (fun f => WeakEquivalence f)

structure Diagram (F : Bundle B) (E : SSet.{u}) where
  val : ∀ {K : SSet.{u}} (a : K ⟶ B), F.val a ⟶ E
  nat : ∀ {K L : SSet.{u}} (a : K ⟶ B) (i : L ⟶ K), F.inc a i ≫ val a = val (i ≫ a)

variable {F : Bundle B} (d : Diagram F E) (y : Vertex E)

def system : DiagramOn B where
  obj a := To (d.val a) y
  res a i := restrict _ (d.nat a i) y
  rid a := by
    apply ext
    rw [← Category.id_comp (restrict _ _ _),familyRestrict,F.id]
    erw [MonoidalClosed.pre_id]; rfl
  rcomp a i j := by
    apply ext
    rw [familyRestrict,← Category.id_comp (restrict _ (d.nat a i) _),familyRestrict,
      ← Category.id_comp (restrict _ (d.nat a (j ≫ i)) _),familyRestrict,
      ← F.comp,pre_map]; rfl

lemma sheaf : Sheaf (system d y) where
  sep := by
    intro K T a p q e
    apply ext
    apply (F.sheaf (Arr E)).sep a
    intro n s
    exact (familyRestrict p _ (d.nat a s)).symm.trans
      ((congrArg family (e n s)).trans (familyRestrict q _ (d.nat a s)))
  glue := by
    intro K T a p e
    obtain ⟨z,hz⟩ := (F.sheaf (Arr E)).glue (T := T) a
      (fun n s => family (p n s)) (by
        intro m n i s
        exact (familyRestrict (p n s) _ (d.nat (s ≫ a) (stdSimplex.map i))).symm.trans
          (congrArg family (e i s)))
    change T ⟶ Mapping (F.val a) (Arr E) at z
    have check (k : Arr E ⟶ E) (x : Vertex (Mapping (F.val a) E))
        (h : ∀ n (s : stdSimplex.obj n ⟶ K),
          family (p n s) ≫ (ihom _).map k =
            SSet.const (((MonoidalClosed.pre (F.inc a s)).app E).app _ x)) :
        z ≫ (ihom _).map k = SSet.const x := by
      apply (F.sheaf E).sep a
      intro n s
      change (z ≫ _) ≫ (MonoidalClosed.pre (F.inc a s)).app E =
        SSet.const x ≫ (MonoidalClosed.pre (F.inc a s)).app E
      rw [const_comp,← h]
      have u : z ≫ (MonoidalClosed.pre (F.inc a s)).app _ = family (p n s) := hz n s
      rw [← u,Category.assoc,Category.assoc z,(MonoidalClosed.pre (F.inc a s)).naturality k]
    obtain ⟨q,hq⟩ := realize z (h := d.val a) (y := y)
      (check _ _ (by intro n s; rw [namedPre,d.nat]; exact (ends _).1))
      (check _ _ (by intro n s; rw [preDiagApp]; exact (ends _).2))
    refine ⟨q,fun n s => ext ?_⟩
    exact (familyRestrict q _ (d.nat a s)).trans
      ((congrArg (· ≫ (MonoidalClosed.pre (F.inc a s)).app _) hq).trans (hz n s))

namespace Fib
open Pointwise.Dec
variable (p : C ⟶ D) [InnerFibration p]

lemma inner (x z : Vertex C) : InnerFibration (onMaps p x z) := by
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι p
  let P : Arr C ⟶ Q.pt := Q.π
  let l : Q.pt ⟶ Mapping Border.bd C := Q.fst
  let r : Q.pt ⟶ Arr D := Q.snd
  have : InnerFibration P := SSet.innerFibration_pullbackObjObjπ Q
  have pl : P ≫ l = (MonoidalClosed.pre ∂Δ[1].ι).app C := Q.π_fst
  have pr : P ≫ r = act p := Q.π_snd
  constructor
  intro U T j hj
  refine ⟨fun {a b} w => ?_⟩
  let B := pairEnds (SSet.const (X := T) x) (SSet.const z)
  let d := b ≫ forgetEndpoints _ _
  have hb : B ≫ (ihom Border.bd).map p = d ≫ (MonoidalClosed.pre ∂Δ[1].ι).app D := by
    unfold B
    rw [pairPost,const_comp,const_comp]
    exact ((pairIff _ _ _).mpr (mem b)).symm
  let v := Q.isPullback.lift _ _ hb
  have vl : v ≫ l = B := Q.isPullback.lift_fst _ _ _
  have vr : v ≫ r = d := Q.isPullback.lift_snd _ _ _
  have : HasLiftingProperty j P := mem_innerFibrations P _ hj
  have sq : CommSq (a ≫ forgetEndpoints _ _) j P v := by
    constructor
    apply Q.hom_ext
    · change _ ≫ l = _ ≫ l
      rw [Category.assoc,pl,Category.assoc j,vl]
      unfold B
      rw [pairPre,comp_const,comp_const]
      exact (pairIff _ _ _).mpr (mem a)
    · change _ ≫ r = _ ≫ r
      rw [Category.assoc,pr,Category.assoc j,vr,Category.assoc,← onMaps_eq,← Category.assoc,w.w]
      rfl
  obtain ⟨s,t⟩ := (pairIff (SSet.const x) (SSet.const z) sq.lift).mp
    (by rw [← pl,← Category.assoc,sq.fac_right,vl])
  refine ⟨⟨restrictTo sq.lift s t,mapExt sq.fac_left,mapExt ?_⟩⟩
  change sq.lift ≫ act p = d
  rw [← pr,← Category.assoc,sq.fac_right,vr]
open Contraction
variable [C.Quasicategory] [D.Quasicategory]
omit [C.Quasicategory] [D.Quasicategory] in
lemma spine (a b : T ⟶ Arr C) (t : T ⟶ Tri D) (h : a ≫ tgt C = b ≫ src C)
    (w : t ≫ edgeRestriction D 2 = a ≫ act p) (k : t ≫ edgeRestriction D 0 = b ≫ act p) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = a ∧ z ≫ edgeRestriction C 0 = b ∧
      z ≫ (ihom Δ[2]).map p = t := by
  obtain ⟨z,l,r,s⟩ := lift21 ((ihom T).map p) ((Pointwise.flip T D 2).symm t)
    ((Pointwise.flip T C 1).symm b) ((Pointwise.flip T C 1).symm a) ((endpoint_iff a b 0 1).mpr h).symm
    (by rw [← flip_map,face_flip,k]) (by rw [← flip_map,face_flip,w])
  refine ⟨Pointwise.flip T C 2 z,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [flip_map,Equiv.symm_apply_apply,s]

lemma outside (i : Fin 2) (a b : T ⟶ Arr C) (t : T ⟶ Tri D)
    (h : a ≫ evalAt C 1 i = b ≫ evalAt C 1 i) (ha : Good ((Pointwise.flip T C 1).symm a))
    (w : t ≫ edgeRestriction D (sideIndex i) = a ≫ act p)
    (k : t ≫ edgeRestriction D 1 = b ≫ act p) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C (sideIndex i) = a ∧
      z ≫ edgeRestriction C 1 = b ∧ z ≫ (ihom Δ[2]).map p = t := by
  fin_cases i
  · obtain ⟨z,l,r,s⟩ := relativeTwo ((ihom T).map p) _ ((Pointwise.flip T C 1).symm b)
      ha ((endpoint_iff b a 1 1).mpr h.symm) ((Pointwise.flip T D 2).symm t)
      (by rw [← flip_map,face_flip]; exact congrArg _ w)
      (by rw [← flip_map,face_flip,k])
    refine ⟨Pointwise.flip T C 2 z,?_,?_,?_⟩
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply]; exact l
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
    · apply (Pointwise.flip _ _ 2).symm.injective; rw [flip_map,Equiv.symm_apply_apply,s]
  · obtain ⟨z,l,r,s⟩ := relativeRight ((ihom T).map p) _ ((Pointwise.flip T C 1).symm b)
      ha ((endpoint_iff b a 0 0).mpr h.symm) ((Pointwise.flip T D 2).symm t)
      (by rw [← flip_map,face_flip]; exact congrArg _ w)
      (by rw [← flip_map,face_flip,k])
    refine ⟨Pointwise.flip T C 2 z,?_,?_,?_⟩
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply]; exact l
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
    · apply (Pointwise.flip _ _ 2).symm.injective; rw [flip_map,Equiv.symm_apply_apply,s]

open Square

omit [C.Quasicategory] [D.Quasicategory] [InnerFibration p] in
lemma triMap (w : T ⟶ Arr (Arr C)) (i : Fin 2) :
    tri (w ≫ act (act p)) i = tri w i ≫ (ihom Δ[2]).map p := by
  apply uncurry_injective
  rw [uncurry_natural_right,tri,tri,uncurry_curry,uncurry_curry,raw,raw,act,
    uncurry_natural_right,act,uncurry_natural_right,Category.assoc,Category.assoc]

lemma square (i : Fin 2) (e : T ⟶ Arr C) (w : T ⟶ Arr (Arr D))
    (l : w ≫ act (src D) = still (e ≫ src C) ≫ act p)
    (r : w ≫ act (tgt D) = still (e ≫ tgt C) ≫ act p)
    (h : w ≫ evalAt _ 1 i = e ≫ act p) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ act (src C) = still (e ≫ src C) ∧
      z ≫ act (tgt C) = still (e ≫ tgt C) ∧ z ≫ evalAt _ 1 i = e ∧ z ≫ act (act p) = w := by
  fin_cases i
  · obtain ⟨a,a₂,a₀,aw⟩ := spine p e (still (e ≫ tgt C)) (tri w 0)
      (stillEnd _ 0).symm ((bottom w).trans h) ((right w).trans r)
    obtain ⟨v,v₂,v₁,vw⟩ := outside p 0 (still (e ≫ src C)) (a ≫ edgeRestriction C 1)
      (tri w 1) (by rw [stillEnd,show evalAt C 1 0 = src C from rfl,(faceEnds a).1,a₂])
      (Elements.stillFrozen _).good ((left w).trans l)
      (by rw [← seam,← aw]; exact postFace _ _ _)
    obtain ⟨z,o,k⟩ := Square.glue a v v₁.symm
    refine ⟨z,by rw [← Square.left,k]; exact v₂,by rw [← Square.right,o,a₀],
      by change z ≫ src _ = _; rw [← Square.bottom,o,a₂],?_⟩
    apply Square.ext <;> rw [triMap]
    · rw [o,aw]
    · rw [k,vw]
  · obtain ⟨a,a₂,a₀,aw⟩ := spine p (still (e ≫ src C)) e (tri w 1)
      (stillEnd _ 1) ((left w).trans l) ((top w).trans h)
    obtain ⟨v,v₀,v₁,vw⟩ := outside p 1 (still (e ≫ tgt C)) (a ≫ edgeRestriction C 1)
      (tri w 0) (by rw [stillEnd,show evalAt C 1 1 = tgt C from rfl,(faceEnds a).2.1,a₀])
      (Elements.stillFrozen _).good ((right w).trans r)
      (by rw [seam,← aw]; exact postFace _ _ _)
    obtain ⟨z,o,k⟩ := Square.glue v a v₁
    refine ⟨z,by rw [← Square.left,k,a₂],by rw [← Square.right,o]; exact v₀,
      by change z ≫ tgt _ = _; rw [← Square.top,k,a₀],?_⟩
    apply Square.ext <;> rw [triMap]
    · rw [o,vw]
    · rw [k,aw]

lemma one (x y : Vertex C) (i : Fin 2) : HasLiftingProperty Λ[1,i].ι (onMaps p x y) := by
  refine ⟨fun {a b} sq => ?_⟩
  let H := (Λ[1,i] : SSet.{u})
  let e := a ≫ forgetEndpoints _ _
  let d := b ≫ forgetEndpoints _ _
  let w := curry (fst Δ[1] H ≫ d)
  have sides (k : Fin 2) (z : Vertex C) (s : e ≫ evalAt C 1 k = SSet.const z)
      (t : d ≫ evalAt D 1 k = SSet.const (p.app _ z)) :
      w ≫ act (evalAt D 1 k) = still (e ≫ evalAt C 1 k) ≫ act p := by
    rw [s,stillPost,const_comp]
    apply uncurry_injective
    unfold w still
    rw [act,uncurry_natural_right,uncurry_curry,uncurry_curry,Category.assoc,t,comp_const,comp_const]
  have endW : w ≫ evalAt _ 1 i = e ≫ act p := by
    unfold w e d
    rw [← end_uncurry,uncurry_curry,← Category.assoc,Category.assoc a,← onMaps_eq,← Category.assoc a,sq.w,Category.assoc]
    have u : Mot.MappingCore.atEnd i H ≫ fst Δ[1] H = Λ[1,i].ι := by
      ext m z
      exact (horn_val i z).symm
    rw [← Category.assoc,u,Category.assoc Λ[1,i].ι b]
  obtain ⟨z,l,r,k,m⟩ := square p i e w (sides 0 x (mem a).1 (mem b).1)
    (sides 1 y (mem a).2 (mem b).2) endW
  let j := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (hornPoint i))
  have ends (q : Fin 2) (v : Vertex C) (s : e ≫ evalAt C 1 q = SSet.const v)
      (t : z ≫ act (evalAt C 1 q) = still (e ≫ evalAt C 1 q)) :
      (j ≫ uncurry z) ≫ evalAt C 1 q = SSet.const v := by
    rw [Category.assoc,← uncurry_natural_right,show (ihom Δ[1]).map _ = act (evalAt C 1 q) from rfl,
      t,s,still,uncurry_curry,comp_const,comp_const]
  let c := restrictTo (j ≫ uncurry z) (ends 0 x (mem a).1 l) (ends 1 y (mem a).2 r)
  have hj : Λ[1,i].ι ≫ j = Mot.MappingCore.atEnd i H := by
    apply CartesianMonoidalCategory.hom_ext
    · ext m v; exact horn_val i v
    · ext n v
      apply Subtype.ext
      exact (horn_val i _).trans (horn_val i _).symm
  refine ⟨⟨c,mapExt ?_,mapExt ?_⟩⟩
  · change Λ[1,i].ι ≫ j ≫ uncurry z = e
    rw [← Category.assoc,hj,end_uncurry,k]
  · change (j ≫ uncurry z) ≫ act p = d
    rw [Category.assoc,← uncurry_natural_right,show (ihom Δ[1]).map _ = act (act p) from rfl,m]
    unfold w
    rw [uncurry_curry,← Category.assoc]
    exact Category.id_comp _

theorem fibration (x y : Vertex C) : Fibration (onMaps p x y) := by
  have := mappingKan x y
  have := mappingKan (p.app _ x) (p.app _ y)
  have := inner p x y
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨i⟩⟩ := hi
  cases n with
  | zero => exact one p x y i
  | succ n => exact hlp (allHorns _ (map_good x y) i)

end Fib

lemma regular [E.Quasicategory] : Regular (system d y) := by
  constructor
  · intro K a
    exact mappingKan _ _
  · intro K L a i _
    have := F.mono a i
    exact (inducedIff ((MonoidalClosed.pre (F.inc a i)).app E) _ _ _ _
      (restrict _ (d.nat a i) y) rfl
      ((namedPre _ _).trans (congrArg Named (d.nat a i))) (preDiagApp _ y)
      (fun f => Fibration f)).mpr (Fib.fibration _ _ _)

variable {G : Bundle B} (c : Diagram G E) (r : Bundle.Map F G)
  (hr : ∀ {K : SSet.{u}} (a : K ⟶ B), r.app a ≫ c.val a = d.val a)

def comparison (hr : ∀ {K : SSet.{u}} (a : K ⟶ B), r.app a ≫ c.val a = d.val a) :
    Descent.Comparison (system c y) (system d y) where
  map a := restrict _ (hr a) y
  sq a i := by
    apply ext
    change family (restrict _ (hr a) y ≫ restrict _ (d.nat a i) y) =
      family (restrict _ (c.nat a i) y ≫ restrict _ (hr (i ≫ a)) y)
    rw [familyRestrict,familyRestrict,← Category.id_comp (restrict _ (hr a) _),
      ← Category.id_comp (restrict _ (c.nat a i) _),familyRestrict,familyRestrict,
      Category.assoc,Category.assoc]
    have e := congrArg (fun t => (MonoidalClosed.pre t).app (Arr E)) (r.nat a i)
    rw [pre_map,pre_map] at e
    exact congrArg (_ ≫ ·) e.symm

include hr in
lemma bySimplex [E.Quasicategory] (w : ∀ n (b : Δ[n] ⟶ B), RestrictionTest (r.app b) (c.val b))
    (a : J ⟶ B) : RestrictionTest (r.app a) (c.val a) := by
  intro z
  apply (weakIff _ (hr a) z).mp
  exact Descent.descent (comparison d z c r hr) (sheaf c z) (sheaf d z)
    (regular c z) (regular d z) (fun n b => (weakIff _ (hr b) z).mpr (w n b z)) a

lemma restrictComp {f : J ⟶ E} (r : L ⟶ K) (s : J ⟶ L)
    (w : r ≫ h = g) (u : s ≫ g = f) (v : (s ≫ r) ≫ h = f) :
    restrict r w y ≫ restrict s u y = restrict (s ≫ r) v y := by
  apply ext
  rw [familyRestrict,← Category.id_comp (restrict r w _),familyRestrict,
    ← Category.id_comp (restrict (s ≫ r) v _),familyRestrict,pre_map]; rfl

lemma restrictId (r : K ⟶ K) (w : r ≫ h = h) (e : r = 𝟙 _) :
    restrict r w y = 𝟙 _ := by
  apply ext
  rw [← Category.id_comp (restrict _ _ _),familyRestrict,e]
  erw [MonoidalClosed.pre_id]; rfl

lemma restrictIso (r : L ⟶ K) (w : r ≫ h = g) (s : K ⟶ L)
    (l : r ≫ s = 𝟙 _) (m : s ≫ r = 𝟙 _) : Tests (restrict r w y) := by
  have u : s ≫ g = h := by rw [← w,← Category.assoc,m,Category.id_comp]
  have e : restrict r w y ≫ restrict s u y = 𝟙 _ :=
    (restrictComp y r s w u (by rw [m,Category.id_comp])).trans (restrictId y _ _ m)
  have e' : restrict s u y ≫ restrict r w y = 𝟙 _ :=
    (restrictComp y s r u w (by rw [l,Category.id_comp])).trans (restrictId y _ _ l)
  intro T _
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨pull (restrict s u y) T,?_,?_⟩
  · intro x
    induction x using Quot.inductionOn with
    | _ b => exact congrArg (Quot.mk _) (show restrict s u y ≫ restrict r w y ≫ b = b by
        rw [← Category.assoc,e',Category.id_comp])
  · intro x
    induction x using Quot.inductionOn with
    | _ b => exact congrArg (Quot.mk _) (show restrict r w y ≫ restrict s u y ≫ b = b by
        rw [← Category.assoc,e,Category.id_comp])

open Objects
variable {X Y : SSet.{u}}

def over (p : X ⟶ A) (f : A ⟶ E) : Diagram (fibers p) E where
  val a := first a p ≫ a ≫ f
  nat _ _ := rfl

lemma projIso (p : X ⟶ A) (f : A ⟶ E) :
    Tests (restrict (second (𝟙 A) p)
      (show second (𝟙 A) p ≫ p ≫ f = (over p f).val (𝟙 A) by
        change _ = first (𝟙 A) p ≫ 𝟙 A ≫ f
        rw [← Category.assoc,← (fiberProductSquare _ _).w,Category.assoc]) y) := by
  apply restrictIso y _ _ (pairOver (f := 𝟙 A) (g := p) p (𝟙 _) rfl)
  · apply over_ext
    · exact (fiberProductSquare (𝟙 A) p).w.symm
    · rfl
  · rfl

def SimplexTest : Prop :=
  ∀ {A X Y E : SSet.{u}} [E.Quasicategory] (p : X ⟶ A) (q : Y ⟶ A)
    (r : X ⟶ Y) (hr : r ≫ q = p),
    (∀ {T : SSet.{u}} (a : T ⟶ A), WeakEquivalence ((onFibers p q r hr).app a)) →
    ∀ (f : A ⟶ E) (n : ℕ) (b : Δ[n] ⟶ A),
      RestrictionTest ((onFibers p q r hr).app b) ((over q f).val b)

theorem sectionTest (simplex : SimplexTest.{u}) : SectionTest.{u} := by
  intro A X Y E _ p q r l w f
  let R := onFibers p q r l
  let m := R.app (𝟙 A)
  have hm : ∀ {T : SSet.{u}} (a : T ⟶ A), R.app a ≫ (over q f).val a = (over p f).val a :=
    fun a => rfl
  have e := bySimplex (over p f) (over q f) R hm (simplex p q r l w f) (𝟙 A)
  intro z
  have rr : r ≫ q ≫ f = p ≫ f := by rw [← Category.assoc,l]
  have side (Z : SSet.{u}) (t : Z ⟶ A) :
      second (𝟙 A) t ≫ t ≫ f = (over t f).val (𝟙 A) := by
    change _ = first (𝟙 A) t ≫ 𝟙 A ≫ f
    rw [← Category.assoc,← (fiberProductSquare _ _).w,Category.assoc]
  have hw : Tests (restrict m (hm _) z) := (testsWeak _).mpr ((weakIff _ _ _).mpr (e z))
  apply (weakIff r rr z).mp
  apply (testsWeak _).mp
  apply Tests.cancel (projIso z p f)
  have full : (second (𝟙 A) p ≫ r) ≫ q ≫ f = (over p f).val (𝟙 A) := by
    rw [Category.assoc,rr,side]
  rw [restrictComp z r _ rr (side X p) full]
  have half : (m ≫ second (𝟙 A) q) ≫ q ≫ f = (over p f).val (𝟙 A) := full
  have a := (projIso z q f).comp hw
  erw [restrictComp z _ m (side Y q) (hm _) half] at a
  exact a

lemma familyPre (a : T ⟶ To h y) (j : U ⟶ T) :
    family (j ≫ a) = j ≫ family a := by
  apply uncurry_injective
  rw [family,family,uncurry_natural_left,uncurry_curry,uncurry_curry,Category.assoc,swapLeft]

section Constant
variable (x : Vertex E) (e : h = SSet.const x)

def constantMap (e : h = SSet.const x) : To h y ⟶ Mapping K (mappingSpace x y) :=
  let a := family (𝟙 (To h y))
  curry (restrictTo (uncurry a)
    (by
      rw [← uncurry_natural_right]
      have w := (ends (𝟙 (To h y))).1
      rw [congrArg Named e,← diagonalNamed] at w
      exact (congrArg uncurry w).trans (frozenEq _ _ _))
    (by rw [← uncurry_natural_right]; exact (congrArg uncurry (ends (𝟙 (To h y))).2).trans
          (frozenEq _ _ _)))

lemma constantEq (e : h = SSet.const x) (a : T ⟶ To h y) :
    (a ≫ constantMap y x e) ≫ (ihom K).map (forgetEndpoints x y) = family a := by
  have b : constantMap y x e ≫ (ihom K).map (forgetEndpoints x y) = family (𝟙 _) := by
    apply uncurry_injective
    rw [uncurry_natural_right,constantMap,uncurry_curry]
    rfl
  rw [Category.assoc,b,← familyPre,Category.comp_id]

lemma constantTests (e : h = SSet.const x) : Tests (constantMap y x e) := by
  have : Mono (constantMap y x e) := by
    constructor
    intro T a b w
    apply ext
    rw [← constantEq y x e a,w,constantEq]
  apply testsTrivial
  intro U T j _
  refine ⟨fun {a b} w => ?_⟩
  let d := b ≫ (ihom K).map (forgetEndpoints x y)
  obtain ⟨q,hq⟩ := realize d (h := h) (y := y)
    (by
      apply uncurry_injective
      unfold d
      rw [uncurry_natural_right,uncurry_natural_right,e,← diagonalNamed]
      exact (mem (uncurry b)).1.trans (frozenEq K T x).symm)
    (by
      apply uncurry_injective
      unfold d
      rw [uncurry_natural_right,uncurry_natural_right]
      exact (mem (uncurry b)).2.trans (frozenEq K T y).symm)
  have r : q ≫ constantMap y x e = b := by
    apply uncurry_injective
    apply mapExt
    rw [← uncurry_natural_right,← uncurry_natural_right,constantEq,hq]
  exact ⟨⟨q,(cancel_mono (constantMap y x e)).mp (by rw [Category.assoc,r,w.w]),r⟩⟩

lemma constant [E.Quasicategory] (r : L ⟶ K) (hr : WeakEquivalence r)
    (e : h = SSet.const x) : RestrictionTest r h := by
  intro z
  have l : r ≫ h = SSet.const x := by rw [e,comp_const]
  apply (weakIff _ l z).mp
  apply (testsWeak _).mp
  apply Tests.cancel (constantTests z x (h := SSet.const x) rfl)
  have w : restrict r l z ≫ constantMap z x rfl =
      constantMap z x e ≫ (MonoidalClosed.pre r).app _ := by
    apply uncurry_injective
    apply mapExt
    rw [← uncurry_natural_right,← uncurry_natural_right,constantEq,← Category.id_comp (restrict _ _ _),
      familyRestrict,Category.assoc,← (MonoidalClosed.pre r).naturality,
      ← Category.assoc,← Category.id_comp (constantMap z x e),constantEq]
  rw [w]
  have := mappingKan x z
  exact (constantTests z x e).comp ((testsWeak _).mpr (MappingTest.preWeak r hr _))

end Constant

def RelativeStep : Prop :=
  ∀ {A X Y E : SSet.{u}} [E.Quasicategory] (p : X ⟶ A) (q : Y ⟶ A)
    (r : X ⟶ Y) (hr : r ≫ q = p)
    (f : A ⟶ E) (n : ℕ) (b : Δ[n] ⟶ A),
    let R := onFibers p q r hr
    RestrictionTest (R.app (∂Δ[n].ι ≫ b)) ((over q f).val (∂Δ[n].ι ≫ b)) →
    (∀ z : Vertex E, RestrictionTest (R.app b) (SSet.const z)) →
    (∀ z : Vertex E, RestrictionTest (R.app (∂Δ[n].ι ≫ b)) (SSet.const z)) →
    RestrictionTest (R.app b) ((over q f).val b)

theorem simplexTest (step : RelativeStep.{u}) : SimplexTest.{u} := by
  intro A X Y E _ p q r hr w f
  let R := onFibers p q r hr
  let c := over q f
  let d := over p f
  have h : ∀ {T : SSet.{u}} (a : T ⟶ A), R.app a ≫ c.val a = d.val a := fun _ => rfl
  have both : ∀ n (b : Δ[n] ⟶ A), RestrictionTest (R.app b) (c.val b) ∧
      RestrictionTest (R.app (∂Δ[n].ι ≫ b)) (c.val (∂Δ[n].ι ≫ b)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b
      have boundaryTest : RestrictionTest (R.app (∂Δ[n].ι ≫ b)) (c.val (∂Δ[n].ι ≫ b)) := by
        intro y
        apply (weakIff _ (h _) y).mp
        apply glueWeak (comparison d y c R h) (sheaf c y) (sheaf d y) (regular c y) (regular d y)
        intro m x
        let a := SSet.yonedaEquiv.symm x.val ≫ ∂Δ[n].ι ≫ b
        have e := ih m (SSet.dim_lt_of_nonDegenerate _ x n) a
        exact ⟨(weakIff _ (h a) y).mpr (e.1 y),(weakIff _ (h _) y).mpr (e.2 y)⟩
      exact ⟨step p q r hr f n b boundaryTest (fun z => constant z _ (w b) rfl)
        (fun z => constant z _ (w (∂Δ[n].ι ≫ b)) rfl),boundaryTest⟩
  exact fun n b => (both n b).1

end Transformations

theorem objectDescentOfStep (step : Transformations.RelativeStep.{u}) : ObjectDescent.{u} :=
  Objects.objectDescent (Transformations.sectionTest (Transformations.simplexTest step))

end Restriction
end GeoVolumeTwo.MotYonedaFree
