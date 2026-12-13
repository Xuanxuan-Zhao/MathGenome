import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredBoundaryDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredTails

/-!
# Descent of point tests for cones

A map to the raw limit is tested on boundary squares. The canonical triangle
of a point of the apex supplies an arrow between cones. After applying the
reduced power, extend these arrows over a simplex of source cones and project
back to the apex. The projection has trivial fibers in the relative lifting
sense, so the resulting homotopy of legs is fixed on the entire boundary.

The comparison for the powered standard cone is a weak equivalence by the
section calculation in MotFilteredTails. Reflecting the homotopy through that
comparison leaves only finite tests of maps into ordinary reduced powers.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotMappingEnriched MotMappingExistence
open MotMappingExistence.Crossing MotMappingLimits Mot.MappingUniversal SSet
open Pointwise Comparison MotMappingPointwise
namespace Descent
open HomotopicalAlgebra MotKan
variable {A B E S : SSet.{u}}

/-- Reflect a homotopy relative to a monomorphism through a weak equivalence. -/
lemma reflectPath [E.KanComplex] [S.KanComplex] (p : E ⟶ S) (hp : WeakTest p)
    (i : A ⟶ B) [Mono i] (a b : B ⟶ E) (c : A ⟶ E)
    (ha : i ≫ a = c) (hb : i ≫ b = c)
    (H : B ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = a ≫ p) (h₁ : ι₁ ≫ H = b ≫ p)
    (hc : (i ▷ _) ≫ H = fst _ _ ≫ c ≫ p) :
    ∃ K : B ⊗ Δ[1] ⟶ E, ι₀ ≫ K = a ∧ ι₁ ≫ K = b ∧ (i ▷ _) ≫ K = fst _ _ ≫ c := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let q := (MorphismProperty.functorialFactorizationData anodyneExtensions
    (fibrations SSet.{u})).factorizationData p
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht : Trivial q.p := (MotKan.boundary _).mp ((fibers _).2.mpr
    ((homotopyFibers q.i q.p q.hi).2.mpr (by rw [q.fac]; exact weak_of_boundary _ hp)))
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  let v := Functor.PullbackObjObj.ofHasPullback internalHom i q.p
  have : HasLiftingProperty t.ι q.p := by
    rw [internalHomAdjunction₂.hasLiftingProperty_iff _ v]
    exact (MotKan.boundary _).mpr ((MotKan.restriction i q.p v).2 (.inr ht)) 1
  obtain ⟨G,l,r,k,_⟩ := relativePath i q.p t (a ≫ q.i) (b ≫ q.i) (c ≫ q.i) H
    (by rw [← Category.assoc,ha]) (by rw [← Category.assoc,hb])
    (by rw [Category.assoc,q.fac,h₀]) (by rw [Category.assoc,q.fac,h₁])
    (by rw [Category.assoc c,q.fac,hc])
  obtain ⟨d,_,e,_⟩ := deform q.i q.hi
  exact ⟨G ≫ d,by rw [← Category.assoc,l,Category.assoc,e,Category.comp_id],
    by rw [← Category.assoc,r,Category.assoc,e,Category.comp_id],
    by rw [← Category.assoc,k,Category.assoc,Category.assoc,e,Category.comp_id]⟩

variable (I : Type u) [SemilatticeSup I] [Nonempty I]
abbrev pow (X : Space.{u}) := space (fun _ : I => X)
def diag (X : SSet.{u}) : X ⟶ reduced (fun _ : I => X) where
  app _ := ↾Germ.const
  naturality := by intros; rfl

def point : Space.{u} := ⟨𝟙_ SSet,Pointwise.unitKan⟩

def into (Y X : Space.{u}) : SSet.uliftFunctor.{u+1,u}.obj X.val ⟶ lifted Y X :=
  uliftFunctor.map (curry (snd Y.val X.val))

lemma into_family (Y X : Space.{u}) {n : SimplexCategory} (x : X.val.obj (op n)) :
    MotMappingEnriched.family Y X ((into Y X).app _ ⟨x⟩).down =
      fst _ _ ≫ SSet.yonedaEquiv.symm x := by
  change MotMappingEnriched.family Y X ((curry (snd Y.val X.val)).app _ x) = _
  have e : SSet.yonedaEquiv.symm ((curry (snd Y.val X.val)).app _ x) =
      SSet.yonedaEquiv.symm x ≫ curry (snd Y.val X.val) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [MotMappingEnriched.family,e,uncurry_natural_left,uncurry_curry]
  rfl

variable {I}
abbrev Reps (I : Type u) [SemilatticeSup I] (A B : SSet.{u}) :=
  Rep (fun _ : I => A ⟶ B)

def pre (f : A ⟶ B) (r : Reps I B E) : Reps I A E :=
  ⟨r.start,fun i h => f ≫ r.get i h⟩

def constRep (I : Type u) [SemilatticeSup I] [Nonempty I] (f : A ⟶ B) : Reps I A B :=
  ⟨Classical.arbitrary I,fun _ _ => f⟩

lemma equalRep [A.Finite] (r s : Reps I A B)
    (e : collect (Y := fun _ : I => B) r = collect (Y := fun _ : I => B) s) :
    ∃ k, r.start ≤ k ∧ s.start ≤ k ∧ ∀ i, k ≤ i → ∀ a b, r.get i a = s.get i b := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered I Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff I).mpr inferInstance
  exact (Germ.eq r s).mp (simultaneousEquality (Y := fun _ : I => B)
    (hasCardinalLT_of_finite _ Cardinal.aleph0.{u} le_rfl) r s
    fun m x => ConcreteCategory.congr_hom (NatTrans.congr_app e m) x)

/-- Realize a simplex, a homotopy and their four restriction equations on a common tail. -/
lemma descendTest (I : Type u) [SemilatticeSup I] [Nonempty I] (p : E ⟶ S)
    (test : ∀ n (a : (∂Δ[n] : SSet) ⟶ E) (b : Δ[n] ⟶ S),
      a ≫ p = ∂Δ[n].ι ≫ b →
      ∃ (d : Δ[n] ⟶ reduced (fun _ : I => E)) (H : Δ[n] ⊗ Δ[1] ⟶ reduced (fun _ : I => S)),
        ∂Δ[n].ι ≫ d = a ≫ diag I E ∧ ι₀ ≫ H = d ≫ Tails.map (fun _ : I => p) ∧
        ι₁ ≫ H = b ≫ diag I S ∧ (∂Δ[n].ι ▷ _) ≫ H = fst _ _ ≫ a ≫ p ≫ diag I S) :
    WeakTest p := by
  intro n a b e
  obtain ⟨d,H,l,s,t,w⟩ := test n a b e
  obtain ⟨r,rfl⟩ := collectSurjective (Y := fun _ : I => E) d
  obtain ⟨u,rfl⟩ := collectSurjective (Y := fun _ : I => S) H
  let v : Reps I Δ[n] S := ⟨r.start,fun i h => r.get i h ≫ p⟩
  obtain ⟨k,hk,ak,L⟩ := equalRep (pre ∂Δ[n].ι r) (constRep I a) l
  obtain ⟨j,hj,bj,M⟩ := equalRep (pre ι₀ u) v s
  obtain ⟨m,_,cm,N⟩ := equalRep (pre ι₁ u) (constRep I b) t
  obtain ⟨o,_,do',O⟩ := equalRep (pre (∂Δ[n].ι ▷ Δ[1]) u) (constRep I (fst _ _ ≫ a ≫ p)) w
  let i := (k ⊔ j) ⊔ (m ⊔ o)
  have x : k ≤ i := le_sup_left.trans le_sup_left
  have y : j ≤ i := le_sup_right.trans le_sup_left
  have z : m ≤ i := le_sup_left.trans le_sup_right
  have q : o ≤ i := le_sup_right.trans le_sup_right
  have hr : r.start ≤ i := hk.trans x
  have hu : u.start ≤ i := hj.trans y
  exact ⟨r.get i hr,u.get i hu,L i x hr (ak.trans x),M i y hu hr,
    N i z hu (cm.trans z),O i q hu (do'.trans q)⟩

section Transport
variable {C D Q : SSet.{u}} [D.Quasicategory] [Q.KanComplex]

omit [D.Quasicategory] in
lemma trianglePost {T : SSet.{u}} (d : T ⟶ Tri C) (f : C ⟶ D) (i : Fin 3) :
    (d ≫ (ihom Δ[2]).map f) ≫ edgeRestriction D i =
    (d ≫ edgeRestriction C i) ≫ act f := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,uncurry_natural_right,act,uncurry_natural_right,
    edgeRestriction,uncurry_pre_app,Category.assoc]

/-- Contract the parameter simplex, extend at a fixed source, then cancel the contraction. -/
lemma transportBoundary (f : C ⟶ D) (b : Q ⟶ C) (c : Vertex C)
    (h : ∀ (x : Vertex Q) (n : ℕ) (e : (∂Δ[n] : SSet) ⟶ Arr C),
      e ≫ src C = SSet.const (b.app _ x) → e ≫ tgt C = SSet.const c →
      ∃ w : Δ[n] ⟶ Arr D, w ≫ src D = SSet.const (f.app _ (b.app _ x)) ∧
        w ≫ tgt D = SSet.const (f.app _ c) ∧ ∂Δ[n].ι ≫ w = e ≫ act f)
    (n : ℕ) (z : Δ[n] ⟶ Q) (e : (∂Δ[n] : SSet) ⟶ Arr C)
    (s : e ≫ src C = ∂Δ[n].ι ≫ z ≫ b) (t : e ≫ tgt C = SSet.const c)
    [C.Quasicategory] :
    ∃ g : Δ[n] ⟶ Arr D, g ≫ src D = z ≫ b ≫ f ∧
      g ≫ tgt D = SSet.const (f.app _ c) ∧ ∂Δ[n].ι ≫ g = e ≫ act f := by
  let i := ∂Δ[n].ι
  obtain ⟨k,x,l,r⟩ := contract' n z
  have v : (k ≫ act b) ≫ src C = SSet.const (b.app _ x) := by rw [src,ev,l,const_comp]
  have u : (k ≫ act b) ≫ tgt C = z ≫ b := by rw [tgt,ev,r]
  obtain ⟨d,m,p⟩ := Comparison.compose (i ≫ k ≫ act b) e (by rw [Category.assoc,u,s])
  obtain ⟨w,w₀,w₁,j⟩ := h x n (d ≫ edgeRestriction C 1)
    (by rw [(faceEnds d).1,m,Category.assoc,v,comp_const]) (by rw [(faceEnds d).2.1,p,t])
  have a : (k ≫ act (b ≫ f)) ≫ src D = w ≫ src D := by rw [src,ev,l,const_comp,w₀]; rfl
  obtain ⟨y,y₀,y₁,y₂⟩ := liftLeft i (k ≫ act (b ≫ f)) w (d ≫ (ihom Δ[2]).map f)
    a (goodAct k _) (by rw [trianglePost,m,act,act,act,Functor.map_comp,Category.assoc,Category.assoc])
    (by rw [trianglePost,j])
  refine ⟨y ≫ edgeRestriction D 0,?_,?_,?_⟩
  · rw [← (faceEnds y).2.2,y₀,tgt,ev,r]
  · rw [← (faceEnds y).2.1,y₁,w₁]
  · rw [← Category.assoc,y₂,trianglePost,p]
end Transport

section Arrows
variable {C D T U : SSet.{u}} {f g : C ⟶ D}
open Square

lemma fill (y : Vertex D) [D.Quasicategory] (eg : g = SSet.const y)
    (c : Vertex (paths f g)) (x : Vertex C) : Fill 1 c x := by
  subst g
  intro U T j _ d w s l r
  exact fillLim j (d ≫ incl 1 (foot c) x) y f _ w
    (barPair 1 c x d).1 (barPair 1 c x d).2 s l r

lemma buildArrow (y : Vertex D) (eg : g = SSet.const y)
    (c : Vertex (paths f g)) (x : Vertex C)
    (v : T ⟶ mappingSpace x (foot c)) (d : T ⟶ Tri D)
    (l : d ≫ edgeRestriction D 2 = (v ≫ forgetEndpoints _ _) ≫ act f)
    (t : d ≫ edgeRestriction D 0 = SSet.const (bar c)) :
    ∃ e : T ⟶ Arr (paths f g), e ≫ tgt _ = SSet.const c ∧
      e ≫ act (base f g) = v ≫ forgetEndpoints _ _ ∧
      tri (e ≫ act (leg f g)) 0 = deg 1 (d ≫ edgeRestriction D 1) ∧
      tri (e ≫ act (leg f g)) 1 = d ∧
      (e ≫ src _) ≫ leg f g = d ≫ edgeRestriction D 1 := by
  subst g
  let m := d ≫ edgeRestriction D 1
  have mt : m ≫ atI 1 D = SSet.const y := by
    change (d ≫ edgeRestriction D 1) ≫ tgt D = _
    rw [(faceEnds d).2.1,t,(barEnds c _).2,comp_const]
  obtain ⟨z,u,w⟩ := Square.glue (deg 1 m) d (degId 1 m 1 (.inl rfl))
  obtain ⟨p,hp⟩ := MappingUniversal.projection 1 c x
  obtain ⟨a,h,k⟩ := MappingUniversal.realize (p := p) hp v z
    (by rw [← left,w]; exact l)
    (by rw [← right,u]; exact degConst 1 m _ y 0 mt (.inr ⟨rfl,rfl⟩))
    (by rw [atI,← top,w,t])
  refine ⟨a ≫ arrow 1 c x,?_,?_,?_,?_,?_⟩
  · rw [Category.assoc,(arrowEnds 1 c x).1,comp_const]
  · rw [Category.assoc,← hp,← Category.assoc,h]; rfl
  · rw [Category.assoc,show arrow 1 c x ≫ _ = W 1 c x from rfl,k,u]
  · rw [Category.assoc,show arrow 1 c x ≫ _ = W 1 c x from rfl,k,w]
  · rw [src,← ev,Category.assoc a,show arrow 1 c x ≫ _ = W 1 c x from rfl,k,← bottom,u]
    exact degId 1 m 2 (.inr rfl)

/-- Lift the relative homotopy of apex arrows through the trivial projection from cone arrows. -/
lemma arrowLift [D.Quasicategory] (y : Vertex D) (eg : g = SSet.const y)
    (c : Vertex (paths f g)) (x : Vertex C)
    (v : T ⟶ mappingSpace x (foot c)) (hv : WeakTest v)
    (e : T ⟶ Arr (paths f g)) (t : e ≫ tgt _ = SSet.const c)
    (l : e ≫ act (base f g) = v ≫ forgetEndpoints _ _)
    (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ T) (z : Δ[n] ⟶ Arr (paths f g))
    (zt : z ≫ tgt _ = SSet.const c) (zl : (z ≫ src _) ≫ base f g = SSet.const x)
    (b : ∂Δ[n].ι ≫ z = a ≫ e) :
    ∃ (d : Δ[n] ⟶ T) (G : Δ[n] ⊗ Δ[1] ⟶ Arr D), ∂Δ[n].ι ≫ d = a ∧
      ι₀ ≫ G = d ≫ (e ≫ src _) ≫ leg f g ∧ ι₁ ≫ G = (z ≫ src _) ≫ leg f g ∧
      (∂Δ[n].ι ▷ _) ≫ G = fst _ _ ≫ a ≫ (e ≫ src _) ≫ leg f g ∧
      G ≫ src D = SSet.const (f.app _ x) ∧ G ≫ tgt D = SSet.const (g.app _ x) := by
  obtain ⟨p,hp⟩ := MappingUniversal.projection 1 c x
  have ht := pTrivial (p := p) hp (fill y eg c x)
  obtain ⟨r,hr⟩ := fromArrow 1 c x e t (by rw [atI,← ev,l]; exact (mem v).1)
  obtain ⟨s,hs⟩ := fromArrow 1 c x z zt zl
  have rv : r ≫ p = v := by
    apply mapExt
    change (r ≫ p) ≫ incl 1 (foot c) x = _
    rw [Category.assoc,hp,← Category.assoc,hr,l]; rfl
  have sr : ∂Δ[n].ι ≫ s = a ≫ r := by
    apply arrowExt 1 c x
    rw [Category.assoc,hs,b,Category.assoc,hr]
  obtain ⟨d,H,hd,h₀,h₁,hb⟩ := hv n a (s ≫ p) (by erw [← Category.assoc,sr,Category.assoc,rv])
  have : Fibration p := trivialFib p ht
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let k := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  let j := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : HasLiftingProperty k.ι p := by
    rw [internalHomAdjunction₂.hasLiftingProperty_iff _ j]
    exact (MotKan.boundary _).mpr ((MotKan.restriction i p j).2 (.inr ht)) 1
  obtain ⟨L,L₀,L₁,Lb,_⟩ := relativePath i p k (d ≫ r) s (a ≫ r) H
    (by erw [← Category.assoc,hd]) sr (by rw [Category.assoc,rv]; exact h₀) h₁
    (by rw [Category.assoc a,rv]; exact hb)
  have er : r ≫ q 1 c x ≫ inc f g x = (e ≫ src _) ≫ leg f g := by
    rw [← (wEnds 1 c x).2,W,← Category.assoc,← Category.assoc,hr,ev]; rfl
  have es : s ≫ q 1 c x ≫ inc f g x = (z ≫ src _) ≫ leg f g := by
    rw [← (wEnds 1 c x).2,W,← Category.assoc,← Category.assoc,hs,ev]; rfl
  refine ⟨d,(L ≫ q 1 c x) ≫ inc f g x,hd,?_,?_,?_,(mem (L ≫ q 1 c x)).1,(mem (L ≫ q 1 c x)).2⟩
  · rw [Category.assoc,← Category.assoc ι₀,L₀,Category.assoc,er]
  · rw [Category.assoc,← Category.assoc ι₁,L₁,es]
  · rw [Category.assoc,← Category.assoc (i ▷ _),Lb,Category.assoc,Category.assoc,er]
end Arrows

lemma pointIso (X : Space.{u}) (I : Type u) [SemilatticeSup I] [Nonempty I] :
    IsIso (into (pow I point) X) := by
  let Y := (pow I point).val
  let u : 𝟙_ SSet ⟶ Y := diag I point.val
  let k (B : SSet.{u}) : B ⟶ Y ⊗ B := lift (toUnit B ≫ u) (𝟙 B)
  let r := k (Mapping Y X.val) ≫ uncurry (𝟙 (Mapping Y X.val))
  have h : IsIso (curry (snd Y X.val)) := by
    refine ⟨r,?_,?_⟩
    · unfold r
      rw [← Category.assoc,show curry (snd Y X.val) ≫ k _ =
        k X.val ≫ (Y ◁ curry (snd Y X.val)) from rfl,Category.assoc,
        ← uncurry_natural_left,Category.comp_id,uncurry_curry]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry]
      change (snd _ _ ≫ k _) ≫ uncurry (𝟙 _) = _
      suffices e : snd Y (Mapping Y X.val) ≫ k _ = 𝟙 _ by rw [e,Category.id_comp]
      ext m z
      case h_snd => rfl
      obtain ⟨t,ht⟩ := Germ.surj (show Germ (fun _ : I => point.val.obj m) from z.1)
      change Germ.const (I := I) PUnit.unit = z.1
      refine Eq.trans ?_ ht
      exact (Germ.eq _ _).mpr ⟨Classical.arbitrary I ⊔ t.start,le_sup_left,le_sup_right,fun _ _ _ _ => rfl⟩
  exact inferInstanceAs (IsIso (uliftFunctor.{u+1,u}.map (curry (snd Y X.val))))

abbrev up (A : SSet.{u}) := uliftFunctor.{u+1,u}.obj A
abbrev liftMap {A B : SSet.{u}} (f : A ⟶ B) := uliftFunctor.{u+1,u}.map f
abbrev embed (I : Type u) [SemilatticeSup I] [Nonempty I] (X : Space.{u}) : up X.val ⟶ up (pow I X).val :=
  liftMap (diag I X.val)

variable {K : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {X Y : Space.{u}}
open LongHom

lemma powerRows (D : Bridge (fixed K X) F Coend.pt)
    (P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt)
    (e : (encode P).val = (encode D).val ≫ power I)
    {n} (z : At K Coend.pt n) {a b : Mot.Index n} {m} {s : Mot.Flag n m}
    (w : Admissible a b s) l v :
    P.send z w l v = Germ.map (fun _ : I => D.send z w l v) := by
  have H : cell P z = simplex (fun _ : I => cell D z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e (op n)) z
  have d : HEq (MotMappingExistence.Crossing.action P z w)
      (Germ.map fun _ : I => MotMappingExistence.Crossing.action D z w) :=
    row_congr w w H rfl rfl rfl
  apply eq_of_heq
  exact (cross P z w l v).symm.trans (d.trans
    (mapCongr
      (fun _ : I => congrArg (fun X : Space.{u} => X.val.obj (op m))
        (lowObj (F := fixed K X) (G := F) z l))
      (fun _ : I => congrArg (fun X : Space.{u} => X.val.obj (op m))
        (highObj (F := fixed K X) (G := F) z v))
      _ _ (fun _ => cross D z w l v)))

lemma intoRun (X Y : Space.{u}) {n m : SimplexCategory} (x : X.val.obj (op n))
    (f : m ⟶ n) (y : Y.val.obj (op m)) :
    run ((stdSimplex.map f ▷ _) ≫ MotMappingEnriched.family Y X ((into Y X).app _ ⟨x⟩).down) y =
    X.val.map f.op x := by
  rw [into_family]
  change (stdSimplex.map f ≫ SSet.yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 m)) = _
  rw [SSet.yonedaEquiv_symm_naturality_left]
  exact SSet.yonedaEquiv.apply_symm_apply _

set_option maxHeartbeats 800000 in
lemma prePower (D : Bridge (fixed K X) F Coend.pt)
    (P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt)
    (e : (encode P).val = (encode D).val ≫ power I)
    (Y : Space.{u}) {n : SimplexCategory} (k : K.obj (op n))
    (t : (Δ[1] : SSet.{u+1}).obj (op n)) (x : X.val.obj (op n)) :
    cell (Limit.precompose P (pow I Y)) (k,t,(into (pow I Y) (pow I X)).app _ ⟨Germ.const x⟩) =
    simplex (fun _ : I => cell (Limit.precompose D Y) (k,t,(into Y X).app _ ⟨x⟩)) := by
  let z : At K (lifted Y X) n := (k,t,(into Y X).app _ ⟨x⟩)
  let z' : At K (lifted (pow I Y) (pow I X)) n :=
    (k,t,(into (pow I Y) (pow I X)).app _ ⟨Germ.const x⟩)
  let L := Limit.precompose D Y
  let R := Limit.precompose P (pow I Y)
  apply row_ext
  · funext a
    change objects (fixed K (pow I Y)) (F ≫ power I) z' a = pow I (objects (fixed K Y) F z a)
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (time z a) with i|i
    · rw [lowObj _ (show time z' a = 0 from i),lowObj _ i]; rfl
    · rw [highObj _ (show time z' a = 1 from i),highObj _ i]; rfl
  intro a b m s h
  change HEq (MotMappingExistence.Crossing.action R z' h)
    (Germ.map (fun _ : I => MotMappingExistence.Crossing.action L z h))
  let lo {a} (i : time z a = 0) := congrArg (fun X : Space.{u} => X.val.obj (op m))
    (lowObj (F := fixed K Y) (G := F) z i)
  let hi {a} (i : time z a = 1) := congrArg (fun X : Space.{u} => X.val.obj (op m))
    (highObj (F := fixed K Y) (G := F) z i)
  rcases cuts z h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · refine (low R z' h i j).trans (HEq.trans ?_ (mapCongr (fun _ : I => lo i)
      (fun _ => lo j) _ _ (fun _ => low L z h i j)).symm)
    apply heq_of_eq
    funext y
    exact (Germ.map_id _ (fun _ _ => rfl) y).symm
  · refine (cross R z' h i j).trans (HEq.trans ?_ (mapCongr (fun _ : I => lo i)
      (fun _ => hi j) _ _ (fun _ => cross L z h i j)).symm)
    apply heq_of_eq
    funext y
    obtain ⟨r,rfl⟩ := Germ.surj (show Germ (fun _ : I => Y.val.obj (op m)) from y)
    unfold L R
    erw [Limit.pre_run,powerRows D P e]
    dsimp only [z',z]
    erw [intoRun]
    refine (Germ.eq _ _).mpr ⟨Classical.arbitrary I ⊔ r.start,le_sup_left,le_sup_right,?_⟩
    intro i' _ _ hr
    change _ = (Limit.precompose D Y).send z h i j (r.get i' hr)
    erw [Limit.pre_run D Y,intoRun]
    rfl
  · exact (high R z' h i j).trans (mapCongr (fun _ : I => hi i)
      (fun _ => hi j) _ _ (fun _ => high L z h i j)).symm

lemma vertexPow (I : Type u) [SemilatticeSup I] [Nonempty I] (X : Space.{u}) :
    (power I).app _ (vertex X) = vertex (pow I X) :=
  MotMappingEnriched.vertex_eq _

lemma prePower' {F' : K ⟶ Spaces.{u}} (eF : F' = F ≫ power I)
    (D : Bridge (fixed K X) F Coend.pt)
    (P : Bridge (fixed K (pow I X)) F' Coend.pt)
    (e : (encode P).val = (encode D).val ≫ power I)
    (Y : Space.{u}) {n : SimplexCategory} (k : K.obj (op n))
    (t : (Δ[1] : SSet.{u+1}).obj (op n)) (x : X.val.obj (op n)) :
    cell (Limit.precompose P (pow I Y)) (k,t,(into (pow I Y) (pow I X)).app _ ⟨Germ.const x⟩) =
    simplex (fun _ : I => cell (Limit.precompose D Y) (k,t,(into Y X).app _ ⟨x⟩)) := by
  subst F'
  exact prePower D P e Y k t x

abbrev apexMap (Y X : Space.{u}) := into Y X ≫ reverse (vertex Y) (vertex X)
abbrev apexArrow (Y X : Space.{u}) := apexMap Y X ≫ forgetEndpoints _ _

lemma apexPower (I : Type u) [SemilatticeSup I] [Nonempty I] (Y X : Space.{u}) :
    embed I X ≫ apexArrow (pow I Y) (pow I X) = apexArrow Y X ≫ act (power I) := by
  apply uncurry_injective
  unfold apexArrow apexMap
  change uncurry (embed I X ≫ into (pow I Y) (pow I X) ≫ curry (MotMappingEnriched.prism (pow I Y) (pow I X))) =
    uncurry ((into Y X ≫ curry (MotMappingEnriched.prism Y X)) ≫ (ihom Δ[1]).map (power I))
  erw [uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_natural_right,
    uncurry_natural_left,uncurry_curry]
  ext m z
  let K := Coend.pt.{u}
  have f : fixed K (pow I X) = fixed K X ≫ power I := by rw [fixed,fixed,const_comp,vertexPow]
  have e : (encode (identBridge K (pow I X))).val = (encode (identBridge K X)).val ≫ power I := by
    ext l w
    change cell _ w = (power I).app _ (cell _ w)
    rw [identCell,identCell]
    exact congrArg (CoherentSimplex.restrict (l.unop.const ⦋0⦌ 0)) (vertexPow I X).symm
  have h := prePower' f _ _ e Y (n := m.unop) PUnit.unit z.1 z.2.down
  exact (Limit.pre_ident (K := K) (X := pow I X) (pow I Y) (n := m.unop) (PUnit.unit,z.1,(into (pow I Y) (pow I X)).app _ ⟨Germ.const z.2.down⟩)).symm.trans (h.trans (congrArg (fun b => simplex (fun _ : I => b)) (Limit.pre_ident (K := K) (X := X) Y (n := m.unop) (PUnit.unit,z.1,(into Y X).app _ z.2))))

abbrev face (D : Bridge (fixed K X) F Coend.pt) (Y : Space.{u}) :=
  into Y X ≫ Limit.triangle D Y

lemma doubleMap {U V A B : SSet.{u+1}} (i : U ⟶ V) (a : U ⟶ A) (b : V ⟶ B)
    (p : K ⊗ (Δ[2] ⊗ A) ⟶ Spaces.{u}) (q : K ⊗ (Δ[2] ⊗ B) ⟶ Spaces.{u})
    (f : Spaces.{u} ⟶ Spaces.{u})
    (h : (K ◁ (Δ[2] ◁ i)) ≫ (K ◁ (Δ[2] ◁ b)) ≫ q = ((K ◁ (Δ[2] ◁ a)) ≫ p) ≫ f) :
    i ≫ b ≫ curry (curry q) = (a ≫ curry (curry p)) ≫ (ihom Δ[2]).map ((ihom K).map f) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_right,uncurry_natural_right,uncurry_natural_left i,
    uncurry_natural_left (Δ[2] ◁ i),uncurry_natural_left b,uncurry_curry,
    uncurry_natural_left,uncurry_curry,uncurry_natural_left a,uncurry_curry,
    uncurry_natural_left,uncurry_curry,h]

lemma facePower (D : Bridge (fixed K X) F Coend.pt)
    (P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt)
    (e : (encode P).val = (encode D).val ≫ power I) (Y : Space.{u}) :
    embed I X ≫ face P (pow I Y) =
      face D Y ≫ (ihom Δ[2]).map ((ihom K).map (power I)) := by
  have f : Limit.legMap P = Limit.legMap D ≫ power I := by
    rw [Limit.legMap,Limit.legMap,e,Category.assoc]
  have g : (encode (decode (Limit.stretch P))).val =
      (encode (decode (Limit.stretch D))).val ≫ power I := by
    rw [encode_decode,encode_decode]
    change Limit.stretchMap K ≫ (encode P).val = (Limit.stretchMap K ≫ (encode D).val) ≫ _
    rw [e,Category.assoc]
  apply doubleMap (embed I X) (into Y X) (into (pow I Y) (pow I X)) (Limit.triangleMap K _ ≫ Limit.square D Y) (Limit.triangleMap K _ ≫ Limit.square P (pow I Y)) (power I)
  ext m z
  exact prePower' f _ _ g Y (n := m.unop) (z.1,(stdSimplex.σ 0).app _ z.2.1)
    ((stdSimplex.σ 1).app _ z.2.1) z.2.2.down

section
open Square

lemma triPost {C D T : SSet.{u}} (w : T ⟶ Arr (Arr C)) (p : C ⟶ D) (i : Fin 2) :
    tri (w ≫ act (act p)) i = tri w i ≫ (ihom Δ[2]).map p := by
  apply uncurry_injective
  rw [tri,uncurry_curry,tri,uncurry_natural_right,uncurry_curry,raw,raw,
    act,act,uncurry_natural_right,uncurry_natural_right,Category.assoc,Category.assoc]

lemma triCompat {C D T U : SSet.{u}} (p : C ⟶ D) (j : T ⟶ U)
    (w : T ⟶ Arr (Arr C)) (w' : U ⟶ Arr (Arr D))
    (h : tri w 0 = deg 1 (tri w 1 ≫ edgeRestriction C 1))
    (k : tri w' 0 = deg 1 (tri w' 1 ≫ edgeRestriction D 1))
    (e : j ≫ tri w' 1 = tri w 1 ≫ (ihom Δ[2]).map p) :
    j ≫ w' = w ≫ act (act p) := by
  apply Square.ext
  · rw [triPre,k,triPost,h]
    apply uncurry_injective
    have t : j ≫ tri w' 1 ≫ edgeRestriction D 1 =
        (tri w 1 ≫ edgeRestriction C 1) ≫ act p := by
      rw [← Category.assoc,e,trianglePost]
    rw [deg,deg,uncurry_natural_left,uncurry_curry,uncurry_natural_right,uncurry_curry,
      ← Category.assoc,show (Δ[2] ◁ j) ≫ (stdSimplex.σ 1 ▷ U) =
        (stdSimplex.σ 1 ▷ T) ≫ (Δ[1] ◁ j) from rfl,Category.assoc,
      ← uncurry_natural_left,t,act,uncurry_natural_right,Category.assoc]
  · rw [triPre,triPost,e]
end

abbrev apexProj (F : K ⟶ Spaces.{u}) : cones F ⟶ Spaces.{u} := base (diagonal K Spaces) (fixedDiagram F)
abbrev legs (F : K ⟶ Spaces.{u}) : cones F ⟶ Arr (Mapping K Spaces.{u}) := MappingUniversal.leg (diagonal K Spaces) (fixedDiagram F)
abbrev cmp (D : Bridge (fixed K X) F Coend.pt) (Y : Space.{u}) :=
  into Y X ≫ Limit.compare D Y

structure Witness (c : Vertex (cones F)) (D : Bridge (fixed K X) F Coend.pt)
    (Y : Space.{u}) where
  e : up X.val ⟶ Arr (cones F)
  stop : e ≫ tgt _ = SSet.const c
  apex : e ≫ act (apexProj F) = apexArrow Y X
  first : Square.tri (e ≫ act (legs F)) 0 = deg 1 (Square.tri (e ≫ act (legs F)) 1 ≫ edgeRestriction _ 1)
  second : Square.tri (e ≫ act (legs F)) 1 = face D Y
  start : (e ≫ src _) ≫ legs F = cmp D Y ≫ forgetEndpoints _ _

lemma witness (c : Vertex (cones F)) (D : Bridge (fixed K X) F Coend.pt)
    (Y : Space.{u}) (a : c.val.1 = vertex X)
    (l : c.val.2 = (Limit.leg D).app _ PUnit.unit) : Nonempty (Witness c D Y) := by
  have b : ∃ v : up X.val ⟶ mappingSpace (vertex Y) (foot c),
      v ≫ forgetEndpoints _ _ = apexArrow Y X := by
    rw [show foot c = vertex X from a]
    exact ⟨apexMap Y X,rfl⟩
  obtain ⟨v,hv⟩ := b
  obtain ⟨e,t,p,h,k,r⟩ := buildArrow (Named F) (constName _ _).symm c (vertex Y) v (face D Y)
    (by rw [hv,face,Category.assoc,Limit.triangle_left]; rfl)
    (by rw [face,Category.assoc,Limit.triangle_top,show toUnit (lifted Y X) =
      SSet.const (X := lifted Y X) (Y := Coend.pt) PUnit.unit from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,const_comp,comp_const]; exact congrArg SSet.const l.symm)
  refine ⟨e,t,p.trans hv,h.trans ?_,k,r.trans ?_⟩
  · erw [k]
  · rw [face,Category.assoc,Limit.triangle_diag]; rfl

/-- Both triangles of the square of legs commute with the embedding by constant germs. -/
lemma witnessPower {c : Vertex (cones F)} {D : Bridge (fixed K X) F Coend.pt}
    {P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt}
    (e : (encode P).val = (encode D).val ≫ power I)
    (w : Witness c D Y) (w' : Witness ((mapCone F (power I)).app _ c) P (pow I Y)) :
    embed I X ≫ w'.e = w.e ≫ act (mapCone F (power I)) := by
  apply arrExt
  · change (_ ≫ _) ≫ act (apexProj _) = _ ≫ act (apexProj _)
    rw [Category.assoc,w'.apex,apexPower,← w.apex,Category.assoc,Category.assoc]
    unfold act
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  · change (_ ≫ _) ≫ act (legs _) = _ ≫ act (legs _)
    have h := triCompat ((ihom K).map (power I)) (embed I X) _ _
      w.first w'.first (by rw [w.second,w'.second]; exact facePower D P e Y)
    rw [Category.assoc,h,Category.assoc,Category.assoc]
    unfold act
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl

lemma cmpPower (D : Bridge (fixed K X) F Coend.pt)
    (P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt)
    (e : (encode P).val = (encode D).val ≫ power I) (Y : Space.{u}) :
    embed I X ≫ cmp P (pow I Y) ≫ forgetEndpoints _ _ =
      (cmp D Y ≫ forgetEndpoints _ _) ≫ act ((ihom K).map (power I)) := by
  have k (Z W : Space.{u}) {G : K ⟶ Spaces.{u}} (A : Bridge (fixed K Z) G Coend.pt) :
      cmp A W ≫ forgetEndpoints _ _ = face A W ≫ edgeRestriction _ 1 := by
    rw [face,Category.assoc (into W Z) (Limit.triangle A W),Limit.triangle_diag]; rfl
  rw [k _ _ P,k _ _ D,← Category.assoc,facePower D P e,trianglePost]

abbrev M (F : K ⟶ Spaces.{u}) (Y : Space.{u}) :=
  mappingSpace (Named (fixed K Y)) (Named F)

def attach (F : K ⟶ Spaces.{u}) (Y : Space.{u}) : M F Y ⟶ cones F :=
  MappingUniversal.pack (f := diagonal K Spaces) (g := fixedDiagram F)
    (SSet.const (vertex Y)) (forgetEndpoints _ _)
    (by rw [const_comp,diagonalNamed]; simpa only [Category.id_comp] using (mem (𝟙 (M F Y))).1)
    (by rw [show fixedDiagram F = SSet.const (Named F) from (constName _ _).symm,comp_const]
        simpa only [Category.id_comp] using (mem (𝟙 (M F Y))).2)

lemma srcWitness {c : Vertex (cones F)} {D : Bridge (fixed K X) F Coend.pt}
    (w : Witness c D Y) : w.e ≫ src _ = cmp D Y ≫ attach F Y := by
  apply over_ext
  · change (w.e ≫ src _) ≫ apexProj F = cmp D Y ≫ SSet.const (vertex Y)
    rw [src,← ev,w.apex,comp_const]
    exact (mem (apexMap Y X)).1
  · exact w.start

lemma poweredArrow (I : Type u) [SemilatticeSup I] [Nonempty I]
    {c : Vertex (cones F)} {D : Bridge (fixed K X) F Coend.pt}
    (w : Witness c D point)
    (H : BoundaryAfter (power I) F c) (n : ℕ)
    (a : (∂Δ[n] : SSet) ⟶ up X.val) (z : Δ[n] ⟶ M F point)
    (h : a ≫ cmp D point = ∂Δ[n].ι ≫ z) :
    ∃ g : Δ[n] ⟶ Arr (cones (F ≫ power I)),
      g ≫ src _ = z ≫ attach F point ≫ mapCone F (power I) ∧
      g ≫ tgt _ = SSet.const ((mapCone F (power I)).app _ c) ∧
      ∂Δ[n].ι ≫ g = (a ≫ w.e) ≫ act (mapCone F (power I)) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (cones F).Quasicategory := pathsQuasi _ _
  have : (cones (F ≫ power I)).Quasicategory := pathsQuasi _ _
  have : (M F point).KanComplex := mappingKan _ _
  refine transportBoundary _ _ _ (fun x => H _ point ?_ rfl) n z (a ≫ w.e) ?_ ?_
  · exact constVertex (vertex point) x
  · rw [Category.assoc,srcWitness,← Category.assoc,h,Category.assoc]
  · rw [Category.assoc,w.stop,comp_const]

lemma isoTest {U V : SSet.{u}} (p : U ⟶ V) [IsIso p] : WeakTest p := by
  intro n a b h
  refine ⟨b ≫ inv p,fst _ _ ≫ b,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← h,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  · rw [ι₀_fst_assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  · rw [ι₁_fst_assoc]
  · rw [h]; rfl

lemma apexTest (I : Type u) [SemilatticeSup I] [Nonempty I] (X : Space.{u}) :
    WeakTest (apexMap (pow I point) X) := by
  let inst := pointIso X I
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have := mappingKan (vertex (pow I point)) (vertex X)
  exact composeTest (isoTest (into (pow I point) X)) (Resolution.reverse_test (vertex (pow I point)) (vertex X))

lemma poweredTest {c : Vertex (cones F)} {D : Bridge (fixed K X) F Coend.pt}
    {P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt}
    (e : (encode P).val = (encode D).val ≫ power I)
    (w : Witness c D point) (w' : Witness ((mapCone F (power I)).app _ c) P (pow I point))
    (x : ((mapCone F (power I)).app _ c).val.1 = vertex (pow I X))
    (H : BoundaryAfter (power I) F c) (n : ℕ)
    (a : (∂Δ[n] : SSet) ⟶ up X.val) (z : Δ[n] ⟶ M F point)
    (h : a ≫ cmp D point = ∂Δ[n].ι ≫ z)
    (b : Δ[n] ⟶ M (F ≫ power I) (pow I point))
    (hb : b ≫ forgetEndpoints _ _ = (z ≫ forgetEndpoints _ _) ≫ act ((ihom K).map (power I))) :
    ∃ (d : Δ[n] ⟶ up (pow I X).val) (G : Δ[n] ⊗ Δ[1] ⟶ M (F ≫ power I) (pow I point)),
      ∂Δ[n].ι ≫ d = a ≫ embed I X ∧ ι₀ ≫ G = d ≫ cmp P (pow I point) ∧
      ι₁ ≫ G = b ∧ (∂Δ[n].ι ▷ _) ≫ G = fst _ _ ≫ (a ≫ embed I X) ≫ cmp P (pow I point) := by
  let F' := F ≫ power I
  let c' := (mapCone F (power I)).app _ c
  let y := vertex (pow I point)
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨g,s,t,r⟩ := poweredArrow I w H n a z h
  have l : (g ≫ src _) ≫ apexProj F' = SSet.const y := by
    rw [s,Category.assoc,Category.assoc]
    change z ≫ SSet.const (vertex point) ≫ power I = _
    rw [const_comp,vertexPow,comp_const]
  have v : ∃ v : up (pow I X).val ⟶ mappingSpace y (foot c'),
      WeakTest v ∧ v ≫ forgetEndpoints _ _ = apexArrow (pow I point) (pow I X) := by
    rw [show foot c' = vertex (pow I X) from x]
    exact ⟨_,apexTest I _,rfl⟩
  obtain ⟨v,hv,ev'⟩ := v
  have k : ∂Δ[n].ι ≫ g = (a ≫ embed I X) ≫ w'.e := by
    rw [r,Category.assoc,Category.assoc,witnessPower e w w']
  obtain ⟨d,G,hd,G₀,G₁,Gb,u,j⟩ := arrowLift (Named F') (show fixedDiagram F' =
    SSet.const (Named F') from (constName _ _).symm) c' y v hv w'.e w'.stop
    (w'.apex.trans ev'.symm) n _ g t l k
  have u' : G ≫ src _ = SSet.const (Named (fixed K (pow I point))) := by
    rw [u,diagonalNamed]
  have j' : G ≫ tgt _ = SSet.const (Named F') := j.trans (congrArg SSet.const
    (show (fixedDiagram F').app _ y = Named F' by
      rw [show fixedDiagram F' = SSet.const (Named F') from (constName _ _).symm,constVertex]))
  change ι₀ ≫ G = d ≫ (w'.e ≫ src _) ≫ legs F' at G₀
  change ι₁ ≫ G = (g ≫ src _) ≫ legs F' at G₁
  change _ = fst _ _ ≫ (a ≫ embed I X) ≫ (w'.e ≫ src _) ≫ legs F' at Gb
  refine ⟨d,restrictTo G u' j',hd,mapExt ?_,mapExt ?_,mapExt ?_⟩
  · change ι₀ ≫ G = _
    rw [G₀,w'.start]; rfl
  · change ι₁ ≫ G = _
    rw [G₁,s,hb]; rfl
  · change (∂Δ[n].ι ▷ _) ≫ G = _
    rw [Gb,w'.start]; rfl

abbrev standardBridge (F : K ⟶ Spaces.{u}) (s : Small.{u} K.N) :=
  Limit.Sections.bridge (X := model F s) (Limit.limitLeg F s)

lemma cmpFactor (s : Small.{u} K.N) (p : X.val ⟶ Limit.rawLimit F s) (Y : Space.{u}) :
    cmp (Limit.coneEquiv F s X p) Y = liftMap p ≫ cmp (standardBridge F s) Y := by
  unfold cmp
  rw [naturalComparison,← Category.assoc,← Category.assoc]
  suffices e : into Y X ≫ post (X := X) (Z := model F s) Y p =
      liftMap p ≫ into Y (model F s) by rw [e]
  unfold into post liftMap
  rw [← Functor.map_comp,← Functor.map_comp]
  apply congrArg
  apply uncurry_injective
  rw [uncurry_natural_right,uncurry_curry,uncurry_natural_left,uncurry_curry]
  rfl

lemma poweredComparison (s : Small.{u} K.N) (c : Vertex (cones F))
    (a : c.val.1 = vertex X) (D : Bridge (fixed K X) F Coend.pt)
    (l : c.val.2 = (Limit.leg D).app _ PUnit.unit) (I : Type u) [SemilatticeSup I] [Nonempty I] :
    ∃ p : (pow I X).val ⟶ Limit.rawLimit (F ≫ power I) s,
      let P := Limit.coneEquiv (F ≫ power I) s (pow I X) p
      (encode P).val = (encode D).val ≫ power I ∧
      ((mapCone F (power I)).app _ c).val.2 = (Limit.leg P).app _ PUnit.unit := by
  have e : ((mapCone F (power I)).app _ c).val.1 = vertex (pow I X) := by
    change (power I).app _ c.val.1 = _
    rw [a,vertexPow]
  obtain ⟨p,b⟩ := comparisonExists s _ e
  refine ⟨p,?_,b⟩
  rw [← conePrism_leg _ _ b,conePrism_map,conePrism_leg _ _ l]

variable {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
/-- The section comparison is an isomorphism before passing to coherent mapping spaces. -/
lemma standardPowerTest (h : HasCardinalLT K.N κ) (s : Small.{u} K.N)
    (P : Bridge (fixed K (pow I (model F s))) (F ≫ power I) Coend.pt)
    (e : (encode P).val = (encode (standardBridge F s)).val ≫ power I) :
    WeakTest (cmp P (pow I point)) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (M (F ≫ power I) (pow I point)).KanComplex := mappingKan _ _
  obtain ⟨p,rfl⟩ := (Limit.coneEquiv _ s _).surjective P
  have r : RowComparison s (fun _ : I => F) p := reducedRows (fun _ : I => F) s p e
  have : IsIso p := rowComparison_iso h r
  rw [cmpFactor]
  let inst := pointIso (model (F ≫ power I) s) I
  exact composeTest (isoTest (liftMap p)) (composeTest (isoTest _)
    (weakOfPositive _ (Limit.compare_surjective _ s (Limit.rawLimit_kan _ s) _) (Mixed.positive _ s _)))

lemma factorPower (s : Small.{u} K.N) (p : X.val ⟶ Limit.rawLimit F s)
    (P : Bridge (fixed K (pow I X)) (F ≫ power I) Coend.pt)
    (L : Bridge (fixed K (pow I (model F s))) (F ≫ power I) Coend.pt)
    (e : (encode P).val = (encode (Limit.coneEquiv F s X p)).val ≫ power I)
    (f : (encode L).val = (encode (standardBridge F s)).val ≫ power I)
    (Y : Space.{u}) :
    cmp P Y = liftMap (Tails.map (fun _ : I => p)) ≫ cmp L Y := by
  obtain ⟨r,rfl⟩ := (Limit.coneEquiv _ s _).surjective L
  have w : P = Limit.coneEquiv _ s (pow I X) (Tails.map (fun _ : I => p) ≫ r) := by
    apply Bridge.ext
    intro n z a b m t h l v x
    rw [powerRows _ _ e]
    change _ = (Limit.coneEquiv _ s (pow I (model F s)) r).send z h l v
      ((Tails.map (fun _ : I => p)).app _ x)
    rw [powerRows _ _ f]
    exact (Germ.map_comp (fun _ : I => p.app (op m))
      (fun _ => (standardBridge F s).send z h l v)
      (fun _ => (Limit.coneEquiv F s X p).send z h l v) (fun _ _ => rfl) x).symm
  rw [w,cmpFactor,cmpFactor]
  rfl

lemma lowerTest (I : Type u) [SemilatticeSup I] [Nonempty I] (p : E ⟶ S)
    (test : ∀ n (a : (∂Δ[n] : SSet) ⟶ up E) (b : Δ[n] ⟶ up S),
      a ≫ liftMap p = ∂Δ[n].ι ≫ b →
      ∃ (d : Δ[n] ⟶ up (reduced (fun _ : I => E)))
        (H : Δ[n] ⊗ Δ[1] ⟶ up (reduced (fun _ : I => S))),
        ∂Δ[n].ι ≫ d = a ≫ liftMap (diag I E) ∧
        ι₀ ≫ H = d ≫ liftMap (Tails.map (fun _ : I => p)) ∧ ι₁ ≫ H = b ≫ liftMap (diag I S) ∧
        (∂Δ[n].ι ▷ _) ≫ H = fst _ _ ≫ a ≫ liftMap p ≫ liftMap (diag I S)) :
    WeakTest p := by
  apply descendTest I
  intro n a b e
  obtain ⟨d,H,l,s,t,w⟩ := test n (Mixed.smallBd n ≫ liftMap a) (Mixed.smallD n ≫ liftMap b)
    (congrArg (fun f => Mixed.smallBd n ≫ liftMap f) e)
  let j : up ((Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ Δ[n] ⊗ Δ[1] :=
    { app := fun _ => ↾fun x => (⟨x.down.1.down⟩,⟨x.down.2.down⟩)
      naturality := by intros; rfl }
  let k : up ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ (∂Δ[n] : SSet) ⊗ Δ[1] :=
    { app := fun _ => ↾fun x => (⟨⟨x.down.1.val.down⟩,x.down.1.property⟩,⟨x.down.2.down⟩)
      naturality := by intros; rfl }
  exact ⟨Coend.lowerMap (Mixed.bigD n ≫ d),Coend.lowerMap (j ≫ H),
    congrArg (fun f => Coend.lowerMap (Mixed.bigBd n ≫ f)) l,
    congrArg (fun f => Coend.lowerMap (Mixed.bigD n ≫ f)) s,
    congrArg (fun f => Coend.lowerMap (Mixed.bigD n ≫ f)) t,
    congrArg (fun f => Coend.lowerMap (k ≫ f)) w⟩

lemma compareTest (h : HasCardinalLT K.N κ) (s : Small.{u} K.N) (c : Vertex (cones F))
    (a₀ : c.val.1 = vertex X) (p : X.val ⟶ Limit.rawLimit F s)
    (l : c.val.2 = (Limit.leg (Limit.coneEquiv F s X p)).app _ PUnit.unit)
    (H : BoundaryAfter (power I) F c) : WeakTest p := by
  let D := Limit.coneEquiv F s X p
  let Z := model F s
  let B := standardBridge F s
  obtain ⟨u,e,m⟩ := poweredComparison s c a₀ D l I
  let P := Limit.coneEquiv (F ≫ power I) s (pow I X) u
  obtain ⟨o,ho,lo⟩ := Limit.coneWith B
  obtain ⟨v,f,_⟩ := poweredComparison s o ho B lo I
  let L := Limit.coneEquiv (F ≫ power I) s (pow I Z) v
  have x : ((mapCone F (power I)).app _ c).val.1 = vertex (pow I X) := by
    change (power I).app _ c.val.1 = _
    rw [a₀,vertexPow]
  obtain ⟨w⟩ := witness c D point a₀ l
  obtain ⟨w'⟩ := witness _ P (pow I point) x m
  have hw := standardPowerTest h s L f
  have fac := factorPower s p P L e f (pow I point)
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (M (F ≫ power I) (pow I point)).KanComplex := mappingKan _ _
  have : (pow I Z).val.KanComplex := (pow I Z).property
  have : (up (pow I Z).val).KanComplex := liftKan _
  apply lowerTest I
  intro n a b k
  have r : a ≫ cmp D point = ∂Δ[n].ι ≫ b ≫ cmp B point := by
    rw [show cmp D point = liftMap p ≫ cmp B point from cmpFactor s p point,
      ← Category.assoc,k,Category.assoc]
  have t : (b ≫ embed I Z ≫ cmp L (pow I point)) ≫ forgetEndpoints _ _ =
      ((b ≫ cmp B point) ≫ forgetEndpoints _ _) ≫ act ((ihom K).map (power I)) := by
    rw [Category.assoc,Category.assoc,cmpPower B L f]; rfl
  obtain ⟨d,G,hd,s₀,s₁,g⟩ := poweredTest e w w' x H n a _ r _ t
  rw [fac] at s₀ g
  let q : up (pow I X).val ⟶ up (pow I Z).val := liftMap (Tails.map (fun _ : I => p))
  obtain ⟨R,r₀,r₁,rb⟩ := reflectPath _ hw ∂Δ[n].ι (d ≫ q) (b ≫ embed I Z)
    (a ≫ liftMap p ≫ embed I Z)
    (congrArg (fun t => t ≫ q) hd)
    (by rw [← Category.assoc,← k,Category.assoc]) G
    s₀ s₁ g
  exact ⟨d,R,hd,r₀,r₁,rb⟩

end Descent

/-- Reflection of terminality of a cone from boundary extensions after the
reduced power. Only cones with point apex are used as sources of tests. -/
theorem descent {κ : Cardinal.{u}} [Fact κ.IsRegular] (I : Type u) [SemilatticeSup I]
    [Nonempty I] [IsCardinalFiltered I κ] {K : SSet.{u+1}}
    (h : HasCardinalLT K.N κ) (F : K ⟶ Spaces.{u}) (c : Vertex (cones F))
    (H : BoundaryAfter (power I) F c) : IsLimit F c := by
  let X := c.val.1.ob 0
  have a : c.val.1 = vertex X := MotMappingEnriched.vertex_eq _
  obtain ⟨p,l⟩ := comparisonExists h.small c a
  have := X.property
  have := Limit.rawLimit_kan F h.small
  exact limitOfWeakComparison h.small c a p l
    (weak_of_boundary p (Descent.compareTest h h.small c a p l H))

end GeoVolumeTwo.MotFilteredLimits.Tails

