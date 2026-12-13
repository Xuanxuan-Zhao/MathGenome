import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentGenerators
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotGerms
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanEdges
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanRealization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanTruncation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanComparison

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCoherentGenerators
open Mot MotSite Mot.Motivic SSet MotMappingCore MotMappingCore.Pointwise Mot.MappingCore
open MotGerms (Neighborhood forgetN)
open MotSpanEdges (line Truncated)
variable {k : Type u} [Field k] {X : Site k}

lemma liftVertex {A B : SSet.{u}} {p : A ⟶ B} (h : Mot.WeakEquivalence p)
    (b : Vertex B) : Nonempty (Vertex A) := by
  obtain ⟨X,Y,i,j,g,hi,hj,w,hg,_⟩ := h
  obtain ⟨t,_⟩ := hg.surjective (π₀.mk (j.app _ b))
  obtain ⟨z,_⟩ := MotFiltered.Pieces.ontoComponents i hi t
  exact ⟨(π₀.mk_surjective z).choose⟩

lemma representedArrow (M : Model k) (b c : Vertex (B k))
    (v : Vertex (Filtered.Obj ((evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c)))) :
    Nonempty (nerveEquiv b ⟶ nerveEquiv c) := by
  obtain ⟨pt,_,s,_,_,_,ev⟩ := M.yoneda
  obtain ⟨e,h,r,_,_,w,_⟩ := ev b (M.j.app _ c)
  obtain ⟨a⟩ := liftVertex w (ULift.up v)
  obtain ⟨m,_,hm⟩ := M.faithful b c
  obtain ⟨d⟩ := liftVertex hm a
  obtain ⟨l,r⟩ := Mot.MappingUniversal.mem (SSet.const (X := 𝟙_ SSet) d)
  exact ⟨nerve.homEquiv (MotMappingPointwise.edgeOf _ l r)⟩

abbrev index (x : (obj X).left) := (nerve (Neighborhood x)).op
abbrev restrict (x : (obj X).left) : P k ⟶ Mapping (index x) Spaces.{u} :=
  (pre (SSet.opFunctor.map (nerveMap (forgetN x)))).app _

lemma indexSmall (x : (obj X).left) : Small.{u} (index x).N := by
  have : Small.{u} (Site k) := (MotSite.smallSite k).2.1
  let data := fun a : Neighborhood x =>
    (⟨a.base,a.p,a.mark⟩ : Σ Y : Site k, (Y ⟶ X) ×
      (Spec ((obj X).left.residueField x) ⟶ (obj Y).left))
  have : Small.{u} (Neighborhood x) := by
    apply small_of_injective (f := data)
    rintro ⟨Y,p,h,m,w⟩ ⟨Z,q,i,n,v⟩ e
    obtain ⟨rfl,r⟩ := Sigma.mk.inj e
    cases eq_of_heq r
    rfl
  have : ∀ n : ℕ, Small.{u} (index x _⦋n⦌) := by
    intro n
    have : Small.{u} ((nerve (Neighborhood x)) _⦋n⦌) := by
      change Small.{u} (Fin (n+1) ⥤ Neighborhood x)
      infer_instance
    exact small_of_injective (opObjEquiv (X := nerve (Neighborhood x)) (n := Opposite.op ⦋n⦌)).injective
  have : ∀ n : ℕ, Small.{u} ((index x).nonDegenerate n) := fun n => inferInstance
  apply small_of_surjective (f := fun z : Σ n, (index x).nonDegenerate n => N.mk z.2.val z.2.property)
  intro z
  exact ⟨⟨z.dim,z.simplex,z.nonDegenerate⟩,rfl⟩

lemma stageEmpty (M : Model k) (x : (obj X).left) (c : Vertex (B k))
    (hc : IsEmpty (obj (nerveEquiv c)).left) (j : Vertex (index x)) :
    IsEmpty (Vertex (Filtered.Obj ((evaluate Spaces j).app _ ((M.j ≫ restrict x).app _ c)))) := by
  constructor
  intro v
  change Vertex (Filtered.Obj ((restrict x ≫ evaluate Spaces j).app _ (M.j.app _ c))) at v
  rw [restrict,eval_pre] at v
  obtain ⟨b,rfl⟩ := (opObjEquiv (X := nerve (Neighborhood x))).symm.surjective j
  obtain ⟨A,rfl⟩ := (nerveEquiv (C := Neighborhood x)).symm.surjective b
  obtain ⟨f⟩ := representedArrow M (nerveEquiv.symm A.base) c v
  exact hc.false ((A.mark ≫ MotSite.arrow f) default)

lemma componentLegs {J : SSet.{u+1}} (hJ : Small.{u} J.N)
    (Q : Mapping J Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor J _ Q)
    (D : Vertex (Mapping J Spaces.{u})) :
    ∃ l : ∀ j : Vertex J, Edge ((evaluate Spaces j).app _ D) (Q.app _ D),
      ∀ t : π₀ (Filtered.Obj (Q.app _ D)), ∃ j a, mapπ₀ (Filtered.action (l j)) a = t := by
  obtain ⟨F,rfl⟩ := MotFiltered.namedSurjective D
  obtain ⟨_,_,_,w⟩ := hQ
  obtain ⟨c,hc,ha,_⟩ := w F
  rw [← ha]
  obtain ⟨l,hl⟩ := MotFiltered.coconeLegs c
  have ev (j : Vertex J) : (evaluate Spaces j).app _ (Named F) = F.app _ j := by
    have eq : name F ≫ evaluate Spaces j = SSet.const j ≫ F := by
      unfold evaluate
      change CartesianMonoidalCategory.lift (SSet.const j) (𝟙 (𝟙_ SSet)) ≫ uncurry (name F) = _
      rw [name,uncurry_curry]
      rfl
    simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app eq (Opposite.op ⦋0⦌)) PUnit.unit
  suffices ∀ g : Vertex J → Vertex Spaces.{u}, (∀ j, g j = F.app _ j) →
      ∃ l : ∀ j, Edge (g j) (apex F c),
      ∀ t : π₀ (Filtered.Obj (apex F c)), ∃ j a, mapπ₀ (Filtered.action (l j)) a = t from
    this _ ev
  intro g hg
  have r : g = fun j => F.app _ j := funext hg
  rw [r]
  exact ⟨l,MotFiltered.Pieces.componentSurj F hJ c hc l hl⟩

lemma colimitEmpty {J : SSet.{u+1}} (hJ : Small.{u} J.N)
    (Q : Mapping J Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor J _ Q)
    (D : Vertex (Mapping J Spaces.{u}))
    (hD : ∀ j, IsEmpty (Vertex (Filtered.Obj ((evaluate Spaces j).app _ D)))) :
    IsEmpty (Vertex (Filtered.Obj (Q.app _ D))) := by
  obtain ⟨_,h⟩ := componentLegs hJ Q hQ D
  constructor
  intro v
  obtain ⟨j,t,_⟩ := h (π₀.mk v)
  obtain ⟨a,_⟩ := π₀.mk_surjective t
  exact (hD j).false a

lemma voidFalse {n : SimplexCategoryᵒᵖ} (a : Motivic.Void.{u}.obj n) : False := by
  unfold Motivic.Void at a
  rw [boundary_zero] at a
  exact a.property

lemma voidUnique {C : SSet.{u+1}} (f : Motivic.Void ⟶ C)
    (a b : Vertex (cocones f)) (h : apex f a = apex f b) : a = b := by
  refine Subtype.ext (Prod.ext h ?_)
  obtain ⟨p,hp⟩ := MotFiltered.namedSurjective a.val.2
  obtain ⟨q,hq⟩ := MotFiltered.namedSurjective b.val.2
  have e : p = q := by
    apply uncurry_injective
    ext n z
    exact (voidFalse z.1).elim
  exact hp.symm.trans ((congrArg Named e).trans hq)

def emptyIso (A B : SSet.{u}) (a : ∀ n, A.obj n → False) (b : ∀ n, B.obj n → False) :
    A ≅ B where
  hom := { app := fun n => ↾fun z => (a n z).elim
           naturality := by intros; ext z; exact (a _ z).elim }
  inv := { app := fun n => ↾fun z => (b n z).elim
           naturality := by intros; ext z; exact (b _ z).elim }
  hom_inv_id := by ext n z; exact (a _ z).elim
  inv_hom_id := by ext n z; exact (b _ z).elim

open MotMappingExistence.Crossing.Coend in
lemma voidColimit (F : Motivic.Void ⟶ Spaces.{u}) (d : Vertex (cocones F))
    (hd : IsEmpty (Vertex (Filtered.Obj (apex F d)))) : IsColimit F d := by
  have h : Small.{u} Motivic.Void.{u}.N := by
    have : IsEmpty Motivic.Void.{u}.N := ⟨fun z => voidFalse z.simplex⟩
    infer_instance
  let X := (apex F d).ob 0
  have a : ∀ n, (rawColimit F h).obj n → False := by
    rintro ⟨n⟩ z
    obtain ⟨m,w,_⟩ := MotFiltered.Pieces.tokens (F := F) (m := n) h z
    exact voidFalse w.1
  have b : ∀ n, X.val.obj n → False := fun n z =>
    hd.false (X.val.map (SimplexCategory.const ⦋0⦌ n.unop 0).op z)
  let i := emptyIso _ _ a b
  obtain ⟨c,hc,e,_⟩ := MotFiltered.Pieces.canonical F h X i.hom (anodyneExtensions.of_isIso _)
  rwa [← voidUnique F c d (e.trans (MotMappingEnriched.vertex_eq _).symm)]

theorem emptyGenerator (M : Model k) (x : (obj X).left)
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor _ _ Q)
    (f : Motivic.Void ⟶ B k) (d : Vertex (cocones f)) (hd : EmptyValue d) :
    ∃ e, MappingPointwise.imageCocone (M.j ≫ restrict x ≫ Q) f d e ∧
      IsColimit (f ≫ M.j ≫ restrict x ≫ Q) e := by
  apply (MotMappingPointwise.imageCocone_iff _ _ _).mpr
  apply voidColimit
  exact colimitEmpty (indexSmall x) Q hQ ((M.j ≫ restrict x).app _ (apex f d))
    (stageEmpty M x (apex f d) hd)

lemma mappingPullback {W U V Z : SSet.{u}} {a : W ⟶ U} {b : W ⟶ V}
    {j : U ⟶ Z} {p : V ⟶ Z} (h : IsPushout a b j p) (T : SSet.{u}) :
    IsPullback ((pre j).app T) ((pre p).app T) ((pre a).app T) ((pre b).app T) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · simpa only [pre_map,NatTrans.comp_app] using congrArg (fun f => (pre f).app T) h.w
  · intro R f g u v
    apply uncurry_injective
    apply ((tensorRight R).map_isPushout h).hom_ext
    · simpa only [uncurry_pre_app] using! congrArg uncurry u
    · simpa only [uncurry_pre_app] using! congrArg uncurry v
  · intro R f g e
    have w := (tensorRight R).map_isPushout h
    have r : (tensorRight R).map a ≫ uncurry f = (tensorRight R).map b ≫ uncurry g := by
      simpa only [uncurry_pre_app] using! congrArg uncurry e
    refine ⟨curry (w.desc _ _ r),?_,?_⟩
    · apply uncurry_injective
      rw [uncurry_pre_app,uncurry_curry]
      exact w.inl_desc _ _ r
    · apply uncurry_injective
      rw [uncurry_pre_app,uncurry_curry]
      exact w.inr_desc _ _ r

open scoped SSet.modelCategoryQuillen
open HomotopicalAlgebra (Fibration)

theorem discreteSquare (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    {Z U V W : Site k} (j : U ⟶ Z) (p : V ⟶ Z) (a : W ⟶ U) (b : W ⟶ V)
    (he : Elementary (MotSite.arrow j) (MotSite.arrow p))
    (hs : IsPullback (MotSite.arrow a) (MotSite.arrow b) (MotSite.arrow j) (MotSite.arrow p))
    (T : SSet.{u}) [T.KanComplex] :
    let D := MotGerms.H x ⋙ MotGerms.discreteModel
    IsPullback ((pre (D.map j)).app T) ((pre (D.map p)).app T)
      ((pre (D.map a)).app T) ((pre (D.map b)).app T) ∧
      Fibration ((pre (D.map b)).app T) := by
  obtain ⟨hb,h⟩ := (MotGerms.generators x).2 j p a b he hs
  refine ⟨mappingPullback (MotGerms.discreteModel.map_isPushout h) T,?_⟩
  let D := MotGerms.H x ⋙ MotGerms.discreteModel
  have : ∀ n, Mono ((D.map b).app n) := fun _ => hb
  have : Mono (D.map b) := NatTrans.mono_of_mono_app _
  exact inferInstanceAs (Fibration ((pre (D.map b)).app T))

section Nerve
set_option backward.isDefEq.respectTransparency false
open Mot.MappingUniversal
variable {C : Type (u+1)} [Category.{u} C] {x y : Vertex (nerve C)}
    {A : SSet.{u+1}}

def cross (p : A ⟶ mappingSpace x y) (z : A _⦋1⦌) : Edge x y := by
  let F := uncurry (p ≫ forgetEndpoints x y)
  have s (i : Fin 2) : (nerve C).δ i (F.app _ (line,z)) =
      ((p ≫ forgetEndpoints x y) ≫ evalAt _ 1 i.rev).app _ (A.δ i z) := by
    unfold F
    erw [← δ_naturality_apply,← end_uncurry]
    apply congrArg (F.app _)
    refine Prod.ext ?_ rfl
    apply stdSimplex.objEquiv.injective
    ext v; fin_cases i <;> fin_cases v <;> rfl
  refine ⟨F.app _ (line,z),?_,?_⟩
  · have w := s 1
    erw [(mem p).1,constVertex] at w
    exact w
  · have w := s 0
    erw [(mem p).2,constVertex] at w
    exact w

lemma cross_source (p : A ⟶ mappingSpace x y) (z : A _⦋1⦌) :
    cross p (A.σ 0 (A.δ 1 z)) = cross p z := by
  let F := uncurry (p ≫ forgetEndpoints x y)
  have t : Edge.CompStruct (cross p (A.σ 0 (A.δ 1 z))) (.id y) (cross p z) := by
    refine ⟨F.app _ ((Δ[1] : SSet).σ 1 line,A.σ 0 z),?_,?_,?_⟩
    · change (nerve C).δ 2 (F.app _ ((Δ[1] : SSet).σ 1 line,A.σ 0 z)) = _
      erw [← δ_naturality_apply]
      change F.app _ (_,A.δ 2 (A.σ 0 z)) = _
      rw [show A.δ 2 (A.σ 0 z) = A.σ 0 (A.δ 1 z) from δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) z]
      apply congrArg (F.app _)
      refine Prod.ext ?_ rfl
      apply stdSimplex.objEquiv.injective
      ext v; fin_cases v <;> rfl
    · change (nerve C).δ 0 (F.app _ ((Δ[1] : SSet).σ 1 line,A.σ 0 z)) = _
      erw [← δ_naturality_apply]
      have w : atEnd 1 A ≫ F = SSet.const y := (end_uncurry _ _).trans (mem p).2
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋1⦌)) z
      have ee : (SSet.const (X := A) y).app _ z = (nerve C).σ 0 y := by
        change (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = _
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl
      refine Eq.trans ?_ (e.trans ee)
      apply congrArg (F.app _)
      refine Prod.ext ?_ (δ_comp_σ_self_apply 0 z)
      apply stdSimplex.objEquiv.injective
      ext v; fin_cases v <;> rfl
    · change (nerve C).δ 1 (F.app _ ((Δ[1] : SSet).σ 1 line,A.σ 0 z)) = _
      erw [← δ_naturality_apply]
      apply congrArg (F.app _)
      refine Prod.ext ?_ (δ_comp_σ_succ_apply 0 z)
      apply stdSimplex.objEquiv.injective
      ext v; fin_cases v <;> rfl
  apply nerve.homEquiv.injective
  have e := nerve.homEquiv_comp t
  erw [nerve.homEquiv_id,Category.comp_id] at e
  exact e

lemma cross_target (p : A ⟶ mappingSpace x y) (z : A _⦋1⦌) :
    cross p (A.σ 0 (A.δ 0 z)) = cross p z := by
  let F := uncurry (p ≫ forgetEndpoints x y)
  let s : (Δ[1] ⊗ A) _⦋2⦌ := ((Δ[1] : SSet).σ 0 line,A.σ 1 z)
  have t : Edge.CompStruct (.id x) (cross p (A.σ 0 (A.δ 0 z))) (cross p z) := by
    refine ⟨F.app _ s,?_,?_,?_⟩
    · change (nerve C).δ 2 (F.app _ s) = _
      erw [← δ_naturality_apply]
      have w : atEnd 0 A ≫ F = SSet.const x := (end_uncurry _ _).trans (mem p).1
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋1⦌)) z
      have ee : (SSet.const (X := A) x).app _ z = (nerve C).σ 0 x := by
        change (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = _
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl
      refine Eq.trans ?_ (e.trans ee)
      apply congrArg (F.app _)
      refine Prod.ext ?_ (δ_comp_σ_succ_apply 1 z)
      apply stdSimplex.objEquiv.injective
      ext v; fin_cases v <;> rfl
    · change (nerve C).δ 0 (F.app _ s) = _
      erw [← δ_naturality_apply]
      apply congrArg (F.app _)
      refine Prod.ext ?_ (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) z)
      apply stdSimplex.objEquiv.injective
      ext v; fin_cases v <;> rfl
    · change (nerve C).δ 1 (F.app _ s) = _
      erw [← δ_naturality_apply]
      apply congrArg (F.app _)
      refine Prod.ext ?_ (δ_comp_σ_self_apply 1 z)
      apply stdSimplex.objEquiv.injective
      ext v; fin_cases v <;> rfl
  apply nerve.homEquiv.injective
  have e := nerve.homEquiv_comp t
  erw [nerve.homEquiv_id,Category.id_comp] at e
  exact e

lemma cross_ext (p q : A ⟶ mappingSpace x y) (h : ∀ z, cross p z = cross q z) : p = q := by
  let F := fun r : A ⟶ mappingSpace x y => uncurry (r ≫ forgetEndpoints _ _)
  have agree (z : (Δ[1] ⊗ A) _⦋1⦌) : (F p).app _ z = (F q).app _ z := by
    have fixed (i : Fin 2) (e : z = (atEnd i A).app _ z.2) : (F p).app _ z = (F q).app _ z := by
      refine (congrArg ((F p).app _) e).trans (Eq.trans ?_ (congrArg ((F q).app _) e.symm)) 
      change (atEnd i A ≫ F p).app _ _ = (atEnd i A ≫ F q).app _ _
      unfold F
      rw [end_uncurry,end_uncurry]
      fin_cases i
      · erw [(mem p).1,(mem q).1]
      · erw [(mem p).2,(mem q).2]
    by_cases h0 : stdSimplex.asOrderHom z.1 1 = 0
    · apply fixed 0
      refine Prod.ext ?_ rfl
      apply stdSimplex.ext
      intro i
      exact le_antisymm (((stdSimplex.asOrderHom z.1).monotone (Fin.le_last i)).trans h0.le) (Fin.zero_le _)
    by_cases h1 : stdSimplex.asOrderHom z.1 0 = 1
    · apply fixed 1
      refine Prod.ext ?_ rfl
      apply stdSimplex.ext
      intro i
      exact le_antisymm (Fin.le_last _) (h1.ge.trans ((stdSimplex.asOrderHom z.1).monotone (Fin.zero_le i)))
    have e : z = (line,z.2) := by
      refine Prod.ext ?_ rfl
      apply stdSimplex.ext
      intro i
      change stdSimplex.asOrderHom z.1 i = i
      fin_cases i
      · exact (show ∀ i : Fin 2, i ≠ 1 → i = 0 by decide) _ h1
      · exact (show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) _ h0
    exact (congrArg ((F p).app _) e).trans ((congrArg Edge.edge (h z.2)).trans
      (congrArg ((F q).app _) e.symm))
  apply mapExt
  apply uncurry_injective
  change F p = F q
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  have edges (d : ⦋1⦌ ⟶ n.unop) :
      (nerve C).map d.op ((F p).app _ z) = (nerve C).map d.op ((F q).app _ z) := by
    rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply]
    exact agree _
  apply CategoryTheory.Functor.hext
  · intro i
    exact congrArg (fun t : ComposableArrows C 1 => t.obj 0) (edges (SimplexCategory.const _ _ i))
  · intro i j f
    exact (show ∀ a b : ComposableArrows C 1, a = b → HEq a.hom b.hom from
      fun _ _ eq => eq ▸ HEq.rfl) _ _ (edges (SimplexCategory.mkOfLe i j (leOfHom f)))

lemma cross_comp {D : SSet.{u+1}} (g : D ⟶ A) (p : A ⟶ mappingSpace x y) (z : D _⦋1⦌) :
    cross (g ≫ p) z = cross p (g.app _ z) := by
  apply Edge.ext
  change (uncurry ((g ≫ p) ≫ forgetEndpoints _ _)).app _ (line,z) = _
  rw [Category.assoc,uncurry_natural_left]
  rfl

lemma cross_constant {n : ℕ} (p : Δ[n] ⟶ mappingSpace x y) (z : (Δ[n] : SSet) _⦋1⦌) :
    cross p z = cross p ((Δ[n] : SSet).σ 0 (stdSimplex.obj₀Equiv.symm 0)) := by
  let a := (Δ[n] : SSet.{u+1}).δ 1 z
  let b := stdSimplex.obj₀Equiv a
  let e : (Δ[n] : SSet.{u+1}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 b (Fin.zero_le _))
  have s : (Δ[n] : SSet).δ 1 e = stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have t : (Δ[n] : SSet).δ 0 e = a := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [← cross_source p z,← s,cross_source p e,← cross_target p e,t]

def readEdge (a : Vertex (mappingSpace x y)) : Edge x y :=
  cross (𝟙 _) ((mappingSpace x y).σ 0 a)

lemma readEdge_inj : Function.Injective (readEdge (x := x) (y := y)) := by
  intro a b e
  have h : SSet.const (X := 𝟙_ SSet) a = SSet.const b := by
    apply cross_ext
    intro z
    rw [← Category.comp_id (SSet.const a),← Category.comp_id (SSet.const b),cross_comp,cross_comp]
    unfold SSet.const
    change cross (𝟙 _) ((mappingSpace x y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) =
      cross (𝟙 _) ((mappingSpace x y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b)
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    exact e
  simpa only [constVertex] using ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

lemma nerveConstant {n : ℕ} (p : Δ[n] ⟶ mappingSpace x y) :
    p = SSet.const (p.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  apply cross_ext
  intro z
  rw [cross_constant p z,← Category.comp_id p,cross_comp,
    ← Category.comp_id (SSet.const _),cross_comp]
  erw [σ_naturality_apply]
  have e : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
  change _ = cross (𝟙 _) ((mappingSpace x y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _)
  rw [e]; rfl

open MotMappingPointwise in
lemma readEdge_surj : Function.Surjective (readEdge (x := x) (y := y)) := by
  intro e
  let a := name (SSet.yonedaEquiv.symm e.edge)
  have w : readSimplex a = e.edge := by
    unfold a readSimplex name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have eq (i : Fin 2) : a ≫ evalAt _ 1 i = SSet.const ((nerve C).δ i.rev e.edge) := by
    let z : Vertex (nerve C) := (a ≫ evalAt _ 1 i).app _ PUnit.unit
    have l : a ≫ evalAt _ 1 i = SSet.const z := by
      unfold z
      rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    have v := readEnd a z i l
    rw [w] at v
    exact l.trans (congrArg (SSet.const (X := pt)) v.symm)
  let p := restrictTo (x := x) (y := y) a
    ((eq 0).trans (congrArg (SSet.const (X := pt)) e.src_eq))
    ((eq 1).trans (congrArg (SSet.const (X := pt)) e.tgt_eq))
  refine ⟨p.app _ PUnit.unit,?_⟩
  unfold readEdge
  rw [← σ_naturality_apply,← cross_comp,Category.comp_id]
  apply Edge.ext
  exact w

def homVertex (x y : Vertex (nerve C)) :
    ULift.{u+1} (nerveEquiv x ⟶ nerveEquiv y) ≃ Vertex (mappingSpace x y) :=
  Equiv.ulift.trans (nerve.homEquiv.symm.trans
    (Equiv.ofBijective readEdge ⟨readEdge_inj,readEdge_surj⟩).symm)

def nerveComparison (x y : Vertex (nerve C)) :
    (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u+1} (nerveEquiv x ⟶ nerveEquiv y)) ⟶
      mappingSpace x y where
  app n := ↾fun f => (SSet.const (X := 𝟙_ SSet) (homVertex x y f)).app n PUnit.unit
  naturality n m g := by
    ext f
    exact NatTrans.naturality_apply (SSet.const (X := 𝟙_ SSet) (homVertex x y f)) g PUnit.unit

instance nerveComparisonIso : IsIso (nerveComparison x y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  constructor
  · intro a b e
    have w := congrArg ((mappingSpace x y).map (SimplexCategory.const ⦋0⦌ n 0).op) e
    change (mappingSpace x y).map _ ((SSet.const (X := 𝟙_ SSet) (homVertex x y a)).app _ PUnit.unit) =
      (mappingSpace x y).map _ ((SSet.const (X := 𝟙_ SSet) (homVertex x y b)).app _ PUnit.unit) at w
    rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply,constVertex,constVertex] at w
    exact (homVertex x y).injective w
  · intro a
    let p : Δ[n.len] ⟶ mappingSpace x y := SSet.yonedaEquiv.symm a
    obtain ⟨f,hf⟩ := (homVertex x y).surjective (p.app _ (stdSimplex.obj₀Equiv.symm 0))
    refine ⟨f,?_⟩
    have w := nerveConstant p
    rw [← hf] at w
    have e := congrArg SSet.yonedaEquiv w.symm
    unfold p at e
    rw [Equiv.apply_symm_apply] at e
    exact e
end Nerve

lemma stageComparison (M : Model k) (b c : Vertex (B k)) :
    let Z := Filtered.Obj ((evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c))
    ∃ e : mappingSpace b c ⟶ SSet.uliftFunctor.{u+1,u}.obj Z,
      Mot.WeakEquivalence (nerveComparison b c ≫ e) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have := mappingKan b c
  have := mappingKan (M.j.app _ b) (M.j.app _ c)
  let z := (evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c)
  have : (Filtered.Obj z).KanComplex := (z.ob 0).property
  have := MotMappingEnriched.liftKan (Filtered.Obj z)
  obtain ⟨pt,_,_,_,_,_,ev⟩ := M.yoneda
  obtain ⟨e,h,r,_,_,w,_⟩ := ev b (M.j.app _ c)
  obtain ⟨m,_,hm⟩ := M.faithful b c
  refine ⟨m ≫ e ≫ r,?_⟩
  have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u+1} (nerveEquiv b ⟶ nerveEquiv c)) : SSet) :=
    HomotopicalAlgebra.isFibrant_of_fibration (nerveComparison b c)
  apply (MotKan.weakIso _).mpr
  exact (MotKan.anodyneIso _ (anodyneExtensions.of_isIso _)).comp
    (((MotKan.weakIso _).mp hm).comp ((MotKan.weakIso _).mp w))

def componentsConstant (D : Type (u+1)) :
    D ≃ π₀ ((Functor.const SimplexCategoryᵒᵖ).obj D : SSet.{u+1}) where
  toFun d := π₀.mk d
  invFun := π₀.lift (fun x => x) (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
  left_inv d := by rw [π₀.lift_mk]
  right_inv d := by induction d; rw [π₀.lift_mk]

def componentsLift (Y : SSet.{u}) :
    π₀ (SSet.uliftFunctor.{u+1,u}.obj Y) ≃ π₀ Y where
  toFun := π₀.lift (fun a => π₀.mk (X := Y) a.down) (by
    intro a b e
    exact π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
  invFun := π₀.lift (fun a => π₀.mk (X := SSet.uliftFunctor.{u+1,u}.obj Y) (ULift.up a)) (by
    intro a b e
    exact π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
  left_inv d := by induction d; rfl
  right_inv d := by induction d; rfl

def stageComponents (M : Model k) (b c : Vertex (B k)) :
    (nerveEquiv b ⟶ nerveEquiv c) ≃
      π₀ (Filtered.Obj ((evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c))) := by
  let z := (evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c)
  have : (Filtered.Obj z).KanComplex := (z.ob 0).property
  have := MotMappingEnriched.liftKan (Filtered.Obj z)
  have := mappingKan b c
  have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u+1} (nerveEquiv b ⟶ nerveEquiv c)) : SSet) :=
    HomotopicalAlgebra.isFibrant_of_fibration (nerveComparison b c)
  let e := (stageComparison M b c).choose
  have w := (MotKan.weakIso _).mp (stageComparison M b c).choose_spec
  exact Equiv.ulift.symm.trans ((componentsConstant _).trans
    ((Equiv.ofBijective _ w.1).trans (componentsLift (Filtered.Obj z))))

abbrev neighborhoodVertex (x : (obj X).left) (A : Neighborhood x) : Vertex (index x) :=
  opObjEquiv.symm (nerveEquiv.symm A)

def atNeighborhood (M : Model k) (x : (obj X).left) (c : Vertex (B k))
    (A : Neighborhood x) :
    (A.base ⟶ nerveEquiv c) ≃ π₀ (Filtered.Obj
      ((evaluate Spaces (neighborhoodVertex x A)).app _ ((M.j ≫ restrict x).app _ c))) := by
  change _ ≃ π₀ (Filtered.Obj ((restrict x ≫ evaluate Spaces (neighborhoodVertex x A)).app _
    (M.j.app _ c)))
  rw [restrict,eval_pre]
  exact stageComponents M (nerveEquiv.symm A.base) c

theorem germRepresentatives (M : Model k) (x : (obj X).left)
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor _ _ Q)
    (c : Vertex (B k)) :
    let D := (M.j ≫ restrict x).app _ c
    ∃ l : ∀ A : Neighborhood x,
        Edge ((evaluate Spaces (neighborhoodVertex x A)).app _ D) (Q.app _ D),
      ∀ t : π₀ (Filtered.Obj (Q.app _ D)), ∃ (A : Neighborhood x) (f : A.base ⟶ nerveEquiv c),
        mapπ₀ (Filtered.action (l A)) (atNeighborhood M x c A f) = t := by
  intro D
  obtain ⟨l,h⟩ := componentLegs (indexSmall x) Q hQ D
  refine ⟨fun A => l (neighborhoodVertex x A),fun t => ?_⟩
  obtain ⟨j,a,e⟩ := h t
  obtain ⟨b,rfl⟩ := (opObjEquiv (X := nerve (Neighborhood x))).symm.surjective j
  obtain ⟨A,rfl⟩ := (nerveEquiv (C := Neighborhood x)).symm.surjective b
  refine ⟨A,(atNeighborhood M x c A).symm a,?_⟩
  rw [Equiv.apply_symm_apply]
  exact e

theorem germNonempty (M : Model k) (x : (obj X).left)
    [EssentiallySmall.{u} (Neighborhood x)]
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor _ _ Q)
    (c : Vertex (B k)) :
    Nonempty (π₀ (Filtered.Obj ((M.j ≫ restrict x ≫ Q).app _ c))) ↔
      Nonempty ((MotGerms.H x).obj (nerveEquiv c)) := by
  obtain ⟨l,h⟩ := germRepresentatives M x Q hQ c
  constructor
  · rintro ⟨t⟩
    obtain ⟨A,f,_⟩ := h t
    exact ⟨MotGerms.rep A f⟩
  · rintro ⟨t⟩
    obtain ⟨A,f,_⟩ := MotGerms.reps t
    exact ⟨mapπ₀ (Filtered.action (l A)) (atNeighborhood M x c A f)⟩

namespace RefinementCone
open Opposite
variable {I : Type (u+1)} [Category.{u} I] {K : SSet.{u+1}}

-- Restrict the cofilteredness condition to the finitely many objects and arrows.
def Seen (f : K ⟶ (nerve I).op) (Y : I) : Prop :=
  ∃ v : Vertex K, nerveEquiv (opObjEquiv (f.app _ v)) = Y

lemma seenAt (f : K ⟶ (nerve I).op) {m : SimplexCategoryᵒᵖ} (z : K.obj m)
    (i : Fin (m.unop.len+1)) : Seen f ((opObjEquiv (f.app _ z)).obj i) := by
  let d := SimplexCategory.const ⦋0⦌ m.unop i
  refine ⟨K.map (SimplexCategory.rev.map d).op z,?_⟩
  erw [NatTrans.naturality_apply,op_map,Equiv.apply_symm_apply,SimplexCategory.rev_map_rev_map]
  rfl

structure Bound (f : K ⟶ (nerve I).op) where
  point : I
  leg : ∀ {Y : I}, Seen f Y → (point ⟶ Y)
  comm : ∀ (m : SimplexCategoryᵒᵖ) (z : K.obj m) (i j : Fin (m.unop.len+1)) (g : i ⟶ j),
    leg (seenAt f z i) ≫ (opObjEquiv (f.app _ z)).map g = leg (seenAt f z j)

lemma hasBound [IsCofiltered I] [K.Finite] (f : K ⟶ (nerve I).op) : Nonempty (Bound f) := by
  classical
  let O := (Set.finite_range (fun v : Vertex K => nerveEquiv (opObjEquiv (f.app _ v)))).toFinset
  have mem {Y : I} (h : Seen f Y) : Y ∈ O := (Set.Finite.mem_toFinset _).mpr h
  let code (e : K _⦋1⦌) : Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y :=
    ⟨_,_,mem (seenAt f e 0),mem (seenAt f e 1),(opObjEquiv (f.app _ e)).hom⟩
  obtain ⟨y,l,w⟩ := IsCofiltered.inf_exists O (Set.finite_range code).toFinset
  refine ⟨y,fun h => l (mem h),?_⟩
  intro m z i j g
  apply w
  apply (Set.Finite.mem_toFinset _).mpr
  let d := SimplexCategory.mkOfLe i j (leOfHom g)
  refine ⟨K.map (SimplexCategory.rev.map d).op z,?_⟩
  have he : opObjEquiv (f.app _ (K.map (SimplexCategory.rev.map d).op z)) =
      (nerve I).map d.op (opObjEquiv (f.app _ z)) := by
    erw [NatTrans.naturality_apply,op_map,Equiv.apply_symm_apply,SimplexCategory.rev_map_rev_map]
    rfl
  have aux (a b : ComposableArrows I 1) (e : a = b)
      (h₁ : a.obj 0 ∈ O) (h₂ : a.obj 1 ∈ O) (h₃ : b.obj 0 ∈ O) (h₄ : b.obj 1 ∈ O) :
      (⟨_,_,h₁,h₂,a.hom⟩ : Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) =
        ⟨_,_,h₃,h₄,b.hom⟩ := by subst b; rfl
  exact aux _ _ he _ _ _ _

variable {f : K ⟶ (nerve I).op}

def Bound.family (b : Bound f) {m : SimplexCategoryᵒᵖ}
    (a : (nerve I).obj m) (ha : ∀ i, Seen f (a.obj i))
    (w : ∀ i j (g : i ⟶ j), b.leg (ha i) ≫ a.map g = b.leg (ha j)) :
    (Functor.const _).obj b.point ⟶ a where
  app i := b.leg (ha i)
  naturality i j g := by exact (Category.id_comp _).trans (w i j g).symm

def sweep {n : ℕ} {a d : Fin (n+1) ⥤ I} (p : a ⟶ d) (t : Fin (n+1) →o Fin 2) :
    Fin (n+1) ⥤ I :=
  (t.monotone.functor ⋙ ComposableArrows.mk₁ p).prod' (𝟭 _) ⋙ CategoryTheory.Functor.uncurry.obj (𝟭 _)

lemma sweep_pre {n m : ℕ} {a d : Fin (n+1) ⥤ I} (p : a ⟶ d)
    (t : Fin (n+1) →o Fin 2) (v : Fin (m+1) →o Fin (n+1)) :
    sweep (Functor.whiskerLeft v.monotone.functor p) (t.comp v) =
      v.monotone.functor ⋙ sweep p t := by
  apply Functor.hext
  · intro i
    change ((ComposableArrows.mk₁ (Functor.whiskerLeft v.monotone.functor p)).obj (t (v i))).obj i = ((ComposableArrows.mk₁ p).obj (t (v i))).obj (v i)
    generalize t (v i) = j
    fin_cases j <;> rfl
  · intro i j g
    have aux (r s : Fin 2) (h : r ≤ s) :
        HEq (((ComposableArrows.mk₁ (Functor.whiskerLeft v.monotone.functor p)).map
          (homOfLE h)).app i ≫ ((ComposableArrows.mk₁ (Functor.whiskerLeft v.monotone.functor p)).obj s).map g)
          (((ComposableArrows.mk₁ p).map (homOfLE h)).app (v i) ≫
            ((ComposableArrows.mk₁ p).obj s).map (v.monotone.functor.map g)) := by
      fin_cases r <;> fin_cases s <;> first | rfl | exact (by decide : ¬ (1 : Fin 2) ≤ 0) h |>.elim
    exact aux _ _ ((t.comp v).monotone (leOfHom g))

lemma sweep_zero {n : ℕ} {a d : Fin (n+1) ⥤ I} (p : a ⟶ d) :
    sweep p (OrderHom.const _ 0) = a := by
  apply Functor.hext
  · intro; rfl
  intro i j g
  exact heq_of_eq (Category.id_comp (a.map g))

lemma sweep_one {n : ℕ} {a d : Fin (n+1) ⥤ I} (p : a ⟶ d) :
    sweep p (OrderHom.const _ 1) = d := by
  apply Functor.hext
  · intro; rfl
  intro i j g
  exact heq_of_eq (Category.id_comp (d.map g))

def Bound.prism (b : Bound f) : Δ[1] ⊗ K ⟶ (nerve I).op where
  app m := ↾fun z => opObjEquiv.symm (sweep
    (b.family (opObjEquiv (f.app _ z.2)) (seenAt f z.2) (b.comm m z.2))
    (SimplexCategory.rev.map (stdSimplex.objEquiv z.1)).toOrderHom)
  naturality := by
    intro m n g
    apply ConcreteCategory.hom_ext
    intro z
    let t := stdSimplex.objEquiv z.1
    let v := (SimplexCategory.rev.map g.unop).toOrderHom
    let l := (SimplexCategory.rev.map t).toOrderHom
    apply opObjEquiv.injective
    change sweep (b.family (opObjEquiv (f.app _ (K.map g z.2))) _ _) _ =
      v.monotone.functor ⋙ sweep (b.family (opObjEquiv (f.app _ z.2)) _ _) l
    refine Eq.trans ?_ (sweep_pre (b.family _ (seenAt f z.2) (b.comm m z.2)) l v)
    have a : opObjEquiv (f.app _ (K.map g z.2)) =
        (nerve I).map (SimplexCategory.rev.map g.unop).op (opObjEquiv (f.app _ z.2)) := by
      rw [NatTrans.naturality_apply]; rfl
    have e : (SimplexCategory.rev.map (stdSimplex.objEquiv ((Δ[1] : SSet).map g z.1))).toOrderHom =
        l.comp v := by
      apply OrderHom.ext; funext i
      change (t.toOrderHom (g.unop.toOrderHom i.rev)).rev =
        (t.toOrderHom (g.unop.toOrderHom i.rev).rev.rev).rev
      rw [Fin.rev_rev]
    have aux (a₁ a₂ : (nerve I).obj n) (ea : a₁ = a₂)
        (h₁ : ∀ i, Seen f (a₁.obj i)) (h₂ : ∀ i, Seen f (a₂.obj i))
        (w₁ : ∀ i j (g : i ⟶ j), b.leg (h₁ i) ≫ a₁.map g = b.leg (h₁ j))
        (w₂ : ∀ i j (g : i ⟶ j), b.leg (h₂ i) ≫ a₂.map g = b.leg (h₂ j))
        (t₁ t₂ : Fin (n.unop.len+1) →o Fin 2) (et : t₁ = t₂) :
        sweep (b.family a₁ h₁ w₁) t₁ = sweep (b.family a₂ h₂ w₂) t₂ := by
      subst a₂ t₂; rfl
    exact aux _ _ a _ (fun i => seenAt f z.2 (v i)) _
      (fun i j k => b.comm _ z.2 _ _ (v.monotone.functor.map k)) _ _ e

lemma Bound.start (b : Bound f) : atEnd 0 K ≫ b.prism = f := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply opObjEquiv.injective
  exact sweep_one (b.family _ (seenAt f z) (b.comm m z))

lemma Bound.stop (b : Bound f) :
    atEnd 1 K ≫ b.prism = SSet.const (opObjEquiv.symm (nerveEquiv.symm b.point)) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply opObjEquiv.injective
  exact sweep_zero (b.family _ (seenAt f z) (b.comm m z))

open MotSpanTruncation.Interval (prismCocone)

theorem filteredOpNerve [IsCofiltered I] : FilteredAt Cardinal.aleph0.{u} (nerve I).op := by
  refine ⟨quasiOp _,?_⟩
  intro A h f
  rw [Cardinal.lift_aleph0,Cardinal.lift_lt_aleph0,Cardinal.mk_lt_aleph0_iff] at h
  have : A.Finite := ⟨h⟩
  obtain ⟨b⟩ := hasBound f
  exact prismCocone f _ b.prism b.start b.stop
end RefinementCone

theorem indexFiltered (x : (obj X).left) : FilteredAt Cardinal.aleph0.{u} (index x) := by
  have := (MotGerms.filtered x).2
  exact RefinementCone.filteredOpNerve

namespace Discreteness
open Mot.MappingUniversal
variable {Y Z : SSet.{u}} {n : ℕ}

open MotSpanEdges.Discreteness (atOfNull ofIso constantTruncated filteredTruncated namedEval)

abbrev up (Y : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj Y

def lower {y : Vertex Y} (a : sphereRep n (C := up Y) (ULift.up y)) : sphereRep n y := by
  refine ⟨{ app := fun m => ↾fun z => (a.val.app m ⟨z.down⟩).down
            naturality := ?_ },?_⟩
  · intro m l g
    ext z
    exact congrArg ULift.down (NatTrans.naturality_apply a.val g ⟨z.down⟩)
  · ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a.property m)
      ⟨⟨z.val.down⟩,z.property⟩)

def raise {y : Vertex Y} (a : sphereRep n y) : sphereRep n (C := up Y) (ULift.up y) := by
  refine ⟨{ app := fun m => ↾fun z => ULift.up (a.val.app m ⟨z.down⟩)
            naturality := ?_ },?_⟩
  · intro m l g
    ext z
    exact congrArg ULift.up (NatTrans.naturality_apply a.val g ⟨z.down⟩)
  · ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app a.property m)
      ⟨⟨z.val.down⟩,z.property⟩)

lemma lowerHomotopy {y : Vertex Y} {a b : sphereRep n (C := up Y) (ULift.up y)}
    (h : relHomotopic a b) : relHomotopic (lower a) (lower b) := by
  obtain ⟨H,l,r,w⟩ := h
  let G : Δ[n] ⊗ Δ[1] ⟶ Y :=
    { app := fun m => ↾fun z => (H.app m (⟨z.1.down⟩,⟨z.2.down⟩)).down
      naturality := by
        intro m k g
        ext z
        let a : (Δ[n] ⊗ Δ[1] : SSet.{u+1}).obj m := (⟨z.1.down⟩,⟨z.2.down⟩)
        have eq := NatTrans.naturality_apply H g a
        exact congrArg (fun t : (up Y).obj k => t.down) eq }
  refine ⟨G,?_,?_,?_⟩
  · ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app l m) ⟨z.down⟩)
  · ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app r m) ⟨z.down⟩)
  · ext m z
    let a : ((∂Δ[n] : SSet.{u+1}) ⊗ Δ[1]).obj m := (⟨⟨z.1.val.down⟩,z.1.property⟩,⟨z.2.down⟩)
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app w m) a
    exact congrArg (fun t : (up Y).obj m => t.down) eq

lemma ofLift (h : Truncated (up Y)) : Truncated Y := by
  intro y
  apply atOfNull
  intro m a
  have e := (h (ULift.up y) m).elim (Quot.mk _ (raise a)) (Quot.mk _ (raise (MotSpanEdges.Discreteness.base y (m+1))))
  exact congrArg (Quot.map lower (fun _ _ w => lowerHomotopy w)) e

theorem represented (M : Model k) (b c : Vertex (B k)) :
    Truncated (Filtered.Obj ((evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c))) := by
  let z := (evaluate Spaces (opObjEquiv.symm b)).app _ (M.j.app _ c)
  have : (Filtered.Obj z).KanComplex := (z.ob 0).property
  have := MotMappingEnriched.liftKan (Filtered.Obj z)
  have := mappingKan b c
  have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u+1} (nerveEquiv b ⟶ nerveEquiv c)) : SSet) :=
    HomotopicalAlgebra.isFibrant_of_fibration (nerveComparison b c)
  obtain ⟨e,h⟩ := stageComparison M b c
  exact ofLift (ofIso ((MotKan.weakIso _).mp h) (constantTruncated _))

theorem germ (M : Model k) (x : (obj X).left)
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor _ _ Q)
    (c : Vertex (B k)) : Truncated (Filtered.Obj ((M.j ≫ restrict x ≫ Q).app _ c)) := by
  let D := (M.j ≫ restrict x).app _ c
  obtain ⟨F,hF⟩ := MotFiltered.namedSurjective D
  obtain ⟨_,_,_,w⟩ := hQ
  obtain ⟨d,hd,ha,_⟩ := w F
  change Truncated (Filtered.Obj (Q.app _ D))
  rw [← hF,← ha]
  apply filteredTruncated (indexSmall x) (indexFiltered x) F d hd
  intro j
  rw [← namedEval,hF]
  change Truncated (Filtered.Obj ((restrict x ≫ evaluate Spaces j).app _ (M.j.app _ c)))
  rw [restrict,eval_pre]
  exact represented M (opObjEquiv ((SSet.opFunctor.map (nerveMap (forgetN x))).app _ j)) c
end Discreteness

namespace Components
open Mot.MappingUniversal MotMappingPointwise
open MotMappingEnriched (reverse lifted family coherent)
open MotFiltered.Pieces (arrow_action arrow piTriangle)
open Opposite
variable {C D : SSet.{u+1}} {a b c : Vertex C}

open MotSpanEdges.Components (read arrowFamily reverseArrow send tensorSquare)

lemma read_map (F : C ⟶ D) (p : mappingSpace a b ⟶ mappingSpace (F.app _ a) (F.app _ b))
    (w : p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ (ihom Δ[1]).map F)
    (v : Vertex (mappingSpace a b)) : read (p.app _ v) = (read v).map F := by
  apply Edge.ext
  change readSimplex (SSet.const (p.app _ v) ≫ forgetEndpoints _ _) = F.app _ (read v).edge
  rw [← SSet.const_comp,Category.assoc,w,← Category.assoc]
  exact readAct _ F

lemma read_nerve {I : Type (u+1)} [Category.{u} I] {X Y : I} (f : X ⟶ Y) :
    read (homVertex (nerveEquiv.symm X) (nerveEquiv.symm Y) (ULift.up f)) = nerve.edgeMk f := by
  let x : Vertex (nerve I) := nerveEquiv.symm X
  let y : Vertex (nerve I) := nerveEquiv.symm Y
  let v := homVertex x y (ULift.up f)
  have aux (z : Vertex (mappingSpace x y)) : read z = readEdge z := by
    have e : (mappingSpace x y).σ 0 z = (SSet.const (X := 𝟙_ SSet) z).app (op ⦋1⦌) PUnit.unit := by
      change _ = (mappingSpace x y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl
    rw [readEdge,e,← cross_comp,Category.comp_id]
    rfl
  have h := aux v
  refine h.trans ?_
  apply nerve.homEquiv.injective
  rw [nerve.homEquiv_edgeMk]
  exact congrArg ULift.down ((homVertex x y).symm_apply_apply (ULift.up f))

variable {x y : Vertex Spaces.{u}}

lemma evalIso (P T : SSet.{u}) (h : P = 𝟙_ SSet) (x : Vertex P) : IsIso (evaluate T x) := by
  subst P
  let i := curry ((λ_ T).hom)
  have hi : i ≫ evaluate T x = 𝟙 _ := by
    unfold evaluate
    change CartesianMonoidalCategory.lift (SSet.const x) (𝟙 T) ≫ uncurry i = _
    rw [show i = curry ((λ_ T).hom) from rfl,uncurry_curry]; rfl
  refine ⟨i,?_,hi⟩
  apply uncurry_injective
  rw [uncurry_natural_left,show i = curry ((λ_ T).hom) from rfl,uncurry_curry]
  have e : (SSet.const (X := 𝟙_ SSet) x) = 𝟙 (𝟙_ SSet) :=
    SemiCartesianMonoidalCategory.toUnit_unique _ _
  unfold evaluate
  rw [e]
  rfl

open CartesianMonoidalCategory in
lemma evalFamily (X Y : Space.{u}) (v : Vertex (Mapping X.val Y.val)) (t : Vertex X.val) :
    ((lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 X.val) ≫
      family X Y v).app _ t) = (evaluate Y.val t).app _ v := by
  obtain ⟨g,rfl⟩ := MotFiltered.namedSurjective v
  rw [MotSpanEdges.Discreteness.namedEval,MotMappingEnriched.family,yonedaEquiv_symm_zero,
    constName,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma reverseAction (v : Vertex (lifted (x.ob 0) (y.ob 0))) (t : Vertex (Filtered.Obj x)) :
    (Filtered.action (read ((reverse x y).app _ v))).app _ t =
      (evaluate (Filtered.Obj y) t).app _ v.down := by
  have eq := arrow_action _ _ (reverseArrow x y v) rfl rfl
  erw [eq,eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rw [MotMappingEnriched.family_natural,arrowFamily]
  exact evalFamily _ _ _ _

lemma pointComponents (hx : Filtered.Obj x = 𝟙_ SSet) (t : Vertex (Filtered.Obj x))
    (y : Vertex Spaces.{u}) :
    ∃ e : π₀ (mappingSpace x y) ≃ π₀ (Filtered.Obj y), ∀ v,
      e (π₀.mk v) = mapπ₀ (Filtered.action (read v)) (π₀.mk t) := by
  have := MotMappingEnriched.liftedKan (x.ob 0) (y.ob 0)
  have := MotMappingEnriched.kan x y
  have h := (MotKan.weakIso _).mp
    (MotMappingEnriched.weak_of_boundary _ (MotMappingEnriched.Resolution.reverse_test x y))
  let r := Equiv.ofBijective _ h.1
  have := evalIso _ (Filtered.Obj y) hx t
  let e := (asIso (evaluate (Filtered.Obj y) t))
  refine ⟨r.symm.trans ((componentsLift _).trans ((SSet.π₀Functor.mapIso e).toEquiv)),?_⟩
  intro v
  obtain ⟨a,rfl⟩ := (MotMappingEnriched.reverse_vertices x y).2 v
  change (SSet.π₀Functor.mapIso e).toEquiv
    (componentsLift _ (r.symm (r (π₀.mk a)))) = _
  rw [Equiv.symm_apply_apply,mapπ₀_mk,reverseAction]
  rfl

abbrev Ev (X : Site k) : P k ⟶ Spaces.{u} :=
  evaluate Spaces (opObjEquiv.symm (nerveEquiv.symm X))

abbrev value (M : Model k) (X Y : Site k) : Vertex Spaces.{u} :=
  (M.j ≫ Ev X).app _ (nerveEquiv.symm Y)

def post (M : Model k) (X : Site k) {Y Z : Site k} (f : Y ⟶ Z) :
    Edge (value M X Y) (value M X Z) := (nerve.edgeMk f).map (M.j ≫ Ev X)

lemma post_comp (M : Model k) (X : Site k) {Y Z W : Site k} (f : Y ⟶ Z) (g : Z ⟶ W)
    (a : π₀ (Filtered.Obj (value M X Y))) :
    send (post M X (f ≫ g)) a = send (post M X g) (send (post M X f) a) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g _).mpr rfl
  exact piTriangle (t.map (M.j ≫ Ev X)) _

lemma nerveComponents (X Y : Site k) :
    Function.Bijective (fun f : X ⟶ Y => π₀.mk
      (homVertex (nerveEquiv.symm X) (nerveEquiv.symm Y) (ULift.up f))) := by
  let b : Vertex (B k) := nerveEquiv.symm X
  let c : Vertex (B k) := nerveEquiv.symm Y
  let e := (SSet.π₀Functor.mapIso (asIso (nerveComparison b c))).toEquiv
  let q := Equiv.ulift.symm.trans ((componentsConstant _).trans e)
  have w : ∀ f : X ⟶ Y, q f = π₀.mk (homVertex b c (ULift.up f)) := by
    intro f
    change mapπ₀ (nerveComparison b c) (π₀.mk (ULift.up f)) = _
    rw [mapπ₀_mk]
    exact congrArg π₀.mk (constVertex (A := 𝟙_ SSet) (homVertex b c (ULift.up f)) PUnit.unit)
  exact (funext w) ▸ q.bijective

lemma actionBijective (M : Model k) (X Y : Site k) {o : Vertex Spaces.{u}}
    (ho : Filtered.Obj o = 𝟙_ SSet) (v : Vertex (Filtered.Obj o))
    (l : Edge o (value M X X))
    (e : mappingSpace (M.j.app (op ⦋0⦌) (nerveEquiv.symm X)) (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)) ⟶
      mappingSpace o (value M X Y)) (he : Mot.WeakEquivalence e)
    (h : ∀ z, Edge.CompStruct l ((read z).map (Ev X)) (read (e.app _ z))) :
    Function.Bijective (fun f : X ⟶ Y => send (post M X f) (send l (π₀.mk v))) := by
  let b : Vertex (B k) := nerveEquiv.symm X
  let c : Vertex (B k) := nerveEquiv.symm Y
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have := mappingKan b c
  have := mappingKan (M.j.app _ b) (M.j.app _ c)
  have := MotMappingEnriched.kan o (value M X Y)
  obtain ⟨m,hm,wm⟩ := M.faithful b c
  obtain ⟨q,hq⟩ := pointComponents ho v (value M X Y)
  have H := q.bijective.comp (((MotKan.weakIso _).mp he).1.comp
    (((MotKan.weakIso _).mp wm).1.comp (nerveComponents X Y)))
  refine (congrArg Function.Bijective (funext ?_)).mp H
  intro f
  let z := homVertex b c (ULift.up f)
  change q (π₀.mk (e.app _ (m.app _ z))) = _
  rw [hq,piTriangle (h _),read_map M.j m hm]
  unfold z b c
  rw [read_nerve]
  rfl

abbrev Arr (D : SSet.{u+1}) := Mapping Δ[1] D

def toEdge {x y : Vertex C} (s : Vertex (Arr C))
    (a : (evalAt C 1 0).app _ s = x) (b : (evalAt C 1 1).app _ s = y) : Edge x y :=
  edgeOf (SSet.const s) (by rw [SSet.const_comp,a]) (by rw [SSet.const_comp,b])

lemma bijectiveOfTriangle (M : Model k) (X Y : Site k) {o : Vertex Spaces.{u}}
    (ho : Filtered.Obj o = 𝟙_ SSet) (v : Vertex (Filtered.Obj o))
    (s : Vertex (Arr Spaces.{u}))
    (a : (evalAt _ 1 0).app _ s = o) (b : (evalAt _ 1 1).app _ s = value M X X)
    (e : mappingSpace (M.j.app (op ⦋0⦌) (nerveEquiv.symm X)) (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)) ⟶
      mappingSpace o (value M X Y)) (he : Mot.WeakEquivalence e)
    (h : mappingSpace (M.j.app (op ⦋0⦌) (nerveEquiv.symm X)) (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)) ⟶
      Mapping Δ[2] Spaces.{u})
    (l : h ≫ edgeRestriction _ 2 = SSet.const s)
    (r : h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (Ev X))
    (d : h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    Function.Bijective (fun f : X ⟶ Y => send (post M X f) (send (toEdge s a b) (π₀.mk v))) := by
  apply actionBijective M X Y ho v _ e he
  intro z
  refine ⟨readSimplex (SSet.const z ≫ h),?_,?_,?_⟩
  · change Spaces.δ 2 (readSimplex _) = _
    rw [readFace,Category.assoc,l,comp_const]; rfl
  · change Spaces.δ 0 (readSimplex _) = _
    rw [readFace,Category.assoc,r,← Category.assoc]
    exact readAct _ _
  · change Spaces.δ 1 (readSimplex _) = readSimplex (SSet.const (e.app _ z) ≫ forgetEndpoints _ _)
    rw [readFace,Category.assoc,d,← Category.assoc,SSet.const_comp]

def raw (z : Vertex (Arr C)) := readSimplex (SSet.const z)

open MotMappingCore.Pointwise.Prism in
lemma sides (z : (Arr C) _⦋1⦌) (i : Fin 2) :
    C.δ (if i = 0 then 2 else 0) (side z i) = raw ((Arr C).δ i.rev z) := by
  apply SSet.yonedaEquiv.symm.injective
  have h : ∀ w : Vertex (Mapping Δ[1] C),
      SSet.const (X := 𝟙_ SSet) w = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
        SSet.yonedaEquiv.symm w := by
    intro w; rw [SSet.const_comp]; rfl
  rw [side_face,raw,readSimplex,Equiv.symm_apply_apply,h,uncurry_natural_left,← un,un_face,
    ← Category.assoc,← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> fin_cases i <;> decide

open MotMappingCore.Pointwise.Prism in
lemma elementSquare {z : Vertex Spaces.{u}} (p : Edge x y) (q : Edge x z) (u : Edge y z)
    (a : (Arr Spaces.{u}) _⦋1⦌)
    (s : raw ((Arr Spaces).δ 1 a) = p.edge)
    (t : raw ((Arr Spaces).δ 0 a) = q.edge)
    (l : (evalAt _ 1 0).app _ a = Spaces.σ 0 x)
    (r : (evalAt _ 1 1).app _ a = u.edge) (b : π₀ (Filtered.Obj x)) :
    send u (send p b) = send q b :=
  MotFiltered.Pieces.piSquare p q u (side a 0) (side a 1) ((sides a 0).trans s)
    ((sides a 1).trans t) ((eval0 a).trans l) (diag a) ((eval1 a).trans r) b

def oppEdge {x y : Vertex C} (e : Edge x y) :
    Edge (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  ⟨opObjEquiv.symm e.edge,by
    change C.op.δ 1 _ = _
    erw [op_δ,Equiv.apply_symm_apply]
    exact e.tgt_eq,by
    change C.op.δ 0 _ = _
    erw [op_δ,Equiv.apply_symm_apply]
    exact e.src_eq⟩

abbrev evalPresheaf (M : Model k) (Z : Site k) : (B k).op ⟶ Spaces.{u} :=
  (ρ_ _).inv ≫ (_ ◁ SSet.const (M.j.app (op ⦋0⦌) (nerveEquiv.symm Z))) ≫ uncurry (𝟙 (P k))

lemma evalPresheaf_vertex (M : Model k) (Z X : Site k) :
    (evalPresheaf M Z).app (op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm X)) = value M X Z := by
  let z : Vertex (P k) := M.j.app _ (nerveEquiv.symm Z)
  let a : Vertex (B k).op := opObjEquiv.symm (nerveEquiv.symm X)
  change (uncurry (𝟙 (P k))).app _ (a,(SSet.const (X := 𝟙_ SSet) z).app _ PUnit.unit) =
    (uncurry (𝟙 (P k))).app _ ((SSet.const (X := 𝟙_ SSet) a).app _ PUnit.unit,z)
  rw [constVertex,constVertex]

def pull (M : Model k) (Z : Site k) {X Y : Site k} (g : X ⟶ Y) :
    Edge (value M Y Z) (value M X Z) :=
  ((oppEdge (nerve.edgeMk g)).map (evalPresheaf M Z)).ofEq
    (evalPresheaf_vertex _ _ _) (evalPresheaf_vertex _ _ _)

lemma pull_edge (M : Model k) (Z : Site k) {X Y : Site k} (g : X ⟶ Y) :
    (pull M Z g).edge = (uncurry (𝟙 (P k))).app (op ⦋1⦌)
      (opObjEquiv.symm (nerve.edgeMk g).edge, (P k).σ 0 (M.j.app _ (nerveEquiv.symm Z))) := by
  change _ = (uncurry (𝟙 (P k))).app _ (_, (P k).map (SimplexCategory.σ (0 : Fin 1)).op _)
  rw [show SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 by decide]
  rfl

lemma post_edge (M : Model k) (Z : Site k) {X Y : Site k} (g : X ⟶ Y) :
    (post M Z g).edge = (uncurry (𝟙 (P k))).app (op ⦋1⦌)
      ((B k).op.σ 0 (opObjEquiv.symm (nerveEquiv.symm Z)), M.j.app _ (nerve.edgeMk g).edge) := by
  change _ = (uncurry (𝟙 (P k))).app _ ((B k).op.map (SimplexCategory.σ (0 : Fin 1)).op _,_)
  rw [show SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 by decide]
  rfl

lemma natural (M : Model k) {X Y Z W : Site k} (g : X ⟶ Y) (f : Z ⟶ W)
    (z : π₀ (Filtered.Obj (value M Y Z))) :
    send (post M X f) (send (pull M Z g) z) = send (pull M W g) (send (post M Y f) z) := by
  apply tensorSquare (uncurry (𝟙 (P k))) (oppEdge (nerve.edgeMk g)) ((nerve.edgeMk f).map M.j)
  · exact (pull_edge _ _ _).symm
  · exact (post_edge _ _ _).symm
  · exact (post_edge _ _ _).symm
  · exact (pull_edge _ _ _).symm

open Mot.Yoneda (leftHalf rightHalf)

structure Elements (M : Model k) where
  o : Vertex Spaces.{u}
  s : ∀ n : ℕ, B k _⦋n+n+1⦌ → (Arr Spaces.{u}) _⦋n⦌
  nat : ∀ (n m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (d : ⦋n+n+1⦌ ⟶ ⦋m+m+1⦌),
      leftHalf n ≫ d = SimplexCategory.rev.map a ≫ leftHalf m →
      rightHalf n ≫ d = a ≫ rightHalf m →
      ∀ z, s n ((B k).map d.op z) = (Arr Spaces).map a.op (s m z)
  source : ∀ n z, (evalAt _ 1 0).app _ (s n z) = (SSet.const (X := B k) o).app _ ((B k).map (rightHalf n).op z)
  target : ∀ n z, (evalAt _ 1 1).app _ (s n z) =
      (uncurry (𝟙 (P k))).app _
        (opObjEquiv.symm ((B k).map (leftHalf n).op z), M.j.app _ ((B k).map (rightHalf n).op z))

namespace Elements
variable {M : Model k} (E : Elements M)
def unit (X : Site k) : Edge E.o (value M X X) := by
  let x : Vertex (B k) := nerveEquiv.symm X
  let z := (B k).σ 0 x
  refine toEdge (E.s 0 z) ((E.source 0 z).trans (constVertex _ _)) ?_
  rw [E.target,show leftHalf 0 = SimplexCategory.δ 1 by decide,
    show rightHalf 0 = SimplexCategory.δ 0 by decide]
  change (uncurry (𝟙 (P k))).app _ (opObjEquiv.symm ((B k).δ 1 z),M.j.app _ ((B k).δ 0 z)) = _
  rw [show (B k).δ 1 z = x from δ_comp_σ_succ_apply 0 x,
    show (B k).δ 0 z = x from δ_comp_σ_self_apply 0 x]
  change _ = (uncurry (𝟙 (P k))).app _ ((SSet.const (X := 𝟙_ SSet) (opObjEquiv.symm x)).app _ PUnit.unit,M.j.app _ x)
  rw [constVertex]

def middle : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 1 2 (by decide)
def outside : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 0 3 (by decide)
def early : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 0
def late : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.σ 1

lemma ends (z : B k _⦋3⦌) :
    (Arr Spaces).δ 1 (E.s 1 z) = E.s 0 ((B k).map middle.op z) ∧
    (Arr Spaces).δ 0 (E.s 1 z) = E.s 0 ((B k).map outside.op z) :=
  ⟨(E.nat 0 1 (SimplexCategory.δ 1) middle (by decide) (by decide) z).symm,
    (E.nat 0 1 (SimplexCategory.δ 0) outside (by decide) (by decide) z).symm⟩

lemma atSource (z : B k _⦋3⦌) :
    (evalAt _ 1 0).app _ (E.s 1 z) = Spaces.σ 0 E.o := by
  rw [E.source]
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => Spaces.map f.op E.o) (Subsingleton.elim _ _)

lemma restrictLine {A : SSet.{u+1}} (z : A _⦋1⦌) (d : ⦋3⦌ ⟶ ⦋1⦌) (i : ⦋1⦌ ⟶ ⦋3⦌)
    (h : i ≫ d = 𝟙 _) : A.map i.op (A.map d.op z) = z := by
  rw [← ConcreteCategory.comp_apply,← A.map_comp,← op_comp,h,op_id,A.map_id]; rfl

lemma restrictPoint {A : SSet.{u+1}} (z : A _⦋1⦌) (d : ⦋3⦌ ⟶ ⦋1⦌) (i : ⦋1⦌ ⟶ ⦋3⦌)
    (j : Fin 2) (h : i ≫ d = SimplexCategory.σ 0 ≫ SimplexCategory.δ j) :
    A.map i.op (A.map d.op z) = A.σ 0 (A.δ j z) := by
  rw [← ConcreteCategory.comp_apply,← A.map_comp,← op_comp,h,op_comp,A.map_comp]; rfl

lemma compat {X Y : Site k} (f : X ⟶ Y) (v : π₀ (Filtered.Obj E.o)) :
    send (post M X f) (send (E.unit X) v) = send (pull M Y f) (send (E.unit Y) v) := by
  let z := (nerve.edgeMk f).edge
  let p := (B k).map early.op z
  let q := (B k).map late.op z
  have s : (evalAt _ 1 1).app _ (E.s 1 p) = (post M X f).edge := by
    rw [E.target,post_edge]
    unfold p
    erw [restrictPoint z early (leftHalf 1) 1 (by decide),
      restrictLine z early (rightHalf 1) (by decide),
      show (B k).δ 1 z = nerveEquiv.symm X from (nerve.edgeMk f).src_eq,op_σ]
    rfl
  have t : (evalAt _ 1 1).app _ (E.s 1 q) = (pull M Y f).edge := by
    rw [E.target,pull_edge]
    unfold q
    erw [restrictLine z late (leftHalf 1) (by decide),
      restrictPoint z late (rightHalf 1) 0 (by decide),
      show (B k).δ 0 z = nerveEquiv.symm Y from (nerve.edgeMk f).tgt_eq,σ_naturality_apply]
    rfl
  let a := E.s 0 z
  have w : (evalAt _ 1 1).app _ a = value M X Y := by
    unfold a
    rw [E.target,show leftHalf 0 = SimplexCategory.δ 1 by decide,
      show rightHalf 0 = SimplexCategory.δ 0 by decide]
    change (uncurry (𝟙 (P k))).app _ (opObjEquiv.symm ((B k).δ 1 z),M.j.app _ ((B k).δ 0 z)) = _
    rw [(nerve.edgeMk f).src_eq,(nerve.edgeMk f).tgt_eq]
    change _ = (uncurry (𝟙 (P k))).app _ ((SSet.const (X := 𝟙_ SSet)
      (opObjEquiv.symm (nerveEquiv.symm X))).app _ PUnit.unit,_)
    rw [constVertex]
    rfl
  let e := toEdge a ((E.source 0 z).trans (constVertex _ _)) w
  refine (elementSquare (E.unit X) e _ (E.s 1 p) ?_ ?_ (E.atSource _) s v).trans
    (elementSquare (E.unit Y) e _ (E.s 1 q) ?_ ?_ (E.atSource _) t v).symm
  · rw [(E.ends p).1]
    unfold p
    erw [restrictPoint z early middle 1 (by decide),
      show (B k).δ 1 z = nerveEquiv.symm X from (nerve.edgeMk f).src_eq]
    rfl
  · rw [(E.ends p).2]
    unfold p
    erw [restrictLine z early outside (by decide)]
    rfl
  · rw [(E.ends q).1]
    unfold q
    erw [restrictPoint z late middle 0 (by decide),
      show (B k).δ 0 z = nerveEquiv.symm Y from (nerve.edgeMk f).tgt_eq]
    rfl
  · rw [(E.ends q).2]
    unfold q
    erw [restrictLine z late outside (by decide)]
    rfl
end Elements

structure NaturalComponents (M : Model k) where
  equiv : ∀ X Y : Site k, (X ⟶ Y) ≃ π₀ (Filtered.Obj (value M X Y))
  left : ∀ {X Y Z : Site k} (f : X ⟶ Y) (g : Y ⟶ Z),
    equiv X Z (f ≫ g) = send (pull M Z f) (equiv Y Z g)
  right : ∀ {X Y Z : Site k} (f : X ⟶ Y) (g : Y ⟶ Z),
    equiv X Z (f ≫ g) = send (post M X g) (equiv X Y f)

theorem naturalComponents (M : Model k) : Nonempty (NaturalComponents M) := by
  obtain ⟨o,ho,s,h,l,r,w⟩ := M.yoneda
  let E : Elements M := ⟨o,s,h,l,r⟩
  obtain ⟨v⟩ : Nonempty (Vertex (Filtered.Obj o)) := by
    change Nonempty (Vertex (Mot.Diagram.objectSpace o))
    rw [ho]; exact ⟨PUnit.unit⟩
  let u := fun X => send (E.unit X) (π₀.mk v)
  have bij (X Y : Site k) : Function.Bijective (fun f : X ⟶ Y => send (post M X f) (u X)) := by
    obtain ⟨e,t,_,he,_,_,d₂,d₀,d₁⟩ :=
      w (nerveEquiv.symm X) (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y))
    unfold u Elements.unit
    exact bijectiveOfTriangle M X Y ho v _ _ _ e he t d₂ d₀ d₁
  refine ⟨fun X Y => Equiv.ofBijective _ (bij X Y),?_,?_⟩
  · intro X Y Z f g
    change send (post M X (f ≫ g)) (u X) = send (pull M Z f) (send (post M Y g) (u Y))
    rw [post_comp,show send (post M X f) (u X) = send (pull M Y f) (u Y) from E.compat f _,natural]
  · intro X Y Z f g
    exact post_comp M X f g (u X)

section
variable {J : SSet.{u+1}}

def run (D : Vertex (Mapping J C)) : J ⟶ C :=
  (ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) D)

lemma run_named (F : J ⟶ C) : run (Named F) = F := by
  unfold run
  rw [constName,show CartesianMonoidalCategory.toUnit (𝟙_ SSet.{u+1}) = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,Iso.inv_hom_id_assoc]

lemma named_run (D : Vertex (Mapping J C)) : Named (run D) = D := by
  obtain ⟨F,rfl⟩ := MotFiltered.namedSurjective D
  rw [run_named]

lemma run_vertex (D : Vertex (Mapping J C)) (j : Vertex J) :
    (run D).app _ j = (evaluate C j).app _ D := by
  rw [← MotSpanEdges.Discreteness.namedEval,named_run]

lemma diag_eval (C : SSet.{u+1}) (j : Vertex J) :
    diagonal J C ≫ evaluate C j = 𝟙 _ := by
  have a := uncurry_natural_left (diagonal J C) (𝟙 (Mapping J C))
  rw [Category.comp_id,diagonal,uncurry_curry] at a
  ext n x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app a n)
    (show (J ⊗ C).obj n from ((SSet.const j).app _ x,x))).symm

structure Family (J : SSet.{u+1}) (Q : Mapping J Spaces.{u} ⟶ Spaces.{u}) where
  H : Mapping J Spaces.{u} ⟶ Arr (Mapping J Spaces.{u})
  src : H ≫ evalAt _ 1 0 = 𝟙 _
  tgt : H ≫ evalAt _ 1 1 = Q ≫ diagonal J _
  colim : ∀ F : J ⟶ Spaces.{u}, ∃ c, IsColimit F c ∧ apex F c = Q.app _ (Named F) ∧
    c.val.2 = H.app _ (Named F)

namespace Family
variable {Q : Mapping J Spaces.{u} ⟶ Spaces.{u}} (L : Family J Q)
    (D : Vertex (Mapping J Spaces.{u}))

def path : Edge D ((diagonal J Spaces).app _ (Q.app _ D)) :=
  toEdge (L.H.app _ D) (by change (L.H ≫ evalAt _ 1 0).app _ D = _; rw [L.src]; rfl)
    (by change (L.H ≫ evalAt _ 1 1).app _ D = _; rw [L.tgt]; rfl)

def leg (j : Vertex J) : Edge ((evaluate Spaces j).app _ D) (Q.app _ D) :=
  ((L.path D).map (evaluate Spaces j)).ofEq rfl
    (by change (diagonal J Spaces ≫ evaluate Spaces j).app _ (Q.app _ D) = _; rw [diag_eval]; rfl)

lemma leg_edge (j : Vertex J) :
    (L.leg D j).edge = (uncurry (𝟙 (Mapping J Spaces))).app _
      (J.σ 0 j,(L.path D).edge) := by
  change (evaluate Spaces j).app _ (L.path D).edge = _
  change (uncurry (𝟙 (Mapping J Spaces))).app _ (J.map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j,_) = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  rfl

lemma endApp {D : SSet.{u+1}} (R : Δ[1] ⊗ C ⟶ D) (i : Fin 2) (z : C _⦋1⦌) :
    R.app _ ((Δ[1] : SSet).σ 0 (stdSimplex.obj₀Equiv.symm i),z) =
      (atEnd i C ≫ R).app _ z := by
  apply congrArg (R.app _)
  refine Prod.ext ?_ rfl
  apply stdSimplex.objEquiv.injective
  ext j; fin_cases i <;> fin_cases j <;> rfl

lemma leg_natural {D D' : Vertex (Mapping J Spaces.{u})} (e : Edge D D') (j : Vertex J)
    (x : π₀ (Filtered.Obj ((evaluate Spaces j).app _ D))) :
    send (e.map Q) (send (L.leg D j) x) =
      send (L.leg D' j) (send (e.map (evaluate Spaces j)) x) := by
  let R := uncurry L.H ≫ evaluate Spaces j
  have start : atEnd 0 _ ≫ R = evaluate Spaces j := by
    unfold R
    rw [← Category.assoc,end_uncurry,L.src,Category.id_comp]
  have stop : atEnd 1 _ ≫ R = Q := by
    unfold R
    rw [← Category.assoc,end_uncurry,L.tgt,Category.assoc,diag_eval,Category.comp_id]
  have w (A : Vertex (Mapping J Spaces.{u})) :
      R.app _ (line,(Mapping J Spaces).σ 0 A) = (L.leg A j).edge := by
    change (evaluate Spaces j).app _ _ = (evaluate Spaces j).app _ (raw (L.H.app _ A))
    apply congrArg ((evaluate Spaces j).app _)
    unfold raw readSimplex
    rw [← SSet.const_comp,uncurry_natural_left]
    change _ = (uncurry L.H).app _ (line,(Mapping J Spaces).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op A)
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl
  apply tensorSquare R (Edge.mk line (x₀ := stdSimplex.obj₀Equiv.symm 0)
    (x₁ := stdSimplex.obj₀Equiv.symm 1) (by apply stdSimplex.obj₀Equiv.injective; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rfl)) e
  · exact w D
  · rw [endApp,stop]; rfl
  · rw [endApp,start]; rfl
  · exact w D'

def step {a b : Vertex J} (e : Edge a b) :
    Edge ((evaluate Spaces a).app _ D) ((evaluate Spaces b).app _ D) :=
  (e.map (run D)).ofEq (run_vertex D _) (run_vertex D _)

lemma step_edge {a b : Vertex J} (e : Edge a b) :
    (step D e).edge = (uncurry (𝟙 (Mapping J Spaces))).app _ (e.edge,(Mapping J Spaces).σ 0 D) := by
  change (run D).app _ e.edge = _
  have h := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) D) (𝟙 (Mapping J Spaces))
  rw [Category.comp_id] at h
  rw [run,h]
  change (uncurry (𝟙 (Mapping J Spaces))).app _ (e.edge,(Mapping J Spaces).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op D) = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl

lemma leg_step {a b : Vertex J} (e : Edge a b)
    (x : π₀ (Filtered.Obj ((evaluate Spaces a).app _ D))) :
    send (L.leg D b) (send (step D e) x) = send (L.leg D a) x := by
  have h : run ((diagonal J Spaces).app _ (Q.app _ D)) = SSet.const (Q.app _ D) := by
    rw [diagonalNamed,run_named]
  have u := tensorSquare (uncurry (𝟙 (Mapping J Spaces))) e (L.path D)
    (step D e) (L.leg D b) (L.leg D a) (Edge.id (Q.app _ D))
    (step_edge _ _).symm (L.leg_edge _ _).symm (L.leg_edge _ _).symm
  have w : (step ((diagonal J Spaces).app _ (Q.app _ D)) e).edge =
      (Edge.id (Q.app _ D)).edge := by
    change (run _).app _ e.edge = _
    rw [h]
    change Spaces.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (Q.app _ D) = _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]; rfl
  rw [u ((step_edge _ _).symm.trans w) x]
  unfold send
  rw [MotFiltered.Pieces.actionId,mapπ₀_id_apply]

lemma leg_prism {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F)) (hc : c.val.2 = L.H.app _ D)
    (j : Vertex J) : (L.leg D j).edge =
    (Filtered.prism c).app _ (line,J.σ 0 j) := by
  rw [leg_edge,MotFiltered.Pieces.prismAt,hc]
  let p := uncurry (SSet.const (X := 𝟙_ SSet) (L.H.app _ D))
  have h := uncurry_natural_left p (𝟙 (Mapping J Spaces))
  rw [Category.comp_id] at h
  rw [show uncurry (uncurry (SSet.const (X := 𝟙_ SSet) (L.H.app _ D))) = uncurry p from rfl,h]
  rfl

def Describes (V : Vertex J → Vertex Spaces.{u}) (a : Vertex Spaces.{u})
    (l : ∀ j, Edge (V j) a) (r : ∀ {j k : Vertex J}, Edge j k → Edge (V j) (V k)) :=
  (∀ y : π₀ (Filtered.Obj a), ∃ j x, send (l j) x = y) ∧
  ∀ j x y, send (l j) x = send (l j) y →
    ∃ k, ∃ e : Edge j k, send (r e) x = send (r e) y

lemma describes (s : Small.{u} J.N) (h : FilteredAt Cardinal.aleph0.{u} J) :
    Describes (fun j => (evaluate Spaces j).app _ D) (Q.app _ D) (L.leg D) (step D) := by
  obtain ⟨F,rfl⟩ := MotFiltered.namedSurjective D
  obtain ⟨c,hc,ha,hl⟩ := L.colim F
  obtain ⟨l,w,u,t⟩ := MotFiltered.groups J s h F c hc
  suffices ∀ (V : Vertex J → Vertex Spaces.{u}) (a : Vertex Spaces.{u})
      (m : ∀ j, Edge (V j) a) (r : ∀ {j k : Vertex J}, Edge j k → Edge (V j) (V k)),
      V = (fun j => F.app _ j) → a = apex F c → (∀ j, (m j).edge = (l j).edge) →
      (∀ {j k : Vertex J} (e : Edge j k), (r e).edge = (e.map F).edge) →
      Describes V a m r by
    refine this _ _ _ _ (funext (MotSpanEdges.Discreteness.namedEval F)) ha.symm ?_ ?_
    · exact fun j => (L.leg_prism _ c hl j).trans (w j).symm
    · intro j k e
      change (run (Named F)).app _ e.edge = _
      rw [run_named]; rfl
  rintro _ _ m r rfl rfl hm hr
  have e : m = l := funext fun j => Edge.ext (hm j)
  subst m
  refine ⟨u,?_⟩
  intro j x y eq
  obtain ⟨k,g,hg⟩ := (t j).1 x y eq
  exact ⟨k,g,by change send (r g) x = send (r g) y; rw [show r g = g.map F from Edge.ext (hr g)]; exact hg⟩
end Family
end

namespace Stalk
variable (M : Model k) (x : (obj X).left)
variable {x} {Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}} (L : Family (index x) Q)
abbrev diagram (x : (obj X).left) (Y : Site k) : Vertex (Mapping (index x) Spaces.{u}) :=
  (M.j ≫ restrict x).app _ (nerveEquiv.symm Y)
abbrev stage (Y : Site k) (A : Neighborhood x) :=
  (evaluate Spaces (neighborhoodVertex x A)).app _ (diagram M x Y)
lemma stageEq (Y : Site k) (A : Neighborhood x) :
    stage M Y A = value M A.base Y := by
  change (restrict x ≫ evaluate Spaces (neighborhoodVertex x A)).app _ (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)) = _
  rw [restrict,eval_pre]; rfl

abbrev germValue (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (Y : Site k) :=
  Q.app _ (diagram M x Y)

def leg (Y : Site k) (A : Neighborhood x) :
    Edge (value M A.base Y) (germValue M Q Y) :=
  (L.leg (diagram M x Y) (neighborhoodVertex x A)).ofEq (stageEq M Y A) rfl

lemma restrict_run (D : Vertex (P k)) :
    run ((restrict x).app _ D) =
      SSet.opFunctor.map (nerveMap (forgetN x)) ≫ run D := by
  unfold restrict run
  rw [← SSet.const_comp,uncurry_pre_app]
  rfl

abbrev refinement {A B : Neighborhood x} (r : B ⟶ A) :
    Edge (neighborhoodVertex x A) (neighborhoodVertex x B) := oppEdge (nerve.edgeMk r)

lemma stepEdge (Y : Site k) {A B : Neighborhood x} (r : B ⟶ A) :
    (Family.step (diagram M x Y) (refinement r)).edge = (pull M Y r.hom).edge := by
  change (run ((restrict x).app _ (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y)))).app _
    (refinement r).edge = _
  rw [restrict_run]
  change (run (M.j.app (op ⦋0⦌) (nerveEquiv.symm Y))).app (op ⦋1⦌) (opObjEquiv.symm ((nerveMap (forgetN x)).app (op ⦋1⦌) (ComposableArrows.mk₁ r))) = _
  rw [nerveMap_app_mk₁]
  unfold run
  rw [← Category.comp_id (SSet.const _),uncurry_natural_left]
  rfl

lemma postEdge {Y Z : Site k} (f : Y ⟶ Z) (A : Neighborhood x) :
    (((nerve.edgeMk f).map (M.j ≫ restrict x)).map (evaluate Spaces (neighborhoodVertex x A))).edge =
      (post M A.base f).edge := by
  change (restrict x ≫ evaluate Spaces (neighborhoodVertex x A)).app _ (M.j.app _ (nerve.edgeMk f).edge) = _
  rw [restrict,eval_pre]; rfl

lemma asRefinement {A B : Neighborhood x}
    (e : Edge (neighborhoodVertex x A) (neighborhoodVertex x B)) :
    ∃ r : B ⟶ A, refinement r = e := by
  let g : Edge (X := nerve (Neighborhood x)) (nerveEquiv.symm B) (nerveEquiv.symm A) :=
    ⟨opObjEquiv e.edge,by
      change (nerve _).δ 1 _ = _
      erw [δ_opObjEquiv]
      exact congrArg opObjEquiv e.tgt_eq,by
      change (nerve _).δ 0 _ = _
      erw [δ_opObjEquiv]
      exact congrArg opObjEquiv e.src_eq⟩
  obtain ⟨r,hr⟩ := nerve.edgeMk_surjective g
  refine ⟨r,?_⟩
  unfold refinement
  rw [hr]
  rfl

open MotSpanEdges (points)

def move {a b : Vertex Spaces.{u}} (h : a = b) : points a ≃ points b :=
  Equiv.cast (congrArg points h)

lemma transport {a b c d : Vertex Spaces.{u}} (h : a = c) (i : b = d)
    (e : Edge a b) (f : Edge c d) (he : e.edge = f.edge) (z : points a) :
    send f (move h z) = move i (send e z) := by
  subst c d
  rw [show f = e from Edge.ext he.symm]
  rfl

lemma leg_move (Y : Site k) (A : Neighborhood x) (z : points (stage M Y A)) :
    send (leg M L Y A) (move (stageEq M Y A) z) =
      send (L.leg (diagram M x Y) (neighborhoodVertex x A)) z :=
  transport _ rfl _ _ rfl z

lemma transition (Y : Site k) {A B : Neighborhood x} (r : B ⟶ A)
    (z : points (value M A.base Y)) :
    send (leg M L Y B) (send (pull M Y r.hom) z) = send (leg M L Y A) z := by
  obtain ⟨z,rfl⟩ := (move (stageEq M Y A)).surjective z
  rw [transport _ (stageEq M Y B) _ _ (stepEdge M Y r),leg_move,leg_move]
  exact L.leg_step _ (refinement r) z

abbrev image {Y Z : Site k} (f : Y ⟶ Z) (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) :
    Edge (germValue M Q Y) (germValue M Q Z) :=
  (nerve.edgeMk f).map (M.j ≫ restrict x ≫ Q)

lemma naturalLeg {Y Z : Site k} (f : Y ⟶ Z) (A : Neighborhood x)
    (z : points (value M A.base Y)) :
    send (leg M L Z A) (send (post M A.base f) z) =
      send (image M f Q) (send (leg M L Y A) z) := by
  obtain ⟨z,rfl⟩ := (move (stageEq M Y A)).surjective z
  rw [transport _ (stageEq M Z A) _ _ (postEdge M f A),leg_move,leg_move]
  exact (L.leg_natural ((nerve.edgeMk f).map (M.j ≫ restrict x)) _ z).symm

lemma enumerate (j : Vertex (index x)) : ∃ A, neighborhoodVertex x A = j := by
  obtain ⟨b,rfl⟩ := (opObjEquiv (X := nerve (Neighborhood x))).symm.surjective j
  obtain ⟨A,rfl⟩ := (nerveEquiv (C := Neighborhood x)).symm.surjective b
  exact ⟨A,rfl⟩

lemma eventuallyEqual (Y : Site k) (A : Neighborhood x) (a b : points (value M A.base Y))
    (eq : send (leg M L Y A) a = send (leg M L Y A) b) :
    ∃ B : Neighborhood x, ∃ r : B ⟶ A, send (pull M Y r.hom) a = send (pull M Y r.hom) b := by
  obtain ⟨a,rfl⟩ := (move (stageEq M Y A)).surjective a
  obtain ⟨b,rfl⟩ := (move (stageEq M Y A)).surjective b
  rw [leg_move,leg_move] at eq
  obtain ⟨j,e,h⟩ := (L.describes (diagram M x Y) (indexSmall x) (indexFiltered x)).2
    (neighborhoodVertex x A) a b eq
  obtain ⟨B,rfl⟩ := enumerate j
  obtain ⟨r,rfl⟩ := asRefinement e
  refine ⟨B,r,?_⟩
  rw [transport _ (stageEq M Y B) _ _ (stepEdge M Y r),
      transport _ (stageEq M Y B) _ _ (stepEdge M Y r)]
  exact congrArg (move (stageEq M Y B)) h

variable {M} (N : NaturalComponents M) {Y Z : Site k}

def encode (A : Neighborhood x) (f : A.base ⟶ Y) : points (germValue M Q Y) :=
  send (leg M L Y A) (N.equiv _ _ f)

lemma refineEncode {A B : Neighborhood x} (r : B ⟶ A) (f : A.base ⟶ Y) :
    encode L N B (r.hom ≫ f) = encode L N A f := by
  unfold encode
  rw [N.left,transition]

lemma onto (z : points (germValue M Q Y)) :
    ∃ A : Neighborhood x, ∃ f : A.base ⟶ Y, encode L N A f = z := by
  obtain ⟨j,a,rfl⟩ := (L.describes (diagram M x Y) (indexSmall x) (indexFiltered x)).1 z
  obtain ⟨A,rfl⟩ := enumerate j
  obtain ⟨f,h⟩ := (N.equiv A.base Y).surjective (move (stageEq M Y A) a)
  refine ⟨A,f,?_⟩
  unfold encode
  rw [h,leg_move]

variable [EssentiallySmall.{u} (Neighborhood x)]

lemma encode_eq (A B : Neighborhood x) (f : A.base ⟶ Y) (g : B.base ⟶ Y) :
    encode L N A f = encode L N B g ↔ MotGerms.rep A f = MotGerms.rep B g := by
  constructor
  · intro eq
    have : IsCofiltered (Neighborhood x) := (MotGerms.filtered x).2
    obtain ⟨D,r,s,_⟩ := IsCofilteredOrEmpty.cone_objs A B
    rw [← refineEncode L N r,← refineEncode L N s] at eq
    obtain ⟨E,t,h⟩ := eventuallyEqual M L Y D _ _ eq
    rw [← N.left,← N.left] at h
    rw [← MotGerms.restrictRep r,← MotGerms.restrictRep s,← MotGerms.restrictRep t,
      (N.equiv _ _).injective h,MotGerms.restrictRep]
  · intro eq
    obtain ⟨D,r,s,h⟩ := MotGerms.common eq
    rw [← refineEncode L N r,← refineEncode L N s,h]

def compareGerms (a : (MotGerms.H x).obj Y) : points (germValue M Q Y) :=
  encode L N _ (MotGerms.reps a).choose_spec.choose

lemma compare_rep (A : Neighborhood x) (f : A.base ⟶ Y) :
    compareGerms L N (MotGerms.rep A f) = encode L N A f :=
  (encode_eq L N _ _ _ _).mpr (MotGerms.reps (MotGerms.rep A f)).choose_spec.choose_spec

def equivalence (Y : Site k) : (MotGerms.H x).obj Y ≃ points (germValue M Q Y) :=
  Equiv.ofBijective (compareGerms L N) (by
    constructor
    · intro a b
      obtain ⟨A,f,rfl⟩ := MotGerms.reps a
      obtain ⟨B,g,rfl⟩ := MotGerms.reps b
      rw [compare_rep,compare_rep,encode_eq]
      exact id
    · intro z
      obtain ⟨A,f,rfl⟩ := onto L N z
      exact ⟨_,compare_rep L N A f⟩)

lemma commutes (g : Y ⟶ Z) (a : (MotGerms.H x).obj Y) :
    equivalence L N Z ((MotGerms.H x).map g a) =
      send (image M g Q) (equivalence L N Y a) := by
  obtain ⟨A,f,rfl⟩ := MotGerms.reps a
  change compareGerms _ _ _ = send _ (compareGerms _ _ _)
  rw [MotGerms.post,compare_rep,compare_rep]
  unfold encode
  rw [N.right,naturalLeg]

variable (M Q) in
abbrev componentMap (g : Y ⟶ Z) :
    points (germValue M Q Y) ⟶ points (germValue M Q Z) :=
  MotSpanEdges.onComponents (image M g Q)

omit [EssentiallySmall.{u} (Neighborhood x)] in
theorem pushout (M : Model k) (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u})
    (hq : Filtered.ColimitFunctor (index x) _ Q)
    {T U V W : Site k} (j : U ⟶ T) (p : V ⟶ T) (a : W ⟶ U) (b : W ⟶ V)
    (he : Elementary (MotSite.arrow j) (MotSite.arrow p))
    (hs : IsPullback (MotSite.arrow a) (MotSite.arrow b) (MotSite.arrow j) (MotSite.arrow p)) :
    Mono (componentMap M Q b) ∧ IsPushout (componentMap M Q a) (componentMap M Q b)
      (componentMap M Q j) (componentMap M Q p) := by
  have : EssentiallySmall.{u} (Neighborhood x) := (MotGerms.filtered x).1
  obtain ⟨N⟩ := naturalComponents M
  obtain ⟨H,s,t,c⟩ := hq
  let L : Family (index x) Q := ⟨H,s,t,c⟩
  let e := fun Y => (equivalence L N Y).toIso
  have w {Y Z : Site k} (g : Y ⟶ Z) :
      (MotGerms.H x).map g ≫ (e Z).hom = (e Y).hom ≫ componentMap M Q g :=
    ConcreteCategory.hom_ext _ _ (commutes L N g)
  obtain ⟨hm,hp⟩ := (MotGerms.generators x).2 j p a b he hs
  refine ⟨?_,hp.of_iso (e W) (e U) (e V) (e T) (w a) (w b) (w j) (w p)⟩
  rw [mono_iff_injective]
  intro u v eq
  obtain ⟨u,rfl⟩ := (equivalence L N W).surjective u
  obtain ⟨v,rfl⟩ := (equivalence L N W).surjective v
  apply congrArg (equivalence L N W)
  apply (mono_iff_injective _).mp hm
  apply (equivalence L N V).injective
  rw [commutes,commutes]
  exact eq
end Stalk
end Components

open MotMappingPointwise (mapCocone)
open Mot.Relations Components Components.Stalk

lemma legMapped {C D J : SSet.{u+1}} (f : J ⟶ C) (c : Vertex (cocones f))
    (g : C ⟶ D) (z : Vertex J) :
    component (legs (f ≫ g) ((mapCocone f g).app _ c)) z =
      g.app _ (component (legs f c) z) := by
  rw [MotCompactTransport.legImage]
  change component (legs f c ≫ (ihom Δ[1]).map g) z = _
  unfold component
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,← SSet.const_comp,uncurry_natural_right]
  rfl

open MotSpanComparison (DiscretePushout squareEnd)

theorem squareGenerator (M : Model k) (x : (obj X).left)
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (hQ : Filtered.ColimitFunctor _ _ Q)
    (f : Span ⟶ B k) (d : Vertex (cocones f)) (hd : Square d) :
    DiscretePushout ((mapCocone f (M.j ≫ restrict x ≫ Q)).app _ d) := by
  obtain ⟨W,U,V,T,a,b,j,p,he,hs,ht,ha,hb,hj,hp⟩ := hd
  let R := M.j ≫ restrict x ≫ Q
  have tr (Z : Site k) : Truncated (Filtered.Obj (germValue M Q Z)) :=
    Discreteness.germ M x Q hQ (nerveEquiv.symm Z)
  refine ⟨_,_,_,_,Stalk.image M a Q,Stalk.image M b Q,Stalk.image M j Q,Stalk.image M p Q,
    tr W,tr U,tr V,tr T,?_,?_,?_,?_,?_,Stalk.pushout M Q hQ j p a b he hs⟩
  · exact congrArg (R.app _) ht
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,ha]; rfl
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,hb]; rfl
  · rw [legMapped,squareEnd,hj]; rfl
  · rw [legMapped,squareEnd,hp]; rfl

/-- A span of weakly discrete spaces with one monic branch has a weakly discrete
colimit. The pushout on components identifies the prescribed cocone with it. -/
theorem discretePushoutColimit {F : Span ⟶ Spaces.{u}} {d : Vertex (cocones F)}
    (hd : DiscretePushout d) : IsColimit F d := by
  obtain ⟨W,U,V,_,a,b,_,_,tw,tu,tv,_,_,ha,hb,_,_,hm,_⟩ := id hd
  obtain ⟨c,hc,ht⟩ := MotSpanTruncation.truncation F W U V a b ha hb tw tu tv hm
  exact MotSpanComparison.comparison F c d hc ht hd

theorem generators : Expected.generators.{u} := by
  intro k _ M X x J Q hQ G
  refine ⟨emptyGenerator M x Q hQ,?_⟩
  intro f d hd
  apply (MotMappingPointwise.imageCocone_iff _ _ _).mpr
  exact discretePushoutColimit (squareGenerator M x Q hQ f d hd)

end GeoVolumeTwo.MotCoherentGenerators
