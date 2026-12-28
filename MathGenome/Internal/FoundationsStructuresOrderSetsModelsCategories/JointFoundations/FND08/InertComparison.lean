import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InertComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.InertSquares
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.MappingSpan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Pointed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operadic
open Specs.JointFoundations.FND08.WideComposition
namespace JointFoundations.FND08.InertComparison
noncomputable section
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] uliftCategory
variable {E T X : SSet.{u}} {m n : FinStar} (p : E ⟶ Base) (a : m ⟶ n)
open InertSquares WideComposition WideKan

lemma baseInner [Quasicategory E] : InnerFibration p := by
  constructor
  rintro _ _ _ ⟨i,h,k⟩
  constructor
  intro f g sq
  obtain ⟨d,hd⟩ := Quasicategory.hornFilling h k f
  refine CommSq.HasLift.mk' ⟨d,hd.symm,Recovery.horn_inj h k ?_⟩
  rw [← Category.assoc,← hd,sq.w]

lemma factor (m : FinStar) (f : T ⟶ E) (h : f ≫ p = SSet.const (star m)) :
    ∃ g : T ⟶ (fiber p m).toSSet, g ≫ (fiber p m).ι = f := by
  refine ⟨Subcomplex.lift f ?_,rfl⟩
  rintro i _ ⟨t,rfl⟩
  apply (Subcomplex.mem_ofSimplex_obj_iff (star m) (p.app i (f.app i t))).mpr
  exact ⟨SimplexCategory.const _ _ 0,congr($(h.symm).app i t)⟩

lemma fiberQuasi [Quasicategory E] (m : FinStar) : Quasicategory (fiber p m).toSSet := by
  constructor
  intro d i f h k
  obtain ⟨g,hg⟩ := Quasicategory.hornFilling h k (f ≫ (fiber p m).ι)
  obtain ⟨w,hw⟩ := factor p m g (Recovery.horn_inj h k (by
    rw [← Category.assoc,← hg,Category.assoc,fiberBase,comp_const,comp_const]))
  exact ⟨w,by rw [← cancel_mono (fiber p m).ι,Category.assoc,hw,hg]⟩

lemma sourceInner [Quasicategory E] : InnerFibration (sourceEval p a) := by
  constructor
  rintro _ _ _ @⟨d,i,h,k⟩
  constructor
  intro f g sq
  let D := (Δ[d+2] : SSet.{u})
  let U := (Λ[d+2,i] : SSet.{u})
  let j : U ⟶ D := Λ[d+2,i].ι
  let b := g ≫ (fiber p m).ι
  have w : j ≫ b = ι₀ ≫ un f := by
    unfold b j
    rw [unSource,← Category.assoc f,sq.w,Category.assoc]
  have hb : b ≫ p = ι₀ ≫ snd D Δ[1] ≫ line a := by
    unfold b
    rw [Category.assoc,fiberBase,comp_const]
    rfl
  obtain ⟨l,hl,hl',hlp⟩ := KSeq.product j (SSet.stdSimplex.δ (1 : Fin 2)) p
    (fun s => innerAnodyneExtensions_pushoutObjObjι' s (.horn_ι h k) p (baseInner p).mem)
    (fst _ _ ≫ b) (un f) (snd _ _ ≫ line a) (by
      rw [whiskerRight_fst_assoc,w,← KSeq.ep1]
      unfold KSeq.ep
      rw [Category.assoc,← Category.assoc,KSeq.zinv,Category.id_comp]) (by
      rw [Category.assoc,hb,← KSeq.ep1]
      unfold KSeq.ep
      rw [Category.assoc,← Category.assoc,KSeq.zinv,Category.id_comp])
    (by rw [unBase]; simp)
  have hz : ι₀ ≫ l = b := by
    rw [← KSeq.ep1]; unfold KSeq.ep; rw [Category.assoc,hl]; rfl
  obtain ⟨s,hs⟩ := curryL l hlp (by
    intro t
    let v : U _⦋0⦌ := ⟨SSet.yonedaEquiv t,by simp⟩
    have tv : SSet.yonedaEquiv.symm v ≫ j = t := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]; rfl
    refine ⟨f.app _ v,?_⟩
    rw [← tv,comp_whiskerRight,Category.assoc,hl',← unRes,yonedaEquiv_symm_comp,unS])
  refine CommSq.HasLift.mk' ⟨s,unInj _ _ ?_,?_⟩
  · rw [unRes,hs]; exact hl'
  · rw [← cancel_mono (fiber p m).ι,Category.assoc,← unSource,hs,hz]

lemma existsLift (hp : InertLifts p) (ha : IsInert a) (v : E _⦋0⦌) (h : arity p v = m) :
    ∃ (y : E _⦋0⦌) (e : Edge v y), SSet.yonedaEquiv.symm e.edge ≫ p = line a ∧ CoCartesian p e := by
  subst m
  exact hp v n a ha

lemma sourceOnto (hp : InertLifts p) (ha : IsInert a) :
    Function.Surjective ((sourceEval p a).app (op ⦋0⦌)) := by
  intro x
  have ar : arity p x.val = m := by
    have w : p.app _ x.val = star m := by
      simpa [SSet.const,show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
        using congr($(fiberBase p m).app (op ⦋0⦌) x)
    unfold arity
    rw [w]; rfl
  obtain ⟨y,e,he,hc⟩ := existsLift p a hp ha x.val ar
  refine ⟨⟨bar e Δ[0],by unfold bar; rw [Category.assoc,he],
    fun t => ⟨_,_,e,barRes e t,hc⟩⟩,Subtype.ext ?_⟩
  change SSet.yonedaEquiv (ι₀ ≫ bar e Δ[0]) = x.val
  rw [(barEnds e _).1,yonedaEquiv_const]

def vertices (X : SSet.{u}) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌)

def onVertices (c : X _⦋0⦌ → E _⦋0⦌) : vertices X ⟶ E where
  app i := TypeCat.ofHom fun x => E.map (SimplexCategory.const i.unop ⦋0⦌ 0).op (c x)
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (SSet.const (X := vertices X) (c x)).naturality_apply f x

lemma onZero (c : X _⦋0⦌ → E _⦋0⦌) (x : X _⦋0⦌) :
    (onVertices c).app (op ⦋0⦌) x = c x := by
  change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (c x) = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

lemma prescribed (q : E ⟶ X) (hq : IsTrivialKanFibration q)
    (c : X _⦋0⦌ → E _⦋0⦌) (hc : ∀ x, q.app _ (c x) = x) :
    ∃ s : X ⟶ E, s ≫ q = 𝟙 X ∧ ∀ x, s.app _ x = c x := by
  let i := onVertices (X := X) (E := X) id
  have : Mono i := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro j
    apply (mono_iff_injective _).mpr
    intro x y h
    let t := (SimplexCategory.const ⦋0⦌ j.unop 0).op
    have e (z : (vertices X).obj j) : X.map t (i.app j z) = z :=
      (i.naturality_apply t z).symm.trans (onZero id z)
    exact (e x).symm.trans ((congrArg (X.map t) h).trans (e y))
  have := liftsAllMonos q hq i
  have sq : CommSq (onVertices c) i q (𝟙 X) := by
    constructor
    rw [Category.comp_id]
    ext j x
    exact ((q.naturality_apply (SimplexCategory.const j.unop ⦋0⦌ 0).op (c x))).trans
      (congrArg (X.map _) (hc x))
  refine ⟨sq.lift,sq.fac_right,fun x => ?_⟩
  have e : sq.lift.app _ (i.app (op ⦋0⦌) x) = (onVertices c).app _ x :=
    congr($(sq.fac_left).app (op ⦋0⦌) x)
  unfold i at e
  rw [onZero,onZero] at e
  exact e

open Specs.JointFoundations.FND08.MappingSpan in
lemma rightWeak [Quasicategory E] [Quasicategory X] (q : E ⟶ X)
    (x y : E _⦋0⦌) (h : IsTrivialKanFibration (WideMapPost x y q)) :
    WeakHomotopyEquivalence (MapRPost x y q) := by
  obtain ⟨l,r⟩ := MappingSpan.total.1 x y
  obtain ⟨l',r'⟩ := MappingSpan.total.1 (q.app _ x) (q.app _ y)
  obtain ⟨a,b⟩ := MappingSpan.total.2 x y q
  have w := (weakTwoOfThree (post x y q) (wide _ _)).2.2 l'.2
    (a.symm ▸ (weakTwoOfThree _ _).1 l.2 (MappingSpan.goodOfLift _ h).2)
  apply (weakTwoOfThree _ _).2.1 r.2
  rw [← b]
  exact (weakTwoOfThree _ _).1 w r'.2

theorem liftSections : Specs.JointFoundations.FND08.Operadic.liftSections.{u} := by
  intro E _ p hp m n a ha X q
  have hx : Quasicategory X := fiberQuasi p m
  have hi : InnerFibration q := sourceInner p a
  have hl := quasicategory_of_innerFibration q
  have hs := sourceOnto p a hp ha
  have hw := fun x y => rightWeak q x y (InertSquares.trivial p a ha x y)
  have ht := (boundaryLifting q hi hw).2 hs
  exact ⟨hx,hl,hi,hs,hw,ht,prescribed q ht⟩

lemma edgeAt {s : T ⟶ L p a} (f g : T ⟶ E)
    (h₀ : ι₀ ≫ un s = f) (h₁ : ι₁ ≫ un s = g) (t : T _⦋0⦌) :
    ∃ e : Edge (f.app _ t) (g.app _ t),
      SSet.yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ un s ∧ CoCartesian p e := by
  obtain ⟨x,y,e,h,_,hc,_⟩ := vertexData (s.app _ t)
  have eq : (SSet.const (X := Δ[0]) t) ▷ Δ[1] ≫ un s = bar e Δ[0] := by
    rw [← unRes,const_comp]
    exact unConst _ h
  have hx : f.app _ t = x := by
    have z := congrArg (fun b => ι₀ ≫ b) eq
    rw [ι₀_comp_assoc,h₀,const_comp,(barEnds e _).1] at z
    simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv z
  have hy : g.app _ t = y := by
    have z := congrArg (fun b => ι₁ ≫ b) eq
    rw [ι₁_comp_assoc,h₁,const_comp,(barEnds e _).2] at z
    simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv z
  rw [hx,hy]
  refine ⟨e,?_,hc⟩
  have z := congrArg (fun b => WideComposition.insert Δ[1] ≫ b) eq
  unfold bar at z
  rw [← Category.assoc,← Category.assoc,insert_snd,Category.id_comp] at z
  exact z.symm

lemma coordinate [Quasicategory E] (hp : InertLifts p) (ha : IsInert a) :
    ∃ (G : (fiber p m).toSSet ⟶ (fiber p n).toSSet)
      (H : (fiber p m).toSSet ⊗ Δ[1] ⟶ E),
      ι₀ ≫ H = (fiber p m).ι ∧ ι₁ ≫ H = G ≫ (fiber p n).ι ∧ H ≫ p = snd _ _ ≫ line a ∧
      ∀ t : (fiber p m).toSSet _⦋0⦌,
        ∃ e : Edge ((fiber p m).ι.app _ t) ((G ≫ (fiber p n).ι).app _ t),
          SSet.yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧ CoCartesian p e := by
  obtain ⟨s,hs,_⟩ := sectionHomotopy _ (liftSections p hp a ha).2.2.2.2.2.1
  have h₀ : ι₀ ≫ un s = (fiber p m).ι := by
    rw [unSource,← Category.assoc,hs,Category.id_comp]
  obtain ⟨G,hG⟩ := factor p n (ι₁ ≫ un s) (by rw [Category.assoc,unBase]; rfl)
  exact ⟨G,un s,h₀,hG.symm,unBase _,edgeAt p a _ _ h₀ hG.symm⟩

theorem comparison : Specs.JointFoundations.FND08.Operadic.comparison.{u} := by
  intro E _ p hp n
  choose G H h using fun j : Fin n.size => coordinate p (rho (n := n) j) hp (rho_inert j)
  refine ⟨Pi.lift G,fun j => ?_⟩
  dsimp only
  rw [Pi.lift_comp_π_assoc]
  exact ⟨H j,h j⟩

lemma representTriangle {x y z : E _⦋0⦌}
    (f : T ⟶ WideMap x y) (g : T ⟶ WideMap y z) (d : T ⊗ Δ[2] ⟶ E)
    (h : side 2 d = f ▷ Δ[1] ≫ ev _ _) (k : side 0 d = g ▷ Δ[1] ≫ ev _ _) :
    ∃ l : T ⟶ WideMap x z, composite f g l ∧ l ▷ Δ[1] ≫ ev _ _ = side 1 d := by
  let D (i : SimplexCategoryᵒᵖ) (s : T.obj i) := SSet.yonedaEquiv.symm s ▷ Δ[2] ≫ d
  have a (i : SimplexCategoryᵒᵖ) (s : T.obj i) : side 2 (D i s) = (f.app i s).val := by
    unfold D
    rw [sideRes,h,← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_comp,ev_simplex]
  have b (i : SimplexCategoryᵒᵖ) (s : T.obj i) : side 0 (D i s) = (g.app i s).val := by
    unfold D
    rw [sideRes,k,← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_comp,ev_simplex]
  let t : T ⟶ Tri x y z := {
    app i := TypeCat.ofHom fun s => ⟨D i s,by
      have l := (f.app i s).property
      have r := (g.app i s).property
      rw [← a] at l
      rw [← b] at r
      exact ⟨l,r,fixedLong _ l.1 r.2⟩⟩
    naturality := by
      intro i j u
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change D j (T.map u s) = SSet.stdSimplex.map u.unop ▷ Δ[2] ≫ D i s
      unfold D
      rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_naturality_left]; rfl }
  refine ⟨t ≫ long x y z,⟨t,?_,rfl⟩,?_⟩
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro s
    exact Prod.ext (Subtype.ext (a i s)) (Subtype.ext (b i s))
  · change side 1 (t ▷ Δ[2] ≫ evalTri x y z) = _
    congr 1
    ext ⟨i⟩ s
    obtain ⟨s,w⟩ := s
    change d.app _ ((SSet.yonedaEquiv.symm s).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 i)),w) = _
    erw [yonedaEquiv_symm_app_id]
    rfl

lemma constEv {x y : E _⦋0⦌} (e : Edge x y) (T : SSet.{u}) :
    (SSet.const (X := T) (WideComposition.pt e)) ▷ Δ[1] ≫ ev _ _ = bar e T := by
  rw [← comp_const (SSet.stdSimplex.isTerminalObj₀.from T) (WideComposition.pt e),
      ← yonedaEquiv_symm_zero,comp_whiskerRight,Category.assoc,ev_simplex,pt_val]
  simp [bar]

lemma postEv (f : X ⟶ E) (x y : X _⦋0⦌) :
    WideMapPost x y f ▷ Δ[1] ≫ ev _ _ = ev x y ≫ f := by
  simpa using readPost f (𝟙 (WideMap x y))

theorem wideNaturality : Specs.JointFoundations.FND08.Operadic.wideNaturality.{u} := by
  intro X E f g H h₀ h₁ x y e d he hd
  let T := WideMap x y
  let S : T ⊗ Sq ⟶ E := (α_ T Δ[1] Δ[1]).inv ≫ ev x y ▷ Δ[1] ≫ H
  have bot : bottom T ≫ S = ev x y ≫ f := by
    change ι₀ ≫ ev x y ▷ Δ[1] ≫ H = _
    rw [ι₀_comp_assoc,h₀]
  have up : top T ≫ S = ev x y ≫ g := by
    change ι₁ ≫ ev x y ▷ Δ[1] ≫ H = _
    rw [ι₁_comp_assoc,h₁]
  have l : left T ≫ S = bar e T := by
    change ι₀ ▷ Δ[1] ≫ ev x y ▷ Δ[1] ≫ H = _
    rw [← Category.assoc,← comp_whiskerRight,ev_zero,bar,he,← Category.assoc]
    rfl
  have r : right T ≫ S = bar d T := by
    change ι₁ ▷ Δ[1] ≫ ev x y ▷ Δ[1] ≫ H = _
    rw [← Category.assoc,← comp_whiskerRight,ev_one,bar,hd,← Category.assoc]
    rfl
  obtain ⟨v,hv,evv⟩ := representTriangle (WideMapPost x y f)
    (SSet.const (WideComposition.pt d)) (T ◁ A ≫ S)
    (by rw [(faceA S).1,bot,postEv]) (by rw [(faceA S).2.1,r,constEv])
  obtain ⟨w,hw,evw⟩ := representTriangle (SSet.const (WideComposition.pt e))
    (WideMapPost x y g) (T ◁ B ≫ S)
    (by rw [(faceB S).1,l,constEv]) (by rw [(faceB S).2.1,up,postEv])
  have eq : v = w := ev_injective _ _ (by rw [evv,evw,(faceA S).2.2,(faceB S).2.2])
  subst w
  exact ⟨_,_,v,⟨_,pt_val e,rfl⟩,⟨_,pt_val d,rfl⟩,hv,hw⟩

end
end JointFoundations.FND08.InertComparison
