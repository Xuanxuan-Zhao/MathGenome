import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RelativeMaps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_04

open CategoryTheory CategoryTheory.Limits SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Blocks Gluing
noncomputable section
universe u
namespace RelativeMapping
set_option backward.isDefEq.respectTransparency false
variable {X Y A : SSet.{u}}
lemma natural {i j : SimplexCategory} (h : i ⟶ j) :
    JoinMap (stdSimplex.{u}.map h) (𝟙 Δ[0]) ≫ (JoinSimplexIso j ⦋0⦌).hom =
    (JoinSimplexIso i ⦋0⦌).hom ≫ stdSimplex.map (block h (𝟙 ⦋0⦌)) := by
  apply (cancel_epi (JoinSimplexIso i ⦋0⦌).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro a
  apply stdSimplex.objEquiv.injective
  change stdSimplex.objEquiv a ≫ block (𝟙 _ ≫ h) (𝟙 ⦋0⦌) =
    stdSimplex.objEquiv a ≫ block h (𝟙 _)
  rw [Category.id_comp]

variable (x y : X _⦋0⦌) {f : Δ[0] ⟶ X} (hf : f = SSet.const y)
def incl (hf : f = SSet.const y) : MapR x y ⟶ Slice f where
  app t := TypeCat.ofHom fun a => ⟨(JoinSimplexIso t.unop ⦋0⦌).hom ≫ a.val, by
    change JoinRight _ _ ≫ _ ≫ _ = f
    rw [← Category.assoc,hf]
    exact a.property.2⟩
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (JoinSimplexIso j.unop ⦋0⦌).hom ≫ stdSimplex.map (block h.unop (𝟙 ⦋0⦌)) ≫ a.val =
      JoinMap (stdSimplex.map h.unop) (𝟙 Δ[0]) ≫ (JoinSimplexIso i.unop ⦋0⦌).hom ≫ a.val
    rw [← Category.assoc, ← Category.assoc, natural]

lemma inj (hf : f = SSet.const y) (t) : Function.Injective ((incl x y hf).app t) := by
  intro a b e
  apply Subtype.ext
  apply (cancel_epi (JoinSimplexIso t.unop ⦋0⦌).hom).mp
  exact congrArg Subtype.val e

instance (hf : f = SSet.const y) : Mono (incl x y hf) where
  right_cancellation a b e := by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    intro z
    exact inj x y hf t (ConcreteCategory.congr_hom (NatTrans.congr_app e t) z)

lemma proj (hf : f = SSet.const y) :
    incl x y hf ≫ SliceProjection f = SSet.const x := by
  apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro a
  change yonedaEquiv (JoinLeft _ _ ≫ (JoinSimplexIso t.unop ⦋0⦌).hom ≫ a.val) = _
  rw [← Category.assoc]
  exact congrArg (fun g : Std t.unop ⟶ X => yonedaEquiv g) a.property.1

abbrev pt (y : X _⦋0⦌) : Δ[0] ⟶ X := SSet.const y

lemma factor (a : A ⟶ Slice (pt y)) (h : a ≫ SliceProjection (pt y) = SSet.const x) :
    ∃ l : A ⟶ MapR x y, l ≫ incl x y (f := pt y) rfl = a := by
  let g (t) (z : A.obj t) : (MapR x y).obj t :=
    ⟨(JoinSimplexIso t.unop ⦋0⦌).inv ≫ (a.app t z).val, by
      constructor
      · have e := ConcreteCategory.congr_hom (NatTrans.congr_app h t) z
        change yonedaEquiv (JoinLeft _ _ ≫ (a.app t z).val) =
          yonedaEquiv (SSet.const (X := Std t.unop) x) at e
        change (JoinLeft _ _ ≫ (JoinSimplexIso t.unop ⦋0⦌).hom) ≫ _ ≫ _ = _
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        exact yonedaEquiv.injective e
      · change (JoinRight _ _ ≫ (JoinSimplexIso t.unop ⦋0⦌).hom) ≫ _ ≫ _ = _
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        exact (a.app t z).property⟩
  let i := incl x y (f := pt y) rfl
  have hg (t) (z : A.obj t) : i.app t (g t z) = a.app t z := by
    apply Subtype.ext
    exact Iso.hom_inv_id_assoc _ _
  refine ⟨{app t := TypeCat.ofHom (g t), naturality := ?_}, ?_⟩
  · intro t s k
    apply ConcreteCategory.hom_ext; intro z
    apply inj x y (f := pt y) rfl s
    change i.app s (g s (A.map k z)) = i.app s ((MapR x y).map k (g t z))
    rw [hg,i.naturality_apply,hg,a.naturality_apply]
  · apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; exact hg t

variable (p : X ⟶ Y)
def bottom : MapR (p.app _ x) (p.app _ y) ⟶
    pullback p (SliceProjection (pt y ≫ p)) :=
  pullback.lift (SSet.const x) (incl _ _ (f := pt y ≫ p) (const_comp y p))
    (by rw [proj,const_comp])

lemma comm :
    incl x y (f := pt y) rfl ≫ SliceVertexComparison p (pt y) =
    MapRPost x y p ≫ bottom x y p := by
  apply pullback.hom_ext
  · unfold SliceVertexComparison bottom
    rw [Category.assoc,Category.assoc,pullback.lift_fst,pullback.lift_fst,proj,comp_const]
  · unfold SliceVertexComparison bottom
    rw [Category.assoc,Category.assoc,pullback.lift_snd,pullback.lift_snd]
    apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext
    change 𝟙 _ ≫ ((JoinSimplexIso t.unop ⦋0⦌).hom ≫ a.val) ≫ p =
      (JoinSimplexIso t.unop ⦋0⦌).hom ≫ 𝟙 _ ≫ a.val ≫ p
    simp

instance : Mono (bottom x y p) where
  right_cancellation a b e := by
    have h := congrArg (fun k => k ≫ pullback.snd p (SliceProjection (pt y ≫ p))) e
    dsimp only [bottom] at h
    rw [Category.assoc,Category.assoc,pullback.lift_snd] at h
    exact (cancel_mono _).mp h

lemma square : IsPullback (incl x y (f := pt y) rfl) (MapRPost x y p)
    (SliceVertexComparison p (pt y)) (bottom x y p) := by
  let C := PullbackCone (SliceVertexComparison p (pt y)) (bottom x y p)
  have ex (s : C) := factor x y s.fst (by
    have h := congrArg (fun k => k ≫ pullback.fst p (SliceProjection (pt y ≫ p))) s.condition
    dsimp only [SliceVertexComparison,bottom] at h
    rwa [Category.assoc,Category.assoc,pullback.lift_fst,pullback.lift_fst,comp_const] at h)
  apply IsPullback.of_isLimit' ⟨comm x y p⟩
  refine PullbackCone.IsLimit.mk _ (fun s => (ex s).choose) (fun s => (ex s).choose_spec) ?_ ?_
  · intro s
    apply (cancel_mono (bottom x y p)).mp
    rw [Category.assoc,← comm,← Category.assoc,(ex s).choose_spec,s.condition]
  · intro s m h _
    exact (cancel_mono _).mp (h.trans (ex s).choose_spec.symm)

open JointFoundations.FND08.Outer

lemma invertible [KanComplex X] (a : Δ[1] ⟶ X) : InvertibleSegment a := by
  have := qcPoint (terminalIsTerminal (C := SSet.{u}))
  have hr : IsRightFibration (terminal.from X) := by
    intro n i _
    constructor
    intro u v _
    obtain ⟨z,hz⟩ := KanComplex.hornFilling u
    exact CommSq.HasLift.mk' ⟨z,hz.symm,by subsingleton⟩
  apply reflectRight _ hr
  let v := yonedaEquiv (terminal.from (Δ[0] : SSet.{u}))
  exact ⟨v,v,.id v,Subsingleton.elim _ _,by rw [JointFoundations.FND08.edgeTheory.unit]; infer_instance⟩

lemma firstHigher [KanComplex X] [KanComplex Y] (hp : IsRightFibration p) (r : ℕ) :
    HasLiftingProperty Λ[2+r,0].ι p := by
  have hi : InnerFibration p := ⟨fun _ _ _ ⟨i,lo,_⟩ => hp _ i lo⟩
  constructor
  intro a b sq
  obtain ⟨_,c,_,hc,_⟩ := pieces _ _ _ (firstPieces.{u} r)
  obtain ⟨z,hz,hp'⟩ := (bothOuter p hi r).1 a b sq.w
    (JoinLeft _ _ ≫ c) (by rw [Category.assoc,hc]; rfl) (invertible _)
  exact CommSq.HasLift.mk' ⟨z,hz,hp'⟩

lemma kan [KanComplex X] [KanComplex Y] (hp : IsRightFibration p) :
    IsKanFibration p := by
  intro n i
  by_cases e : i = 0
  · subst i
    cases n with
    | zero =>
      constructor
      intro a b sq
      obtain ⟨z,hz,hp'⟩ := liftRight p hp a b sq.w (invertible b)
      exact CommSq.HasLift.mk' ⟨z,hz,hp'⟩
    | succ r =>
      change HasLiftingProperty Λ[r+2,0].ι p
      rw [Nat.add_comm r 2]
      exact firstHigher p hp r
  · exact hp n i (Fin.pos_of_ne_zero e)

end RelativeMapping

open RelativeMapping
namespace JointFoundations.FND08

theorem relativeMaps : RelativeMaps.{u} := by
  intro X Y hx hy p hp x y
  have H := square x y p
  refine ⟨?_,incl x y (f := pt y) rfl,bottom x y p,fun _ _ => rfl,
    pullback.lift_fst _ _ _,?_,H,?_⟩
  · have := mapR_kan x y
    have := mapR_kan (p.app _ x) (p.app _ y)
    apply kan
    intro n i hi
    have := sliceVertexComparison p hp (pt y) n i hi
    exact H.hasLiftingProperty _
  · unfold bottom
    rw [pullback.lift_snd]
    intro t a
    rfl
  · intro e
    exact ⟨((IsPullback.of_hasPullback (MapRPost x y p) e).paste_horiz H).isoPullback⟩

end JointFoundations.FND08
