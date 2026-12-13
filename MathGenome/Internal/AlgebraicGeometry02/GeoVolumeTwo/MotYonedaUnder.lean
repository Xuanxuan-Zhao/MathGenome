import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaUnder
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaKernel
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYoneda
open GeoVolumeTwo.Mot KernelInterface Twisted MotMappingCore

namespace UnderConstruction
variable {B : SSet.{u+1}}

def family (H : Kernel B) (n : ℕ) (z : B _⦋n+n+1⦌) :=
  H.sectionMap.app (op ⦋n⦌) z

lemma coherent (H : Kernel B) : SectionData H.embed H.pt (family H) := by
  refine ⟨H.unit, ?_, ?_, ?_⟩
  · intro n m a d l r z
    rw [unique a d l r]
    exact NatTrans.naturality_apply H.sectionMap a.op z
  · intro n z
    have e : H.sectionMap ≫ evalAt _ 1 0 = target B ≫ SSet.const H.pt := by
      rw [H.start,SSet.comp_const]
    exact Kernel.applyComp e (m := op ⦋n⦌) z
  · intro n z
    exact (Kernel.applyComp H.finish (m := op ⦋n⦌) z).trans
      (Kernel.applyComp H.action (m := op ⦋n⦌) ((projection B).app _ z)).symm

lemma assemble (H : Kernel B) (r : H.RepresentsMaps) :
    SectionData H.embed H.pt (family H) ∧ Under H.embed H.pt (family H) :=
  ⟨coherent H, fun b => ⟨H.under b, rfl, rfl, r b⟩⟩
end UnderConstruction

namespace PrismComparison
open SSet MorphismProperty
variable {C E X A : SSet.{u}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma notLast {D : X.Subcomplex} (P : D.PairingCore) [P.IsProper]
    (h : ∀ s, P.index s ≠ Fin.last _) (x : P.pairing.II)
    {n : ℕ} (e : x.val.dim = n) :
    (P.pairing.isUniquelyCodimOneFace x).index e ≠ Fin.last _ := by
  obtain ⟨s,rfl⟩ := P.equivII.surjective x
  revert e
  rintro rfl
  simpa using h s

/-- The regular pairing for the product of the initial horn and a boundary
attaches only horns whose omitted vertex is strictly before the last one. -/
lemma hornBoundary (p : E ⟶ C) (hp : Filling.Lifts p True) (n : ℕ) :
    HasLiftingProperty (Subcomplex.unionProd.{u} Λ[1,0] ∂Δ[n]).ι p := by
  let P := prodStdSimplex.pairingCore.{u} (0 : Fin 1) n
  have h : ∀ s, P.index s ≠ Fin.last _ := by
    intro s
    dsimp [P, prodStdSimplex.pairingCore]
    simp
  let W : MorphismProperty SSet.{u} := fun _ _ f => Filling.Lifts f True
  suffices W.llp (Subcomplex.unionProd.{u} Λ[1,0] ∂Δ[n]).ι from this p hp
  exact transfiniteCompositionsOfShape_le _ _ _
    ⟨P.pairing.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.pairing.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [pushouts_le_iff, coproducts_le_iff]
      rintro _ _ _ ⟨c⟩ _ _ q hq
      exact hq c.index (.inl trivial) (Fin.lt_last_iff_ne_last.mpr (notLast P h c.s rfl))⟩

lemma prismLift (p : E ⟶ C) (hp : Filling.Lifts p True) (i : A ⟶ X) [Mono i]
    (sq : (curriedTensor SSet).PushoutObjObj Λ[1,0].ι i) :
    HasLiftingProperty sq.ι p := by
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[1,0].ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ q]
  suffices (MorphismProperty.monomorphisms _).rlp q.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _), Subcomplex.unionProd.pushoutObjObj_ι]
  exact hornBoundary p hp n

open Mot.MappingCore MotKan

lemma relativePrism (p : E ⟶ C) (hp : Filling.Lifts p True) (i : A ⟶ X) [Mono i]
    (a : Δ[1] ⊗ A ⟶ E) (b : Δ[1] ⊗ X ⟶ C) (e : Vertex E)
    (ha : a ≫ p = (Δ[1] ◁ i) ≫ b)
    (h₀ : atEnd 0 A ≫ a = SSet.const e)
    (hb : atEnd 0 X ≫ b = SSet.const (p.app _ e)) :
    ∃ d : Δ[1] ⊗ X ⟶ E, (Δ[1] ◁ i) ≫ d = a ∧ atEnd 0 X ≫ d = SSet.const e ∧ d ≫ p = b := by
  let T := horn 1 0
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) T.ι i
  have := prismLift p hp i s
  have eq (Y : SSet.{u}) : T.ι ▷ Y = snd _ _ ≫ atEnd 0 Y := by
    ext m z <;> first | rfl | exact horn_val 0 z.1
  have w : (T.ι ▷ A) ≫ a = ((T : SSet) ◁ i) ≫ SSet.const e := by
    rw [eq, Category.assoc,h₀,comp_const,comp_const]
  let u := s.isPushout.desc a (SSet.const e) w
  have l : s.inl ≫ u = a := s.isPushout.inl_desc _ _ w
  have r : s.inr ≫ u = SSet.const e := s.isPushout.inr_desc _ _ w
  have q : CommSq u s.ι p b := by
    constructor
    apply s.hom_ext
    · rw [← Category.assoc,l,s.inl_ι_assoc]; exact ha
    · rw [← Category.assoc,r,s.inr_ι_assoc,const_comp]
      change _ = (T.ι ▷ X) ≫ b
      rw [eq,Category.assoc,hb,comp_const]
  refine ⟨q.lift, ?_, ?_, q.fac_right⟩
  · change ((curriedTensor SSet).obj _).map i ≫ q.lift = a
    rw [← s.inl_ι,Category.assoc,q.fac_left,l]
  · let j : X ⟶ (T : SSet) ⊗ X := CartesianMonoidalCategory.lift (SSet.const (hornPoint 0)) (𝟙 _)
    change (j ≫ (curriedTensor SSet |>.map T.ι).app X) ≫ q.lift = _
    rw [← s.inr_ι,Category.assoc,Category.assoc,q.fac_left,r,comp_const]

open SimplexCategory
variable {n m : SimplexCategory}

/-- The collapse of the prism to the cone keeps the indices at time one
and sends every index at time zero to the new initial vertex. -/
def cut (t : n ⟶ ⦋1⦌) : n ⟶ ⦋n.len+1⦌ :=
  Hom.mk ⟨fun i => if t.toOrderHom i = 0 then 0 else i.succ, by
    intro i j h
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Fin.zero_le _
    · rename_i l r
      exact False.elim (l (le_antisymm ((t.toOrderHom.monotone h).trans (le_of_eq r)) (Fin.zero_le _)))
    · exact Fin.succ_le_succ_iff.mpr h⟩

lemma cut_nat (t : n ⟶ ⦋1⦌) (f : m ⟶ n) :
    cut (f ≫ t) ≫ prepend f = f ≫ cut t := by
  ext : 2
  funext i
  change (prepend f).toOrderHom (if t.toOrderHom (f.toOrderHom i) = 0 then 0 else i.succ) =
    if t.toOrderHom (f.toOrderHom i) = 0 then 0 else (f.toOrderHom i).succ
  split
  · exact prepend_zero _
  · exact prepend_succ _ _

def cone (C : SSet.{u}) : Δ[1] ⊗ Prefix C ⟶ C where
  app m := ↾fun z => C.map (cut (stdSimplex.objEquiv z.1)).op z.2
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    rintro ⟨t,z⟩
    change C.map (cut (stdSimplex.objEquiv ((Δ[1] : SSet).map f t))).op
        (C.map (prepend f.unop).op z) =
      C.map f (C.map (cut (stdSimplex.objEquiv t)).op z)
    erw [stdSimplex.map_apply,Equiv.apply_symm_apply,← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply,← C.map_comp,← C.map_comp,← op_comp,← op_comp,cut_nat]
    rfl

lemma cone_end : atEnd 1 (Prefix C) ≫ cone C = dropFirst C := by
  ext m z
  let t := stdSimplex.objEquiv ((atEnd 1 (Prefix C)).app m z).1
  have h : cut t = δ 0 := by
    ext : 2
    funext i
    exact (congrFun Fin.succAbove_zero i).symm
  change C.map (cut t).op z = _
  erw [h]
  exact (prefix_app m.unop.len z).symm

lemma cone_start (z : (Prefix C).obj (op n)) :
    (atEnd 0 (Prefix C) ≫ cone C).app _ z =
    (SSet.const (X := Prefix C) (apex z)).app _ z := by
  let t := stdSimplex.objEquiv ((atEnd 0 (Prefix C)).app _ z).1
  have h : cut t = SimplexCategory.const n ⦋0⦌ 0 ≫
      rev.map (SimplexCategory.const ⦋0⦌ ⦋n.len+1⦌ (Fin.last _)) := by
    ext : 2
    funext i
    change (0 : Fin (n.len+2)) = (rev.map _).toOrderHom _
    erw [rev_map_apply,SimplexCategory.const_apply,Fin.rev_last]
  change C.map (cut t).op z = _
  erw [h,op_comp,C.map_comp]
  rfl

open Mot.MappingUniversal
lemma start_eq (f : X ⟶ Prefix C) (x : Vertex C)
    (h : ∀ (n : SimplexCategory) (z : X.obj (op n)), apex (f.app _ z) = x) :
    atEnd 0 X ≫ (Δ[1] ◁ f) ≫ cone C = SSet.const x := by
  ext m z
  exact (cone_start (C := C) (n := m.unop) (f.app m z)).trans (by rw [h]; rfl)

lemma end_eq (f : X ⟶ Prefix C) :
    atEnd 1 X ≫ (Δ[1] ◁ f) ≫ cone C = f ≫ dropFirst C := by
  rw [← cone_end,← Category.assoc,← Category.assoc]
  rfl

variable (x y : Vertex C)
abbrev side := (oneSided x y : SSet)
def panel := (Δ[1] ◁ (oneSided x y).ι) ≫ cone C

def includeSide : side x y ⟶ mappingSpace x y :=
  restrictTo (curry (panel x y))
    (by
      change _ ≫ evalAt C 1 0 = _
      rw [← end_uncurry,uncurry_curry]
      exact start_eq _ x (fun _ z => z.property.1))
    (by
      change _ ≫ evalAt C 1 1 = _
      rw [← end_uncurry,uncurry_curry,panel,end_eq]
      ext m z
      exact z.property.2)

def grid := uncurry (forgetEndpoints x y)

lemma grid_end (i : Fin 2) :
    atEnd i (mappingSpace x y) ≫ grid x y = SSet.const (if i = 0 then x else y) := by
  rw [grid,end_uncurry]
  have h := mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at h
  fin_cases i
  · exact h.1
  · exact h.2

lemma panel_grid : (Δ[1] ◁ includeSide x y) ≫ grid x y = panel x y := by
  rw [grid,← uncurry_natural_left]
  exact uncurry_curry _

def stepTime (n : SimplexCategory) : ⦋n.len+1⦌ ⟶ ⦋1⦌ :=
  Hom.mk ⟨fun i => if i = 0 then 0 else 1,by
    intro i j h
    dsimp only
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | grind⟩

lemma step_cut (n : SimplexCategory) : cut (stepTime n) ≫ prepend (σ 0) = 𝟙 ⦋n.len+1⦌ := by
  ext : 2
  funext i
  induction i using Fin.cases with
  | zero => exact prepend_zero _
  | succ i =>
    change (prepend (σ 0)).toOrderHom (if (if i.succ = 0 then (0 : Fin 2) else 1) = 0
      then 0 else i.succ.succ) = i.succ
    simp only [Fin.succ_ne_zero, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    erw [prepend_succ]
    change ((0 : Fin (n.len+1)).predAbove i.succ).succ = _
    simp

/-- The staircase with one vertex at time zero recovers the original simplex. -/
lemma panelRecover (n : SimplexCategory) (z : (side x y).obj (op n)) :
    (panel x y).app (op ⦋n.len+1⦌)
      (stdSimplex.objEquiv.symm (stepTime n), (side x y).σ 0 z) = z.val := by
  have h : cut (stdSimplex.objEquiv (stdSimplex.objEquiv.{u}.symm (stepTime n))) ≫
      prepend (σ 0) = 𝟙 ⦋n.len+1⦌ := by rw [Equiv.apply_symm_apply,step_cut]
  have k := congrArg (fun f : ⦋n.len+1⦌ ⟶ ⦋n.len+1⦌ => C.map f.op z.val) h
  dsimp only at k
  rw [op_comp,C.map_comp,op_id,C.map_id] at k
  exact k

lemma panel_inj (P : Δ[1] ⊗ side x y ⟶ C)
    (hP : ∀ (n : SimplexCategory) (z : (side x y).obj (op n)),
      P.app (op ⦋n.len+1⦌) (stdSimplex.objEquiv.symm (stepTime n), (side x y).σ 0 z) = z.val)
    {Z : SSet.{u}} (a b : Z ⟶ side x y)
    (e : (Δ[1] ◁ a) ≫ P = (Δ[1] ◁ b) ≫ P) : a = b := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  let w : (Δ[1] ⊗ Z).obj (op ⦋m.unop.len+1⦌) :=
    (stdSimplex.objEquiv.{u}.symm (stepTime m.unop), Z.σ 0 z)
  have recover (f : Z ⟶ side x y) :
      ((Δ[1] ◁ f) ≫ P).app (op ⦋m.unop.len+1⦌) w = (f.app m z).val := by
    change (P).app (op ⦋m.unop.len+1⦌) (w.1, f.app _ (Z.map (σ (0 : Fin (m.unop.len+1))).op z)) = _
    rw [NatTrans.naturality_apply]
    exact hP m.unop (f.app m z)
  exact (recover a).symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋m.unop.len+1⦌)) w).trans
    (recover b))

instance includeSide_mono : Mono (includeSide x y) := by
  constructor
  intro Z a b hab
  apply panel_inj x y _ (panelRecover x y)
  have e := congrArg (fun f => uncurry (f ≫ forgetEndpoints x y)) hab
  rw [Category.assoc,Category.assoc,uncurry_natural_left a,uncurry_natural_left b] at e
  have u : includeSide x y ≫ forgetEndpoints x y = curry (panel x y) := rfl
  rwa [u,uncurry_curry] at e

/-- Repeat the apex before collapsing. This prescribes a lift over the image
of includeSide and ensures that the resulting retraction is strict. -/
def prescribed : Δ[1] ⊗ side x y ⟶ Prefix C :=
  (Δ[1] ◁ ((oneSided x y).ι ≫ repeatFirst C)) ≫ cone (Prefix C)

lemma prescribed_start : atEnd 0 _ ≫ prescribed x y = SSet.const (idEdge x) := by
  apply start_eq
  intro n z
  exact (repeat_apex (C := C) (n := n) z.val).trans (congrArg idEdge z.property.1)

lemma prescribed_end : atEnd 1 _ ≫ prescribed x y = (oneSided x y).ι := by
  rw [prescribed,end_eq,Category.assoc,repeat_target,Category.comp_id]

lemma prescribed_drop : prescribed x y ≫ dropFirst C = panel x y := by
  ext m z
  let t := stdSimplex.objEquiv z.1
  have e : δ 0 ≫ prepend (cut t) ≫ σ 0 = cut t := by
    ext : 2
    funext i
    change (σ 0).toOrderHom ((prepend (cut t)).toOrderHom ((0 : Fin (m.unop.len+2)).succAbove i)) =
      (cut t).toOrderHom i
    erw [Fin.succAbove_zero,prepend_succ]
    change (0 : Fin (m.unop.len+2)).predAbove ((cut t).toOrderHom i).succ = _
    simp
  refine (prefix_app m.unop.len ((prescribed x y).app m z)).trans ?_
  change C.map (δ 0).op (C.map (prepend (cut t)).op (C.map (σ 0).op z.2.val)) = _
  erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← C.map_comp,← C.map_comp,
    ← op_comp,Category.assoc,e]
  rfl

open MotMappingCopowers
abbrev I := (Δ[1] : SSet.{u})

def later : I.{u} ⊗ I ⟶ I where
  app _ := ↾fun z => stdSimplex.objMk
    ⟨fun j => max (stdSimplex.asOrderHom z.1 j) (stdSimplex.asOrderHom z.2 j),
      fun _ _ h => max_le_max ((stdSimplex.asOrderHom z.1).monotone h)
        ((stdSimplex.asOrderHom z.2).monotone h)⟩
  naturality _ _ _ := rfl

def bend : I ⊗ (X ⊗ I) ⟶ I ⊗ (I ⊗ X) :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ later)
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst _ _))

def diag : I ⊗ X ⟶ I ⊗ (I ⊗ X) :=
  CartesianMonoidalCategory.lift (fst _ _) (𝟙 _)

lemma bend_zero : (I ◁ (ι₀ (X := X))) ≫ bend = diag := by
  ext m z <;> try rfl
  · apply stdSimplex.ext
    intro i
    exact max_eq_left (Fin.zero_le _)

lemma bend_one : (I ◁ (ι₁ (X := X))) ≫ bend = atEnd 1 (I ⊗ X) := by
  ext m z <;> try rfl
  · apply stdSimplex.ext
    intro i
    exact max_eq_right (Fin.le_last _)

lemma bend_at_one : atEnd 1 (X ⊗ I) ≫ bend =
    fst _ _ ≫ atEnd 1 X ≫ atEnd 1 (I ⊗ X) := by
  ext m z <;> try rfl
  · apply stdSimplex.ext
    intro i
    exact max_eq_left (Fin.le_last _)

lemma bend_at_zero : atEnd 0 (X ⊗ I) ≫ bend =
    (β_ X I).hom ≫ (I ◁ atEnd 0 X) := by
  ext m z <;> try rfl
  · apply stdSimplex.ext
    intro i
    exact max_eq_right (Fin.zero_le _)

open Mot.MappingUniversal
lemma squareRel {x y : Vertex C} (q : I ⊗ (I ⊗ X) ⟶ C) (g : X ⟶ mappingSpace x y)
    (bottom : (I ◁ atEnd 0 X) ≫ q = SSet.const x)
    (top : atEnd 1 _ ≫ q = uncurry (g ≫ forgetEndpoints _ _)) :
    ∃ d : X ⟶ mappingSpace x y, d ≫ forgetEndpoints _ _ = curry (diag ≫ q) ∧ Rel d g := by
  have l : curry (bend ≫ q) ≫ evalAt C 1 0 = SSet.const x := by
    rw [← end_uncurry,uncurry_curry,← Category.assoc,bend_at_zero,Category.assoc,bottom,comp_const]
  have r : curry (bend ≫ q) ≫ evalAt C 1 1 = SSet.const y := by
    rw [← end_uncurry,uncurry_curry,← Category.assoc,bend_at_one,Category.assoc,Category.assoc,
      top,end_uncurry]
    rw [show (g ≫ forgetEndpoints x y) ≫ evalAt C 1 1 = SSet.const y from (mem g).2,comp_const]
  let H := restrictTo _ l r
  have hH : H ≫ forgetEndpoints _ _ = curry (bend ≫ q) := rfl
  refine ⟨ι₀ ≫ H, ?_, .rel _ _ ⟨H,rfl,mapExt ?_⟩⟩ <;>
    rw [Category.assoc,hH] <;> apply uncurry_injective <;>
    rw [uncurry_natural_left,uncurry_curry,← Category.assoc]
  · rw [bend_zero,uncurry_curry]
  · rw [bend_one,top]

variable {x y}

lemma apex_lift (d : I ⊗ X ⟶ Prefix C) (h : atEnd 0 X ≫ d = SSet.const (idEdge x))
    (n : SimplexCategory) (z : (I ⊗ X).obj (op n)) : apex (d.app _ z) = x := by
  let t := stdSimplex.objEquiv z.1
  let v := prepend t ≫ σ 0
  let w : (I ⊗ X).obj (op ⦋n.len+1⦌) := (stdSimplex.objEquiv.symm v, X.σ 0 z.2)
  have p (f : n ⟶ ⦋n.len+1⦌) :
      apex (d.app _ ((I ⊗ X).map f.op w)) = apex (d.app _ w) := by
    rw [NatTrans.naturality_apply,apex_map]
  have a : (I ⊗ X).map (δ 0).op w = z := by
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv (I.{u}.map (δ 0).op (stdSimplex.objEquiv.symm v)) = t
      erw [stdSimplex.map_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      ext : 2
      funext i
      change (σ 0).toOrderHom ((prepend t).toOrderHom ((0 : Fin (n.len+2)).succAbove i)) =
        t.toOrderHom i
      erw [Fin.succAbove_zero,prepend_succ]
      change (0 : Fin 2).predAbove (t.toOrderHom i).succ = _
      simp
    · exact δ_comp_σ_self_apply 0 _
  let f := SimplexCategory.const n ⦋n.len+1⦌ 0
  have b : (I ⊗ X).map f.op w = (atEnd 0 X).app _ (X.map f.op w.2) := by
    apply Prod.ext
    · apply stdSimplex.ext
      intro i
      change (σ 0).toOrderHom ((prepend t).toOrderHom 0) = 0
      erw [prepend_zero]
      rfl
    · rfl
  have r := (p (δ 0)).trans (p f).symm
  rw [a,b] at r
  refine r.trans ?_
  change apex ((atEnd 0 X ≫ d).app _ _) = _
  rw [h]
  exact (apex_map (SimplexCategory.const n ⦋0⦌ 0) (idEdge x)).trans (apex_id x)

def flipSquare : I ⊗ (I ⊗ X) ⟶ I ⊗ (I ⊗ X) :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ X) ≫ (α_ _ _ _).hom

/-- When the two initial sides are constant, both opposite sides are homotopic
to the diagonal relative to their endpoints. -/
theorem squareCompare (q : I ⊗ (I ⊗ X) ⟶ C) (g k : X ⟶ mappingSpace x y)
    (bottom : (I ◁ atEnd 0 X) ≫ q = SSet.const x)
    (top : atEnd 1 _ ≫ q = uncurry (g ≫ forgetEndpoints _ _))
    (left : atEnd 0 _ ≫ q = SSet.const x)
    (right : (I ◁ atEnd 1 X) ≫ q = uncurry (k ≫ forgetEndpoints _ _)) :
    Rel g k := by
  obtain ⟨a,ha,ra⟩ := squareRel q g bottom top
  obtain ⟨b,hb,rb⟩ := squareRel (flipSquare ≫ q) k left right
  have e : a = b := mapExt (ha.trans hb.symm)
  subst b
  exact .trans _ _ _ (.symm _ _ ra) rb

/-- Lift the universal prism starting at the identity edge of x. Its end gives
the retraction. Coning the lift gives the square comparing the round trip
with the original prism. -/
theorem includeSide_weak [C.Quasicategory] (x y : Vertex C) :
    WeakEquivalence (includeSide x y) := by
  have := oneSided_kan x y
  have := Pointwise.mappingKan x y
  obtain ⟨d,rel,start,over⟩ := relativePrism (dropFirst C) (fun i _ hi => prefixLift i hi)
    (includeSide x y) (prescribed x y) (grid x y) (idEdge x)
    ((prescribed_drop x y).trans (panel_grid x y).symm)
    (prescribed_start x y) (by rw [drop_idEdge,grid_end]; rfl)
  let M := mappingSpace x y
  let a := atEnd 1 M ≫ d
  have endy : a ≫ dropFirst C = SSet.const y := by
    unfold a; rw [Category.assoc,over,grid_end]; rfl
  let r : M ⟶ side x y := Subcomplex.lift a (by
    rintro m _ ⟨z,rfl⟩
    exact ⟨apex_lift d start m.unop ((atEnd 1 M).app m z),
      ConcreteCategory.congr_hom (NatTrans.congr_app endy m) z⟩)
  have ra : r ≫ (oneSided x y).ι = a := rfl
  apply isoOfInverse _ r
  · have h : includeSide x y ≫ r = 𝟙 _ := by
      apply (cancel_mono (oneSided x y).ι).mp
      rw [Category.assoc,ra,Category.id_comp]
      exact (congrArg (fun f => atEnd 1 (side x y) ≫ f) rel).trans (prescribed_end x y)
    rw [h]
    exact .refl _
  · let q := (I ◁ d) ≫ cone C
    apply Relation.EqvGen.symm
    apply squareCompare q
    · unfold q
      rw [← Category.assoc,← whiskerLeft_comp,start]
      ext m z
      change C.map (cut (stdSimplex.objEquiv z.1)).op
        (C.map (prepend (SimplexCategory.const m.unop ⦋0⦌ 0)).op (C.map (σ 0).op x)) = _
      erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← C.map_comp,← C.map_comp,
        ← op_comp]
      exact congrArg (fun f : m.unop ⟶ ⦋0⦌ => C.map f.op x) (Subsingleton.elim _ _)
    · rw [Category.id_comp]; exact (end_eq d).trans over
    · exact start_eq d x (apex_lift d start)
    · unfold q
      rw [← Category.assoc,← whiskerLeft_comp,Category.assoc r,uncurry_natural_left]
      change _ = (I ◁ r) ≫ uncurry (curry (panel x y))
      rw [uncurry_curry,panel,← Category.assoc,← whiskerLeft_comp,ra]

end PrismComparison

namespace UnderConstruction
open SSet Mot.MappingUniversal MotMappingCore.Pointwise Comparison PrismComparison
open scoped SSet.modelCategoryQuillen
variable {A C T : SSet.{u}}

/-- The first triangle composes the distinguished point with the induced action.
The second triangle has a constant initial edge, so its diagonal is weakly
equivalent as a map exactly when its final edge is. -/
lemma actionSquare [A.Quasicategory] [C.Quasicategory] [T.KanComplex]
    (q : A ⟶ C) (x y : Vertex A) (pt : Vertex C) (w : Vertex (Arr C))
    (s : (evalAt C 1 0).app _ w = pt) (k : (evalAt C 1 1).app _ w = q.app _ x)
    (i : T ⟶ mappingSpace x y) (hi : WeakEquivalence i)
    (p : T ⟶ mappingSpace pt (q.app _ y))
    (e : T ⟶ Arr (Arr C))
    (bot : e ≫ src _ = SSet.const w) (top : e ≫ tgt _ = p ≫ forgetEndpoints _ _)
    (left : e ≫ act (src C) = (i ≫ forgetEndpoints _ _) ≫ act (SSet.const pt))
    (right : e ≫ act (tgt C) = i ≫ forgetEndpoints _ _ ≫ act q) :
    pointAction q x y pt w ↔ WeakEquivalence p := by
  have := mappingKan x y
  have := mappingKan pt (q.app _ y)
  let t := Square.tri e 0
  have l : t ≫ edgeRestriction C 2 = SSet.const w := (Square.bottom e).trans bot
  have r : t ≫ edgeRestriction C 0 = i ≫ forgetEndpoints _ _ ≫ act q :=
    (Square.right e).trans right
  have a : (t ≫ edgeRestriction C 1) ≫ src C = SSet.const pt := by
    rw [(faceEnds t).1,l,const_comp]; exact congrArg SSet.const s
  have b : (t ≫ edgeRestriction C 1) ≫ tgt C = SSet.const (q.app _ y) := by
    rw [Square.seam,(faceEnds _).2.1,Square.top,top,(mem p).2]
  let d := restrictTo _ a b
  have wd : WeakEquivalence d ↔ WeakEquivalence p := by
    let v := p ≫ forgetEndpoints _ _
    refine triangleWeak (Square.tri e 1) (deg 0 v) (Square.seam e).symm
      (degId 0 v 1 (by decide)) ?_ ?_
    · rw [Square.left,left,degConst 0 v (i ≫ forgetEndpoints _ _) pt 2 (mem p).1 (by decide)]
    · rw [Square.top,top,degId 0 v 0 (by decide)]
  rw [← wd]
  constructor
  · rintro ⟨f,u,hf,lu,ru,du⟩
    apply (triangleWeak (a := d) (b := i ≫ f) t (i ≫ u) rfl
      (by rw [Category.assoc,du,Category.assoc])
      (by rw [Category.assoc,lu,comp_const,l]) (by rw [Category.assoc,ru,r])).mpr
    exact (weakCancelPost i f hf).mpr hi
  · intro hd
    exact (Realization.pointAction_test q x y pt w s k i d t hd l r rfl).mpr hi

variable {B : SSet.{u+1}} (H : Kernel B) (x y : Vertex B)

abbrev row := H.embed ≫ MappingCore.evaluate Spaces.{u} (opObjEquiv.symm x)

lemma row_eq {Z : SSet.{u+1}} (f : Z ⟶ tw B) (g : Z ⟶ B)
    (l : f ≫ source B = SSet.const (opObjEquiv.symm x)) (r : f ≫ target B = g) :
    f ≫ H.sectionMap ≫ tgt _ = g ≫ row H x := by
  rw [tgt,H.finish,← Category.assoc,← H.action]
  have e : f ≫ projection B = CartesianMonoidalCategory.lift
      (SSet.const (opObjEquiv.symm x)) g := by
    rw [Twisted.projection,comp_lift,l,r]
  rw [e,row,MappingCore.evaluate]
  rfl

abbrev forgetFiber : fiber x y ⟶ tw B := first (projection B) (SSet.const (X := 𝟙_ SSet) (opObjEquiv.symm x,y))

lemma section_target : (forgetFiber x y ≫ H.sectionMap) ≫ tgt _ =
    SSet.const ((row H x).app _ y) := by
  have r : forgetFiber x y ≫ projection B =
      SSet.const (Y := B.op ⊗ B) (opObjEquiv.symm x,y) := by
    ext m z
    · exact congrArg Prod.fst z.property
    · exact congrArg Prod.snd z.property
  rw [Category.assoc,row_eq H x _ (SSet.const y)
    (congrArg (· ≫ fst _ _) r) (congrArg (· ≫ snd _ _) r),const_comp]

def sectionOnFiber : fiber x y ⟶ mappingSpace H.pt ((row H x).app _ y) :=
  restrictTo (forgetFiber x y ≫ H.sectionMap)
    (by rw [Category.assoc,src,H.start,comp_const]) (section_target H x y)

/-- A family in the twisted arrow category from the identity of x to the
duplicated one-sided arrows, with fixed source and target given by panel. -/
def track := prescribed x y ≫ duplicate B

lemma track_start : MappingCore.atEnd 0 _ ≫ track x y = SSet.const (identityAt x) := by
  rw [track,← Category.assoc,prescribed_start,const_comp]
  have a : collapse ⦋0⦌ = 𝟙 ⦋1⦌ := by
    ext : 2
    funext i
    fin_cases i <;> rfl
  change SSet.const (Y := tw B) (B.map (collapse ⦋0⦌).op (B.σ 0 x)) = _
  erw [a,op_id,B.map_id]
  rfl

lemma track_source : track x y ≫ source B = SSet.const (opObjEquiv.symm x) := by
  ext m z
  have e := duplicate_source (C := B) (n := m.unop) ((prescribed x y).app _ z)
  rw [apex_lift _ (prescribed_start x y)] at e
  exact e

/-- Apply the section to track and use both maps out of the one-sided model
to compare the actual action with the section on the strict fiber. -/
theorem action_iff [B.Quasicategory] :
    pointAction (row H x) x y H.pt (H.sectionMap.app _ (identityAt x)) ↔
      WeakEquivalence (sectionOnFiber H x y) := by
  have := MotMapping.spaces.{u}.1
  have := oneSided_kan x y
  have := fiberKan x y
  have := mappingKan H.pt ((row H x).app _ y)
  let f := sectionOnFiber H x y
  have can : WeakEquivalence (toFiber x y ≫ f) ↔ WeakEquivalence f :=
    ⟨Realization.cancelPre _ _ (toFiber_weak x y),
      fun h => (weakCancelPost _ _ h).mpr (toFiber_weak x y)⟩
  refine Iff.trans ?_ can
  refine actionSquare (row H x) x y H.pt _ (H.endpoints x).1 (H.endpoints x).2
    (includeSide x y) (includeSide_weak x y) _
    (curry (track x y ≫ H.sectionMap)) ?_ ?_ ?_ ?_
  · rw [src,← end_uncurry,uncurry_curry,← Category.assoc,track_start,const_comp]
  · rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc,track,← Category.assoc,
      prescribed_end]
    rfl
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,Category.assoc,src,H.start,
      comp_const,uncurry_natural_right,comp_const]
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,Category.assoc,
      row_eq H x _ (panel x y) (track_source x y)
        (by rw [track,Category.assoc,duplicate_target,prescribed_drop]),
      ← Category.assoc (includeSide x y),uncurry_natural_right]
    change _ = uncurry (curry (panel x y)) ≫ _
    rw [uncurry_curry]

theorem representsMaps_iff [B.Quasicategory] :
    H.RepresentsMaps ↔ ∀ x y, WeakEquivalence (sectionOnFiber H x y) := by
  have := MotMapping.spaces.{u}.1
  apply forall_congr'
  intro b
  rw [initial_iff_pointAction]
  exact forall_congr' (fun y => action_iff H b y)

end UnderConstruction

namespace UnderConstruction
open SSet MotMappingExistence Mot.MappingUniversal Pointwise
variable {E S B : SSet.{u+1}}

/-- A coherent diagram together with a point on its pullback to E that
identifies the strict fibers of p with the spaces of points. -/
def Classified (p : E ⟶ S) : Prop :=
  ∃ (F : S ⟶ Spaces.{u}) (pt : Vertex Spaces.{u}) (s : E ⟶ Mapping Δ[1] Spaces.{u}),
    Diagram.objectSpace pt = 𝟙_ SSet ∧
    s ≫ evalAt _ 1 0 = SSet.const pt ∧ s ≫ evalAt _ 1 1 = p ≫ F ∧
    ∀ z : Vertex S,
      ∃ a : fiberProduct p (SSet.const (X := 𝟙_ SSet) z) ⟶ mappingSpace pt (F.app _ z),
        a ≫ forgetEndpoints _ _ = first _ _ ≫ s ∧ WeakEquivalence a

lemma compareTarget {X : SSet.{u+1}} {pt a b : Vertex Spaces.{u}}
    (g : X ⟶ mappingSpace pt a) (f : X ⟶ mappingSpace pt b)
    (e : a = b) (h : g ≫ forgetEndpoints _ _ = f ≫ forgetEndpoints _ _) :
    WeakEquivalence g ↔ WeakEquivalence f := by
  subst b
  rw [mapExt h]

theorem classified_iff [B.Quasicategory] :
    Classified (Twisted.projection B) ↔ ∃ H : Kernel B, H.RepresentsMaps := by
  constructor
  · rintro ⟨F,pt,s,u,l,r,k⟩
    let H : Kernel B := ⟨F,pt,u,s,l,r⟩
    refine ⟨H,(representsMaps_iff H).mpr ?_⟩
    intro x y
    obtain ⟨a,ha,wa⟩ := k (opObjEquiv.symm x,y)
    exact (compareTarget (sectionOnFiber H x y) a (H.value x y) ha.symm).mpr wa
  · rintro ⟨H,h⟩
    refine ⟨H.hom,H.pt,H.sectionMap,H.unit,H.start,H.finish,?_⟩
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := (opObjEquiv (X := B)).symm.surjective x
    have v := (representsMaps_iff H).mp h x y
    have t : ∀ z : Vertex Spaces.{u}, (row H x).app _ y = z →
        ∃ a : fiber x y ⟶ mappingSpace H.pt z,
          a ≫ forgetEndpoints _ _ = forgetFiber x y ≫ H.sectionMap ∧ WeakEquivalence a := by
      rintro _ rfl
      exact ⟨_,rfl,v⟩
    exact t _ (H.value x y)

/-- Reduction to straightening for small left fibrations. -/
theorem ofStraightening
    (straighten : ∀ {E S : SSet.{u+1}} [S.Quasicategory] (p : E ⟶ S),
      Small.{u} S.N → Small.{u} E.N → Filling.Lifts p True → Classified p) :
    KernelInterface.Expected.under.{u} := by
  intro B hB h
  have := quasiOp B
  have := productQuasi (C := B.op) (D := B)
  have hs := smallN (smallProduct (smallLevels (smallOpposite h)) (smallLevels h))
  obtain ⟨H,r⟩ := classified_iff.mp (straighten (Twisted.projection B) hs
    (Twisted.small h) (fun i _ hi => leftFibration _ i hi))
  exact ⟨_,_,_,assemble H r⟩

/-- The free locally Kan model supplies all equations of SectionData. -/
theorem freeSection (h : Small.{u} B.N) :
    SectionData (Realization.kernel h).embed (Realization.kernel h).pt
      (family (Realization.kernel h)) :=
  coherent _

theorem ofFreeComparison
    (test : ∀ {B : SSet.{u+1}} [B.Quasicategory] (h : Small.{u} B.N)
      (x y : Vertex B), Kan.HomotopyTest (sectionOnFiber (Realization.kernel h) x y)) :
    KernelInterface.Expected.under.{u} := by
  intro B hB h
  let H := Realization.kernel h
  refine ⟨_,_,_,assemble H ((representsMaps_iff H).mpr ?_)⟩
  intro x y
  have := MotMapping.spaces.{u}.1
  have := fiberKan x y
  have := mappingKan H.pt ((row H x).app _ y)
  exact (MotKan.homotopyTest _).mp (test h x y)

end UnderConstruction
end GeoVolumeTwo.MotYoneda

/- Coherent transport along flags. The missing face of the cube of rooted subsets is filled by a left fibration lifting problem. -/
namespace GeoVolumeTwo.MotYoneda.Transport
open GeoVolumeTwo.Mot MotMappingCore LongHom SSet SimplexCategory
variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}

structure Root (a : Index n) (s : Flag n m) : Prop where
  mono : Monotone s
  mem : ∀ i, a ∈ s i
  low : ∀ i j, j ∈ s i → a ≤ j

lemma Root.pre (h : Root a s) (f : l ⟶ m) : Root a (s ∘ f.toOrderHom) :=
  ⟨h.mono.comp f.toOrderHom.monotone, fun _ => h.mem _, fun _ => h.low _⟩

lemma Root.push (f : n ⟶ l) (h : Root a s) : Root (f.toOrderHom a) (imageFlag f s) :=
  ⟨fun _ _ w => Set.image_mono (h.mono w),fun i => Set.mem_image_of_mem _ (h.mem i),
    by rintro i _ ⟨j,hj,rfl⟩; exact f.toOrderHom.monotone (h.low i j hj)⟩

lemma rooted (h : Admissible a b s) : Root a s :=
  ⟨h.1,fun i => (h.2 i).1,fun i _ e => ((h.2 i).2.2 e).1⟩

lemma peakExists (h : Root a s) (i : Index m) : ∃ j, IsGreatest (s i) j := by
  classical
  let F := (s i).toFinset
  have u : F.Nonempty := ⟨a,Set.mem_toFinset.mpr (h.mem i)⟩
  exact ⟨F.max' u, Set.mem_toFinset.mp (F.max'_mem u),
    fun j hj => F.le_max' j (Set.mem_toFinset.mpr hj)⟩

def peak (h : Root a s) : m ⟶ n :=
  Hom.mk ⟨fun i => (peakExists h i).choose, fun i j w =>
    (peakExists h j).choose_spec.2 (h.mono w (peakExists h i).choose_spec.1)⟩

lemma peak_spec (h : Root a s) (i) : IsGreatest (s i) ((peak h).toOrderHom i) :=
  (peakExists h i).choose_spec

lemma peak_pre (h : Root a s) (f : l ⟶ m) : peak (h.pre f) = f ≫ peak h := by
  ext i : 3
  exact (peak_spec _ _).unique (peak_spec h _)

lemma peak_push (f : n ⟶ l) (h : Root a s) : peak (h.push f) = peak h ≫ f := by
  ext i : 3
  apply (peak_spec _ _).unique
  refine ⟨Set.mem_image_of_mem _ (peak_spec h i).1, ?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact f.toOrderHom.monotone ((peak_spec h i).2 hj)

lemma peak_end (h : Admissible a b s) : peak (rooted h) = SimplexCategory.const m n b := by
  ext i : 3
  exact (peak_spec _ _).unique ⟨(h.2 i).2.1,fun _ e => ((h.2 i).2.2 e).2⟩

lemma peak_join (h : Admissible a b s) (g : Root b t) (d : Root a r)
    (w : ∀ i, r i = s i ∪ t i) : peak d = peak g := by
  ext i : 3
  apply (peak_spec d i).unique
  rw [w]
  refine ⟨.inr (peak_spec g i).1,?_⟩
  rintro j (e|e)
  · exact ((h.2 i).2.2 e).2.trans ((peak_spec g i).2 (g.mem i))
  · exact (peak_spec g i).2 e

variable {D E : SSet.{u}} (R : (D ⊗ E).Subcomplex)
variable (z : D.obj (op n))

def Above (f : m ⟶ n) (x : E.obj (op m)) : Prop :=
  (D.map f.op z, x) ∈ R.obj (op m)

abbrev Input (a : Index n) (x : E.obj (op m)) := Above R z (SimplexCategory.const m n a) x

variable {R z} {x : E.obj (op m)}
lemma Above.pre {f : m ⟶ n} (h : Above R z f x) (k : l ⟶ m) :
    Above R z (k ≫ f) (E.map k.op x) := by
  unfold Above
  rw [op_comp,D.map_comp]
  exact R.map k.op h

lemma Above.face {f : l ⟶ n} {k : m ⟶ l} :
    Above R (D.map f.op z) k x ↔ Above R z (k ≫ f) x := by
  unfold Above
  rw [op_comp,D.map_comp]
  rfl

lemma Input.pre (h : Input R z a x) (k : l ⟶ m) : Input R z a (E.map k.op x) :=
  Above.pre h k

abbrev Domain (n : SimplexCategory) := ∀ {m : SimplexCategory}, Flag n m → Prop
def All : Domain n := fun _ => True
def Sparse : Domain n := fun s => ∃ j, ∀ i, j ∉ s i

variable (R z)
structure Rows (P : Domain n) where
  get : ∀ {m} {a : Index n} {s : Flag n m}, Root a s → P s →
    ∀ x : E.obj (op m), Input R z a x → E.obj (op m)
  over : ∀ {m} {a : Index n} {s : Flag n m} (h : Root a s) v x hx,
    Above R z (peak h) (get h v x hx)
  nat : ∀ {m} {a : Index n} {s : Flag n m} (h : Root a s) v x hx {l} (f : l ⟶ m) w,
    get (h.pre f) w _ (Input.pre hx f) = E.map f.op (get h v x hx)
  unit : ∀ {m} {a : Index n} {s : Flag n m} (h : Admissible a a s) v x hx,
    get (rooted h) v x hx = x
  comp : ∀ {m} {a b : Index n} {s t r : Flag n m} (h : Admissible a b s)
    (g : Root b t) (d : Root a r), (∀ i, r i = s i ∪ t i) →
    ∀ u v w x hx y hy, get (rooted h) u x hx = y → get d w x hx = get g v y hy

variable {R z}
lemma Rows.endOver {P : Domain n} (U : Rows R z P) (h : Admissible a b s) v x hx :
    Input R z b (U.get (rooted h) v x hx) := by
  have e := U.over (rooted h) v x hx
  rwa [peak_end] at e

abbrev Full (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) := Rows R z All

def restrict (U : Full R z) (f : l ⟶ n) : Full R (D.map f.op z) where
  get h _ x hx := U.get (h.push f) trivial x (Above.face.mp hx)
  over h _ x hx := Above.face.mpr (by rw [← peak_push]; exact U.over _ _ _ _)
  nat h _ x hx _ g _ := U.nat (h.push f) trivial x (Above.face.mp hx) g trivial
  unit h _ x hx := U.unit (admissible_image f h) trivial x (Above.face.mp hx)
  comp h g d w _ _ _ x hx y hy e :=
    U.comp (admissible_image f h) (g.push f) (d.push f)
      (fun i => by simp [imageFlag,w,Set.image_union]) trivial trivial trivial x
        (Above.face.mp hx) y (Above.face.mp hy) e

def lo (s : Flag n m) (b : Index n) : Flag n m := fun i => {j ∈ s i | j ≤ b}
def hi (s : Flag n m) (b : Index n) : Flag n m := fun i => {j ∈ s i | b ≤ j}

structure CutAt (s : Flag n m) (b : Index n) : Prop where
  mem : ∀ i, b ∈ s i
  left : Sparse (lo s b)
  right : Sparse (hi s b)

lemma CutAt.front (e : CutAt s b) (h : Root a s) : Admissible a b (lo s b) :=
  ⟨fun _ _ w _ v => ⟨h.mono w v.1,v.2⟩,
    fun i => ⟨⟨h.mem i,h.low _ _ (e.mem i)⟩,⟨e.mem i,le_rfl⟩,fun _ v => ⟨h.low _ _ v.1,v.2⟩⟩⟩

lemma CutAt.back (e : CutAt s b) (h : Root a s) : Root b (hi s b) :=
  ⟨fun _ _ w _ v => ⟨h.mono w v.1,v.2⟩,
    fun i => ⟨e.mem i,le_rfl⟩,fun _ _ v => v.2⟩

lemma halves (s : Flag n m) (b : Index n) (i) : s i = lo s b i ∪ hi s b i := by
  ext j
  simp only [lo,hi,Set.mem_ofPred_eq,Set.mem_union]
  grind

lemma Sparse.down (v : Sparse s) (w : ∀ i, t i ⊆ s i) : Sparse t := by
  obtain ⟨j,h⟩ := v
  exact ⟨j,fun i e => h i (w i e)⟩

lemma Sparse.pre (v : Sparse s) (f : l ⟶ m) : Sparse (s ∘ f.toOrderHom) := by
  obtain ⟨j,h⟩ := v
  exact ⟨j,fun _ => h _⟩

lemma CutAt.pre (e : CutAt s b) (f : l ⟶ m) : CutAt (s ∘ f.toOrderHom) b :=
  ⟨fun _ => e.mem _, e.left.pre f,e.right.pre f⟩

lemma firstCut (h : Root a s) (v : Sparse s) : CutAt s a :=
  ⟨h.mem,v.down (fun _ _ e => e.1),v.down (fun _ _ e => e.1)⟩

def Known : Domain n := fun s => ∃ b, CutAt s b
lemma CutAt.known (e : CutAt s b) : Known s := ⟨_,e⟩
lemma Known.pre (v : Known s) (f : l ⟶ m) : Known (s ∘ f.toOrderHom) := by
  obtain ⟨_,e⟩ := v
  exact (e.pre f).known

variable (U : Rows R z Sparse)

def viaCut (h : Root a s) (e : CutAt s b) (x) (hx : Input R z a (m := m) x) :=
  U.get (e.back h) e.right _ (U.endOver (e.front h) e.left x hx)

lemma via_sparse (h : Root a s) (e : CutAt s b) (v : Sparse s) x hx :
    viaCut U h e x hx = U.get h v x hx :=
  (U.comp (e.front h) (e.back h) h (halves s b) _ _ _ x hx _ (U.endOver (e.front h) e.left x hx) rfl).symm

lemma via_le (h : Root a s) (e : CutAt s b) (k : CutAt s c) (w : b ≤ c) x hx :
    viaCut U h e x hx = viaCut U h k x hx := by
  have d := part_ok h.mono e.mem k.mem w
  have v : Sparse (part s b c) := e.right.down (fun _ _ l => ⟨l.1,l.2.1⟩)
  have l : ∀ i, lo s c i = lo s b i ∪ part s b c i := by
    intro i
    ext j
    simp only [lo,part,Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_Icc]
    grind
  have r : ∀ i, hi s b i = part s b c i ∪ hi s c i := by
    intro i
    ext j
    simp only [hi,part,Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_Icc]
    grind
  have a₁ := U.endOver (e.front h) e.left x hx
  have a₂ := U.endOver (k.front h) k.left x hx
  have t := U.comp (e.front h) (rooted d) (rooted (k.front h)) l e.left v k.left x hx _ a₁ rfl
  exact U.comp d (k.back h) (e.back h) r v k.right e.right _ a₁ _ a₂ t.symm

lemma via_eq (h : Root a s) (e : CutAt s b) (k : CutAt s c) x hx :
    viaCut U h e x hx = viaCut U h k x hx :=
  (le_total b c).elim (fun w => via_le U h e k w x hx) (fun w => (via_le U h k e w x hx).symm)

lemma get_congr {P : Domain n} (V : Rows R z P) (h : Root a s) (g : Root b t)
    v w x hx y hy (d : a = b) (f : s = t) (u : x = y) :
    V.get h v x hx = V.get g w y hy := by subst_vars; rfl

lemma via_nat (h : Root a s) (e : CutAt s b) x hx (f : l ⟶ m) :
    viaCut U (h.pre f) (e.pre f) _ (Input.pre hx f) = E.map f.op (viaCut U h e x hx) := by
  unfold viaCut
  rw [← U.nat (e.back h) e.right _ (U.endOver (e.front h) e.left x hx) f (e.pre f).right]
  exact get_congr U _ _ _ _ _ _ _ _ rfl rfl (U.nat (rooted (e.front h)) e.left x hx f (e.pre f).left)

lemma decompose (h : Admissible a b s) (g : Root b t) (w : ∀ i, r i = s i ∪ t i) :
    lo r b = s ∧ hi r b = t := by
  constructor <;> funext i <;> ext j
  · change (j ∈ r i ∧ j ≤ b) ↔ _
    rw [w]
    refine ⟨?_,fun e => ⟨.inl e,((h.2 i).2.2 e).2⟩⟩
    rintro ⟨e|e,k⟩
    · exact e
    · rw [le_antisymm k (g.low i _ e)]; exact (h.2 i).2.1
  · change (j ∈ r i ∧ b ≤ j) ↔ _
    rw [w]
    refine ⟨?_,fun e => ⟨.inr e,g.low _ _ e⟩⟩
    rintro ⟨e|e,k⟩
    · rw [le_antisymm ((h.2 i).2.2 e).2 k]; exact g.mem i
    · exact e

lemma via_comp (h : Admissible a b s) (g : Root b t) (d : Root a r)
    (w : ∀ i, r i = s i ∪ t i) (u : Sparse s) (v : Sparse t)
    (k : CutAt r c) x hx y hy (eq : U.get (rooted h) u x hx = y) :
    viaCut U d k x hx = U.get g v y hy := by
  obtain ⟨l,r'⟩ := decompose h g w
  have e : CutAt r b := ⟨fun i => by rw [w]; exact .inr (g.mem i),l.symm ▸ u,r'.symm ▸ v⟩
  rw [via_eq U d k e]
  exact get_congr U _ _ _ _ _ _ _ _ rfl r' ((get_congr U _ _ _ _ _ _ _ _ rfl l rfl).trans eq)


def glued (h : Root a s) (v : Known s) x hx :=
  viaCut U h (Exists.choose_spec v) x hx

lemma glued_sparse (h : Root a s) (v : Known s) (e : Sparse s) x hx :
    glued U h v x hx = U.get h e x hx := via_sparse U h _ _ _ _

lemma glued_over (h : Root a s) (v : Known s) x hx :
    Above R z (peak h) (glued U h v x hx) := by
  let e : CutAt s v.choose := v.choose_spec
  rw [peak_join (e.front h) (e.back h) h (halves _ _)]
  exact U.over (e.back h) e.right _ (U.endOver (e.front h) e.left x hx)

lemma glued_nat (h : Root a s) (v : Known s) x hx (f : l ⟶ m) w :
    glued U (h.pre f) w _ (Input.pre hx f) = E.map f.op (glued U h v x hx) :=
  (via_eq U _ w.choose_spec (v.choose_spec.pre f) _ _).trans (via_nat U h v.choose_spec x hx f)

def Box (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) : SSet.{u} where
  obj m := {q : Flag n m.unop × E.obj m // Root 0 q.1 ∧ Input R z 0 q.2}
  map f := ↾fun q => ⟨(q.val.1 ∘ f.unop.toOrderHom,E.map f q.val.2),
      q.property.1.pre f.unop, Input.pre q.property.2 f.unop⟩
  map_id := by
    intro m
    apply ConcreteCategory.hom_ext
    intro q
    exact Subtype.ext (Prod.ext rfl (ConcreteCategory.congr_hom (E.map_id m) q.val.2))
  map_comp := by
    intro i j k f g
    apply ConcreteCategory.hom_ext
    intro q
    exact Subtype.ext (Prod.ext rfl (ConcreteCategory.congr_hom (E.map_comp f g) q.val.2))

def wall (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) : (Box R z).Subcomplex where
  obj _ := {q | Known q.val.1}
  map f := fun _ h => Known.pre h f.unop

def wallMap : (wall R z : SSet) ⟶ E where
  app _ := ↾fun q => glued U q.val.property.1 q.property _ q.val.property.2
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro q
    exact glued_nat U q.val.property.1 q.property _ q.val.property.2 f.unop _

def baseMap (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) : Box R z ⟶ D where
  app _ := ↾fun q => D.map (peak q.property.1).op z
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro q
    change D.map (peak (q.property.1.pre f.unop)).op z = _
    rw [peak_pre,op_comp,D.map_comp]
    rfl

def gate (s : Flag n m) (p : m ⟶ ⦋1⦌) : Flag n m :=
  fun i => {j ∈ s i | j ≠ Fin.last n.len ∨ p.toOrderHom i = 1}

lemma gate_ok (hn : (0 : Index n) < Fin.last n.len) (h : Root 0 s) (p : m ⟶ ⦋1⦌) :
    Root 0 (gate s p) := by
  refine ⟨?_,fun i => ⟨h.mem i,.inl hn.ne⟩,fun _ _ _ => Fin.zero_le _⟩
  rintro i j w k ⟨e,f|f⟩
  · exact ⟨h.mono w e,.inl f⟩
  · exact ⟨h.mono w e,.inr (le_antisymm (Fin.le_last _) (f.ge.trans (p.toOrderHom.monotone w)))⟩

lemma gate_known (hn : (0 : Index n) < Fin.last n.len)
    (h : Root 0 s) (v : Known s) (p : m ⟶ ⦋1⦌) : Known (gate s p) := by
  obtain ⟨b,e⟩ := v
  by_cases hb : b = Fin.last n.len
  · have d : Sparse s := e.left.down (fun _ _ l => ⟨l,hb.symm ▸ Fin.le_last _⟩)
    exact (firstCut (gate_ok hn h p) (d.down (fun _ _ l => l.1))).known
  exact ⟨b,fun i => ⟨e.mem i,.inl hb⟩,e.left.down (fun _ _ l => ⟨l.1.1,l.2⟩),
    e.right.down (fun _ _ l => ⟨l.1.1,l.2⟩)⟩

variable (hn : (0 : Index n) < Fin.last n.len)
include hn in
def sweep (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) : Δ[1] ⊗ Box R z ⟶ Box R z where
  app _ := ↾fun q => ⟨(gate q.2.val.1 (stdSimplex.objEquiv q.1),q.2.val.2),
    gate_ok hn q.2.property.1 _,q.2.property.2⟩
  naturality := by intros; rfl

include hn in
def sweepWall (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) :
    Δ[1] ⊗ (wall R z : SSet) ⟶ (wall R z : SSet) where
  app _ := ↾fun q => ⟨(sweep hn R z).app _ (q.1,q.2.val),
    gate_known hn q.2.val.property.1 q.2.property (stdSimplex.objEquiv q.1)⟩
  naturality := by intros; rfl

open Mot.MappingCore
include hn in
def floorMap (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) :
    Box R z ⟶ (wall R z : SSet) :=
  Subcomplex.lift (atEnd 0 _ ≫ sweep hn R z) (by
    rintro m _ ⟨q,rfl⟩
    apply CutAt.known (b := 0)
    apply firstCut ((sweep hn R z).app m ((atEnd 0 _).app m q)).property.1
    exact ⟨Fin.last _,fun i e => e.2.elim (fun f => f rfl) (by intro h; exact absurd h (by decide : (0 : Fin 2) ≠ 1))⟩)

include hn in
lemma sweep_one : atEnd 1 _ ≫ sweep hn R z = 𝟙 _ := by
  ext m q
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  ext j
  exact ⟨fun e => e.1,fun e => ⟨e,.inr rfl⟩⟩

include hn in
lemma sweepWall_one : atEnd 1 _ ≫ sweepWall hn R z = 𝟙 _ := by
  apply (cancel_mono (wall R z).ι).mp
  exact (congrArg ((wall R z).ι ≫ ·) (sweep_one hn (R := R) (z := z))).trans (Category.comp_id _)

open PrismComparison MotKan
variable {C A X : SSet.{u}}
lemma liftPrism (p : E ⟶ C) (hp : Twisted.Filling.Lifts p True) (i : A ⟶ X) [Mono i]
    (a : Δ[1] ⊗ A ⟶ E) (b : Δ[1] ⊗ X ⟶ C) (e : X ⟶ E)
    (ha : a ≫ p = (Δ[1] ◁ i) ≫ b)
    (h₀ : atEnd 0 A ≫ a = i ≫ e)
    (hb : atEnd 0 X ≫ b = e ≫ p) :
    ∃ d : Δ[1] ⊗ X ⟶ E, (Δ[1] ◁ i) ≫ d = a ∧ atEnd 0 X ≫ d = e ∧ d ≫ p = b := by
  let T := horn 1 0
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) T.ι i
  have := prismLift p hp i s
  have eq (Y : SSet.{u}) : T.ι ▷ Y = snd _ _ ≫ atEnd 0 Y := by
    ext m z <;> first | rfl | exact horn_val 0 z.1
  have w : (T.ι ▷ A) ≫ a = ((T : SSet) ◁ i) ≫ (snd _ _ ≫ e) := by
    rw [eq, Category.assoc,h₀]; rfl
  let u := s.isPushout.desc a ((snd _ _ ≫ e)) w
  have l : s.inl ≫ u = a := s.isPushout.inl_desc _ _ w
  have r : s.inr ≫ u = (snd _ _ ≫ e) := s.isPushout.inr_desc _ _ w
  have q : CommSq u s.ι p b := by
    constructor
    apply s.hom_ext
    · rw [← Category.assoc,l,s.inl_ι_assoc]; exact ha
    · rw [← Category.assoc,r,s.inr_ι_assoc,Category.assoc]
      change _ = (T.ι ▷ X) ≫ b
      rw [eq,Category.assoc,hb]
  refine ⟨q.lift, ?_, ?_, q.fac_right⟩
  · change ((curriedTensor SSet).obj _).map i ≫ q.lift = a
    rw [← s.inl_ι,Category.assoc,q.fac_left,l]
  · let j : X ⟶ (T : SSet) ⊗ X := CartesianMonoidalCategory.lift (SSet.const (hornPoint 0)) (𝟙 _)
    change (j ≫ (curriedTensor SSet |>.map T.ι).app X) ≫ q.lift = _
    rw [← s.inr_ι,Category.assoc,Category.assoc,q.fac_left,r,← Category.assoc]
    change (𝟙 X) ≫ e = _
    rw [Category.id_comp]


abbrev project (R : (D ⊗ E).Subcomplex) := R.ι ≫ fst D E
abbrev coord (R : (D ⊗ E).Subcomplex) := R.ι ≫ snd D E

def liftedWall : (wall R z : SSet) ⟶ (R : SSet) where
  app _ := ↾fun q => ⟨((baseMap R z).app _ q.val,(wallMap U).app _ q),
    glued_over U q.val.property.1 q.property _ q.val.property.2⟩
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro q
    have h := NatTrans.naturality_apply (baseMap R z) f q.val
    have k := NatTrans.naturality_apply (wallMap U) f q
    apply Subtype.ext; apply Prod.ext
    · exact h
    · exact k

include hn in
lemma extendBox (hp : Twisted.Filling.Lifts (project R) True) :
    ∃ d : Box R z ⟶ (R : SSet), (wall R z).ι ≫ d = liftedWall U ∧ d ≫ project R = baseMap R z := by
  obtain ⟨d,rel,_,over⟩ := liftPrism (project R) hp (wall R z).ι
    (sweepWall hn R z ≫ liftedWall U) (sweep hn R z ≫ baseMap R z)
    (floorMap hn R z ≫ liftedWall U) rfl rfl rfl
  refine ⟨atEnd 1 _ ≫ d,?_,?_⟩
  · change atEnd 1 _ ≫ (Δ[1] ◁ (wall R z).ι) ≫ d = _
    rw [rel,← Category.assoc,sweepWall_one,Category.id_comp]
  · rw [Category.assoc,over,← Category.assoc,sweep_one,Category.id_comp]

variable (d : Box R z ⟶ (R : SSet))
def read (h : Root a s) (x : E.obj (op m)) (hx : Input R z a x) : E.obj (op m) :=
  if e : a = 0 then (d.app _ ⟨(s,x),e ▸ h,e ▸ hx⟩).val.2
  else U.get h ⟨0,fun i k => e (le_antisymm (h.low i _ k) (Fin.zero_le _))⟩ x hx

variable (rel : (wall R z).ι ≫ d = liftedWall U)
include rel in
lemma read_known (h : Root a s) (v : Known s) x hx :
    read U d h x hx = glued U h v x hx := by
  unfold read
  split
  · subst a
    exact congrArg (fun q : R.toSSet.obj (op m) => q.val.2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app rel _) ⟨⟨(s,x),h,hx⟩,v⟩)
  · exact (glued_sparse U _ _ _ _ _).symm

include rel in
lemma read_sparse (h : Root a s) (v : Sparse s) x hx :
    read U d h x hx = U.get h v x hx :=
  (read_known U d rel h (firstCut h v).known x hx).trans (glued_sparse U _ _ _ _ _)

lemma read_over (over : d ≫ project R = baseMap R z) (h : Root a s) x hx :
    Above R z (peak h) (read U d h x hx) := by
  unfold read
  split
  · subst a
    let q : (Box R z).obj (op m) := ⟨(s,x),h,hx⟩
    have e : (d.app _ q).val.1 = D.map (peak h).op z :=
      by have k := ConcreteCategory.congr_hom (NatTrans.congr_app over (op m)) q; exact k
    unfold Above
    rw [← e]
    exact (d.app _ q).property
  · exact U.over _ _ _ _

lemma read_nat (h : Root a s) x hx (f : l ⟶ m) :
    read U d (h.pre f) _ (Input.pre hx f) = E.map f.op (read U d h x hx) := by
  unfold read
  split
  · subst a
    exact NatTrans.naturality_apply (d ≫ coord R) f.op
      (show (Box R z).obj (op m) from ⟨(s,x),h,hx⟩)
  · exact U.nat h _ x hx f _

include rel hn in
lemma read_unit (h : Admissible a a s) x hx : read U d (rooted h) x hx = x := by
  have v : Sparse s := by
    by_cases e : a = 0
    · subst a
      exact ⟨_,fun i l => hn.not_ge ((h.2 i).2.2 l).2⟩
    · exact ⟨0,fun i l => e (le_antisymm ((h.2 i).2.2 l).1 (Fin.zero_le _))⟩
  rw [read_sparse U d rel _ v,U.unit h]

include rel hn in
lemma read_comp (h : Admissible a b s) (g : Root b t) (q : Root a r)
    (w : ∀ i, r i = s i ∪ t i) x hx y hy (l : read U d (rooted h) x hx = y) :
    read U d q x hx = read U d g y hy := by
  by_cases e : a = b
  · subst b
    rw [read_unit U hn d rel h] at l
    subst y
    have eq : r = t := by
      funext i
      rw [w, singletonFlag h i,Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (g.mem i))]
    subst r
    rfl
  by_cases k : b = Fin.last n.len
  · have ht : Admissible b b t := ⟨g.mono,fun i =>
      ⟨g.mem i,g.mem i,fun j hj => ⟨g.low _ _ hj,k.symm ▸ Fin.le_last _⟩⟩⟩
    have eq : r = s := by
      funext i
      rw [w,singletonFlag ht i,Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (h.2 i).2.1)]
    subst r
    exact l.trans (read_unit U hn d rel ht y hy).symm
  have u : Sparse s := ⟨Fin.last _,fun i j => k (le_antisymm (Fin.le_last _) ((h.2 i).2.2 j).2)⟩
  have v : Sparse t := ⟨a,fun i j => e (le_antisymm ((h.2 i).2.2 (h.2 i).1).2 (g.low i _ j))⟩
  obtain ⟨e₁,e₂⟩ := decompose h g w
  have c : CutAt r b := ⟨fun i => by rw [w]; exact .inr (g.mem i),e₁.symm ▸ u,e₂.symm ▸ v⟩
  rw [read_sparse U d rel _ u] at l
  rw [read_known U d rel q c.known, read_sparse U d rel g v]
  exact via_comp U h g q w u v c.known.choose_spec x hx y hy l

include hn rel in
def complete (over : d ≫ project R = baseMap R z) : Full R z where
  get h _ := read U d h
  over h _ := read_over U d over h
  nat h _ x hx _ f _ := read_nat U d h x hx f
  unit h _ := read_unit U hn d rel h
  comp h g q w _ _ _ := read_comp U hn d rel h g q w


abbrev Piece (R : (D ⊗ E).Subcomplex) (n : SimplexCategory) :=
  Σ z : D.obj (op n), Full R z

def pull (V : Piece R n) (f : l ⟶ n) : Piece R l := ⟨_,restrict V.2 f⟩

lemma piece_ext {P Q : Piece R n} (e : P.1 = Q.1)
    (w : ∀ {m} {a : Index n} {s : Flag n m} (h : Root a s) x hx hx',
      P.2.get h trivial x hx = Q.2.get h trivial x hx') : P = Q := by
  obtain ⟨p,⟨f,h⟩⟩ := P
  obtain ⟨q,⟨g,k⟩⟩ := Q
  change p = q at e
  subst q
  have : @f = @g := by
    funext m a s h _ x hx
    exact w h x hx hx
  subst g
  rfl

lemma piece_get {P Q : Piece R n} (e : P = Q) (h : Root a s) (g : Root b t) x hx hx'
    (l : a = b) (k : s = t) :
    P.2.get h trivial x hx = Q.2.get g trivial x hx' := by subst_vars; rfl

def total (R : (D ⊗ E).Subcomplex) : SSet.{u} where
  obj n := Piece R n.unop
  map f := ↾fun V => pull V f.unop
  map_id := by
    intro i
    apply ConcreteCategory.hom_ext
    intro V
    apply piece_ext
    · exact ConcreteCategory.congr_hom (D.map_id i) V.1
    intro m a s h x hx hx'
    exact get_congr V.2 (h.push (𝟙 i.unop)) h _ _ _ (Above.face.mp hx) _ hx' rfl
      (funext fun _ => Set.image_id _) rfl
  map_comp := by
    intro i j k f g
    apply ConcreteCategory.hom_ext
    intro V
    apply piece_ext
    · exact ConcreteCategory.congr_hom (D.map_comp f g) V.1
    intro m a s h x hx hx'
    exact get_congr V.2 (h.push (g.unop ≫ f.unop)) ((h.push g.unop).push f.unop)
      trivial trivial x (Above.face.mp hx) x (Above.face.mp (Above.face.mp hx')) rfl
      (funext fun _ => (Set.image_image f.unop.toOrderHom g.unop.toOrderHom _).symm) rfl

def forget (R : (D ⊗ E).Subcomplex) : total R ⟶ D where
  app _ := ↾fun z => z.1
  naturality := by intros; rfl

open MotMappingExistence.Crossing.Limit.Decoration (Miss stable rangeFix)
lemma adapt (h : Root a s) (v : Sparse s) :
    ∃ p : n ⟶ n, Miss p ∧ Fixes p s ∧ ∀ r : n ⟶ n, Fixes r s → p ≫ r = p := by
  let i := Fin.last m.len
  have a' : Admissible a ((peak h).toOrderHom i) (fun _ : Index m => s i) :=
    ⟨monotone_const,fun _ => ⟨h.mem i,(peak_spec h i).1,
      fun _ e => ⟨h.low _ _ e,(peak_spec h i).2 e⟩⟩⟩
  obtain ⟨p,f,k⟩ := retractFlag a'
  obtain ⟨j,w⟩ := v
  refine ⟨p,⟨j,?_⟩,fun t d e => f i d (h.mono (Fin.le_last t) e),?_⟩
  · intro x e
    obtain ⟨_,l⟩ := k x
    exact w i (e ▸ l)
  · intro r g
    ext : 2
    funext x
    obtain ⟨_,l⟩ := k x
    exact g i _ l

structure Boundary (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) where
  face : ∀ {l} (f : l ⟶ n), Miss f → Full R (D.map f.op z)
  natural : ∀ {l} (f : l ⟶ n) (v : Miss f) {k} (g : k ⟶ l),
    (⟨_,face (g ≫ f) (stable f v g)⟩ : Piece R k) = pull ⟨_,face f v⟩ g

namespace Boundary
variable (B : Boundary R z)
lemma compat (f : l ⟶ n) (v : Miss f) (g : m ⟶ l) (k : m ⟶ n)
    (w : Miss k) (e : k = g ≫ f) :
    (⟨_,B.face k w⟩ : Piece R m) = pull ⟨_,B.face f v⟩ g := by
  subst k
  exact B.natural f v g

lemma fixed_input {f : n ⟶ n} (h : Root a s) (u : Fixes f s)
    (hx : Input R z a x) : Input R (D.map f.op z) a x := by
  apply Above.face.mpr
  change Input R z (f.toOrderHom a) x
  rw [u 0 a (h.mem 0)]
  exact hx

def atFix (h : Root a s) (f : n ⟶ n) (v : Miss f) (u : Fixes f s) x hx :=
  (B.face f v).get h trivial x (fixed_input h u hx)

lemma same (h : Root a s) {f g : n ⟶ n} (v : Miss f) (w : Miss g)
    (u : Fixes f s) (k : Fixes g s) (e : f ≫ g = f) x hx :
    B.atFix h f v u x hx = B.atFix h g w k x hx := by
  have i := fixed_input h k hx
  have j := fixed_input h u i
  exact (piece_get (B.compat g w f f v e.symm) h h x (fixed_input h u hx) j rfl rfl).trans
    (get_congr (B.face g w) (h.push f) h trivial trivial x (Above.face.mp j) x i
      (u 0 _ (h.mem 0)) (fix_image u) rfl)

def entry (h : Root a s) (v : Sparse s) x hx :=
  B.atFix h (adapt h v).choose (adapt h v).choose_spec.1 (adapt h v).choose_spec.2.1 x hx

lemma entry_eq (h : Root a s) (v : Sparse s) (f : n ⟶ n) (w : Miss f)
    (u : Fixes f s) x hx :
    B.entry h v x hx = (B.face f w).get h trivial x (fixed_input h u hx) :=
  B.same h _ w _ u ((adapt h v).choose_spec.2.2 f u) x hx

def extract : Rows R z Sparse where
  get h v := B.entry h v
  over h v x hx := by
    obtain ⟨p,d,u,_⟩ := adapt h v
    rw [entry_eq B h v p d u]
    have q := Above.face.mp ((B.face p d).over h trivial x (fixed_input h u hx))
    have e : peak h ≫ p = peak h := by
      ext i : 3
      exact u i _ (peak_spec h i).1
    rwa [e] at q
  nat h v x hx _ f w := by
    obtain ⟨p,d,u,_⟩ := adapt h v
    rw [entry_eq B h v p d u,entry_eq B (h.pre f) w p d (fun _ => u _)]
    exact (B.face p d).nat h trivial x _ f trivial
  unit h v x hx := by
    obtain ⟨p,d,u,_⟩ := adapt (rooted h) v
    rw [entry_eq B _ v p d u]
    exact (B.face p d).unit h trivial _ _
  comp h g q w u v k x hx y hy e := by
    obtain ⟨p,d,j,_⟩ := adapt q k
    have j₁ := fun i l hl => j i l (by rw [w]; exact Or.inl hl)
    have j₂ := fun i l hl => j i l (by rw [w]; exact Or.inr hl)
    rw [entry_eq B _ u p d j₁] at e
    rw [entry_eq B _ k p d j,entry_eq B _ v p d j₂]
    exact (B.face p d).comp h g q w trivial trivial trivial x _ y _ e

lemma onFace (V : Full R z)
    (w : ∀ {m} {a : Index n} {s : Flag n m} (h : Root a s) v x hx,
      V.get h trivial x hx = B.entry h v x hx)
    (f : l ⟶ n) (v : Miss f) :
    (⟨_,B.face f v⟩ : Piece R l) = pull ⟨_,V⟩ f := by
  obtain ⟨p,d,u⟩ := rangeFix f v
  have e : f ≫ p = f := by ext : 2; exact funext u
  apply piece_ext
  · rfl
  intro m a s h x hx hx'
  have fx : Fixes p (imageFlag f s) := by
    rintro i j ⟨k,_,rfl⟩
    exact u _
  have sp : Sparse (imageFlag f s) := by
    obtain ⟨k,hk⟩ := v
    exact ⟨k,by rintro _ ⟨j,_,hj⟩; exact hk j hj⟩
  have i := fixed_input (h.push f) fx (Above.face.mp hx)
  have hi : Input R (D.map f.op (D.map p.op z)) a x := Above.face.mpr i
  exact (piece_get (B.compat p d f f v e.symm) h h x hx hi rfl rfl).trans
    ((entry_eq B (h.push f) sp p d fx x (Above.face.mp hx)).symm.trans
      (w (h.push f) sp x (Above.face.mp hx)).symm)

def pointRow (z : D.obj (op ⦋0⦌)) : Full R z where
  get _ _ x _ := x
  over h _ x hx := by
    rename_i m a s v
    have e : peak h = SimplexCategory.const m _ a := by subsingleton
    rw [e]
    exact hx
  nat _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ e := e

include B in
lemma fill (hp : Twisted.Filling.Lifts (project R) True) :
    ∃ V : Full R z, ∀ {l} (f : l ⟶ n) (v : Miss f),
      (⟨_,B.face f v⟩ : Piece R l) = pull ⟨_,V⟩ f := by
  rcases n with ⟨_|d⟩
  · refine ⟨pointRow z,?_⟩
    rintro l f ⟨j,k⟩
    exact False.elim (k 0 (Subsingleton.elim (α := Fin 1) _ _))
  · have hn : (0 : Index ⦋d+1⦌) < Fin.last (d+1) := Nat.zero_lt_succ _
    obtain ⟨t,r,k⟩ := extendBox B.extract hn hp
    exact ⟨complete B.extract hn t r k, B.onFace _ (fun h v x hx =>
      read_sparse B.extract t r h v x hx)⟩

end Boundary

def boundaryIndex (f : l ⟶ n) (v : Miss f) : (∂Δ[n.len] : SSet.{u}).obj (op l) := by
  refine ⟨stdSimplex.objEquiv.symm f, (mem_boundary_iff_notMem_range _).mpr ?_⟩
  obtain ⟨j,e⟩ := v
  exact ⟨j,by rintro ⟨x,hx⟩; exact e x hx⟩

lemma place (V : Piece R l) {z : D.obj (op l)} (e : V.1 = z) :
    ∃ U : Full R z, (⟨z,U⟩ : Piece R l) = V := by
  subst z
  exact ⟨V.2,rfl⟩

lemma boundaryLift (hp : Twisted.Filling.Lifts (project R) True)
    (H : (∂Δ[n.len] : SSet) ⟶ total R)
    (sq : CommSq H ∂Δ[n.len].ι (forget R) (SSet.yonedaEquiv.symm z)) :
    sq.HasLift := by
  have h {l} (f : l ⟶ n) (v : Miss f) : ∃ U : Full R (D.map f.op z),
      (⟨_,U⟩ : Piece R l) = H.app _ (boundaryIndex f v) :=
    place _ (by have k := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op l)) (boundaryIndex f v); exact k)
  let b : Boundary R z := {
    face := fun f v => (h f v).choose
    natural := by
      intro l f v k g
      rw [(h f v).choose_spec,(h _ _).choose_spec]
      exact NatTrans.naturality_apply H g.op (boundaryIndex f v) }
  obtain ⟨V,w⟩ := b.fill hp
  refine ⟨⟨SSet.yonedaEquiv.symm (show (total R).obj (op n) from ⟨z,V⟩),?_,?_⟩⟩
  · ext l x
    let f : l.unop ⟶ n := stdSimplex.objEquiv x.val
    have v : Miss f := by
      obtain ⟨j,hj⟩ := (mem_boundary_iff_notMem_range _).mp x.property
      exact ⟨j,fun t ht => hj ⟨t,ht⟩⟩
    have hx : boundaryIndex f v = x := Subtype.ext (stdSimplex.objEquiv.symm_apply_apply x.val)
    rw [← hx]
    exact (w f v).symm.trans (h f v).choose_spec
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl

/-- A left fibration admits coherent transports, relative to any already
chosen transports over a subcomplex. -/
theorem transportTrivial (hp : Twisted.Filling.Lifts (project R) True) : Kan.Trivial (forget R) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro H b sq
  obtain ⟨z,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  exact boundaryLift hp H sq

end GeoVolumeTwo.MotYoneda.Transport

/- Relative transport for the graph and the prism. Over constant base simplices the prism uses the last lower vertex. -/
namespace GeoVolumeTwo.MotYoneda.Transport
open GeoVolumeTwo.Mot MotMappingCore LongHom SSet SimplexCategory
variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}

variable {D E S : SSet.{u}} (p : E ⟶ S)

def graph : (S ⊗ E).Subcomplex where
  obj i := {z | p.app i z.2 = z.1}
  map f := by
    intro z h
    change p.app _ z.2 = z.1 at h
    exact (NatTrans.naturality_apply p f z.2).trans (congrArg _ h)

abbrev I := (Δ[1] : SSet.{u})
abbrev clockOf (z : (I ⊗ E).obj (op n)) := stdSimplex.objEquiv z.1

def Lower (t : n ⟶ ⦋1⦌) := ∀ i, t.toOrderHom i = 0
def Upper (t : n ⟶ ⦋1⦌) := ∀ i, t.toOrderHom i = 1

def bridge : ((I ⊗ E) ⊗ E).Subcomplex where
  obj i := {z | p.app i z.2 = p.app i z.1.2 ∧ ∀ {m : SimplexCategory} (f : m ⟶ i.unop),
    Lower (f ≫ clockOf z.1) → E.map f.op z.2 = E.map f.op z.1.2}
  map := by
    intro i j g z h
    refine ⟨(NatTrans.naturality_apply p g z.2).trans
      ((congrArg _ h.1).trans (NatTrans.naturality_apply p g z.1.2).symm),?_⟩
    intro m f l
    have k := h.2 (f ≫ g.unop) l
    rw [op_comp,E.map_comp] at k
    exact k

lemma pairLift {R : (D ⊗ E).Subcomplex} {A B : SSet.{u}} {i : A ⟶ B}
    {a : A ⟶ (R : SSet)} {b : B ⟶ D} (q : CommSq a i (project R) b)
    (d : B ⟶ E) (w : i ≫ d = a ≫ coord R)
    (e : ∀ m (x : B.obj m), (b.app _ x,d.app _ x) ∈ R.obj m) :
    q.HasLift := by
  let g : B ⟶ (R : SSet) := Subcomplex.lift (CartesianMonoidalCategory.lift b d) (by
    rintro m _ ⟨x,rfl⟩; exact e m x)
  refine ⟨⟨g,?_,rfl⟩⟩
  apply (cancel_mono R.ι).mp
  rw [Category.assoc,show g ≫ R.ι = _ from Subcomplex.lift_ι _ _,comp_lift,← q.w,w]
  rfl

lemma graph_left (hp : Twisted.Filling.Lifts p True) :
    Twisted.Filling.Lifts (project (graph p)) True := by
  intro d i _ hi
  have := hp i (.inl trivial) hi
  constructor
  intro a b q
  have k : CommSq (a ≫ coord (graph p)) Λ[d,i].ι p b := by
    constructor
    rw [← q.w]
    ext m x
    exact (a.app m x).property
  exact pairLift q k.lift k.fac_left fun m x =>
    by have r := ConcreteCategory.congr_hom (NatTrans.congr_app k.fac_right m) x; exact r

lemma bridge_lower {m} (z : (bridge p : SSet).obj (op m))
    (h : Lower (clockOf z.val.1)) : z.val.2 = z.val.1.2 := by
  have k := z.property.2 (𝟙 m) h
  rw [op_id,E.map_id] at k
  exact k

lemma bridge_left (hp : Twisted.Filling.Lifts p True) :
    Twisted.Filling.Lifts (project (bridge p)) True := by
  intro d i _ hi
  have := hp i (.inl trivial) hi
  constructor
  intro a b q
  have ba (m) (x : (Λ[d,i] : SSet).obj m) :
      (a.app _ x).val.1 = b.app m x.val :=
    by have r := ConcreteCategory.congr_hom (NatTrans.congr_app q.w m) x; exact r
  by_cases h : ∀ m (x : (Δ[d] : SSet.{u}).obj m), Lower (clockOf (b.app _ x))
  · apply pairLift q (b ≫ snd _ _)
    · ext m x
      exact (congrArg Prod.snd (ba m x)).symm.trans
        (bridge_lower p _ (by rw [ba]; exact h _ _)).symm
    · exact fun _ _ => ⟨rfl,fun _ _ => rfl⟩
  have k : CommSq (a ≫ coord (bridge p)) Λ[d,i].ι p (b ≫ snd _ _ ≫ p) := by
    constructor
    ext m x
    exact (a.app m x).property.1.trans
      (congrArg (fun z => p.app m z.2) (ba m x))
  apply pairLift q k.lift k.fac_left
  intro m x
  refine ⟨ConcreteCategory.congr_hom (NatTrans.congr_app k.fac_right m) x,?_⟩
  intro l f hf
  let y := (Δ[d] : SSet.{u}).map f.op x
  have ly : Lower (clockOf (b.app _ y)) := by
    unfold y
    rw [NatTrans.naturality_apply]
    exact hf
  have hy : y ∈ (Λ[d,i] : (Δ[d] : SSet.{u}).Subcomplex).obj _ := by
    apply (mem_horn_iff_notMem_range y i).mpr
    refine ⟨Fin.last _,hi.ne',?_⟩
    rintro ⟨j,hj⟩
    apply h
    let t := clockOf (b.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)))
    have app (m) (x : (Δ[d] : SSet.{u}).obj m) (v : Index m.unop) :
        (clockOf (b.app _ x)).toOrderHom v =
          t.toOrderHom ((stdSimplex.objEquiv x).toOrderHom v) := by
      have e : (Δ[d] : SSet.{u}).map (stdSimplex.objEquiv x).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) = x := by
        rw [stdSimplex.map_apply,Equiv.apply_symm_apply,Category.comp_id]; exact Equiv.symm_apply_apply _ _
      have w := NatTrans.naturality_apply b (stdSimplex.objEquiv x).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
      rw [e] at w
      exact congrArg (fun z => (clockOf z).toOrderHom v) w
    have e := ly j
    rw [app] at e
    change (stdSimplex.objEquiv y).toOrderHom j = Fin.last d at hj
    rw [hj] at e
    intro m x v
    rw [app]
    exact le_antisymm ((t.toOrderHom.monotone (Fin.le_last _)).trans e.le) (Fin.zero_le _)
  let u : (Λ[d,i] : SSet).obj (op l) := ⟨y,hy⟩
  have w : k.lift.app _ y = (a.app _ u).val.2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app k.fac_left _) u
  have e := bridge_lower p (a.app _ u) (by rw [ba]; exact ly)
  rw [ba] at e
  have r := (w.trans e)
  unfold y at r
  rw [NatTrans.naturality_apply] at r
  exact r.trans (congrArg Prod.snd (NatTrans.naturality_apply b f.op x))

variable {p}
lemma input_graph {z : S.obj (op n)} {x : E.obj (op m)} :
    Input (graph p) z a x ↔ p.app _ x = S.map (SimplexCategory.const m n a).op z := Iff.rfl

lemma input_bridge {z : (I ⊗ E).obj (op n)} {x : E.obj (op m)} :
    Input (bridge p) z a x ↔ Input (graph p) (p.app _ z.2) a x ∧
    ((clockOf z).toOrderHom a = 0 → x = E.map (SimplexCategory.const m n a).op z.2) := by
  let f := SimplexCategory.const m n a
  constructor
  · intro h
    refine ⟨input_graph.mpr (h.1.trans (NatTrans.naturality_apply p f.op z.2)),fun e => ?_⟩
    exact bridge_lower p ⟨(_,x),h⟩ (fun _ => e)
  · rintro ⟨h,k⟩
    refine ⟨(input_graph.mp h).trans (NatTrans.naturality_apply p f.op z.2).symm,?_⟩
    intro l g r
    exact congrArg (E.map g.op) (k (r 0))

structure System (R : (D ⊗ E).Subcomplex) where
  data : ∀ {n} (z : D.obj (op n)), Full R z
  nat : ∀ {n l} (z : D.obj (op n)) (f : l ⟶ n) {m} {a : Index l} {s : Flag l m}
    (h : Root a s) x hx, (data (D.map f.op z)).get h trivial x hx =
      (data z).get (h.push f) trivial x (Above.face.mp hx)

variable {R : (D ⊗ E).Subcomplex} {P : D.Subcomplex}
structure Partial (R : (D ⊗ E).Subcomplex) (P : D.Subcomplex) where
  data : ∀ {n} (z : D.obj (op n)), z ∈ P.obj _ → Full R z
  nat : ∀ {n l} (z : D.obj (op n)) (w : z ∈ P.obj _) (f : l ⟶ n) {m} {a : Index l} {s : Flag l m}
    (h : Root a s) x hx, (data _ (P.map f.op w)).get h trivial x hx =
      (data z w).get (h.push f) trivial x (Above.face.mp hx)

def Partial.map (T : Partial R P) : (P : SSet) ⟶ total R where
  app _ := ↾fun z => ⟨_, T.data z.val z.property⟩
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro z
    apply piece_ext
    · rfl
    intro m a s h x hx _
    exact T.nat z.val z.property f.unop h x hx

lemma extend (T : Partial R P) (hp : Twisted.Filling.Lifts (project R) True) :
    ∃ U : System R, ∀ {n} (z : D.obj (op n)) (w : z ∈ P.obj _), U.data z = T.data z w := by
  have : HasLiftingProperty P.ι (forget R) := transportTrivial hp _ inferInstance
  let q : CommSq T.map P.ι (forget R) (𝟙 D) := ⟨rfl⟩
  have h {n} (z : D.obj (op n)) : ∃ V : Full R z, (⟨z,V⟩ : Piece R n) = q.lift.app _ z :=
    place _ (by have k := ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_right _) z; exact k)
  refine ⟨⟨fun z => (h z).choose,?_⟩,?_⟩
  · intro n l z f m a s g x hx
    have e : (⟨_,(h (D.map f.op z)).choose⟩ : Piece R l) = pull ⟨_,(h z).choose⟩ f := by
      rw [(h z).choose_spec,(h _).choose_spec]
      exact NatTrans.naturality_apply q.lift f.op z
    exact piece_get e g g x hx hx rfl rfl
  · intro n z w
    have e : (⟨_,(h z).choose⟩ : Piece R n) = ⟨z,T.data z w⟩ :=
      (h z).choose_spec.trans (ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_left _) ⟨z,w⟩)
    exact (Sigma.mk.inj e).2.eq

lemma systemExists (hp : Twisted.Filling.Lifts (project R) True) : Nonempty (System R) := by
  let T : Partial R ⊥ := { data := fun z h => (by cases h), nat := by intro n l z h; cases h }
  obtain ⟨U,_⟩ := extend T hp
  exact ⟨U⟩

def Flat (z : D.obj (op n)) : Prop :=
  ∀ {m : SimplexCategory} (f g : m ⟶ n), D.map f.op z = D.map g.op z

lemma Flat.pre {z : D.obj (op n)} (h : Flat z) (f : l ⟶ n) : Flat (D.map f.op z) := by
  intro m g k
  have e := h (g ≫ f) (k ≫ f)
  rw [op_comp,op_comp,D.map_comp,D.map_comp] at e
  exact e

lemma flat_const (x : Vertex D) (f : n ⟶ ⦋0⦌) : Flat (D.map f.op x) := by
  intro m g k
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← D.map_comp,← D.map_comp,
    ← op_comp,← op_comp,show g ≫ f = k ≫ f by subsingleton]

def flatComplex (D : SSet.{u}) : D.Subcomplex where
  obj i := {z | Flat (n := i.unop) z}
  map f := fun _ h => Flat.pre h f.unop

def flatSystem (p : E ⟶ S) : Partial (graph p) (flatComplex S) where
  data z hz := {
    get := fun _ _ x _ => x
    over := by
      intro m a s h v x hx
      exact (input_graph.mp hx).trans ((show Flat z from hz) _ _)
    nat := by intros; rfl
    unit := by intros; rfl
    comp := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e; exact e }
  nat := by intros; rfl

open MotMappingEnriched (lower lastLower last_spec)

variable (t₀ : n ⟶ ⦋1⦌)
lemma maxLower (h : Root a s) (e : t₀.toOrderHom a = 0) (i : Index m) :
    ∃ j, IsGreatest (lower t₀ (s i)) j := by
  classical
  let F := (lower t₀ (s i)).toFinset
  have u : F.Nonempty := ⟨a,Set.mem_toFinset.mpr ⟨h.mem i,e⟩⟩
  exact ⟨F.max' u, Set.mem_toFinset.mp (F.max'_mem u),
    fun j hj => F.le_max' j (Set.mem_toFinset.mpr hj)⟩

def lastZero (h : Root a s) (e : t₀.toOrderHom a = 0) : m ⟶ n :=
  Hom.mk ⟨fun i => (maxLower t₀ h e i).choose, fun i j w =>
    (maxLower t₀ h e j).choose_spec.2
      ⟨h.mono w (maxLower t₀ h e i).choose_spec.1.1,(maxLower t₀ h e i).choose_spec.1.2⟩⟩

lemma zero_spec (h : Root a s) (e : t₀.toOrderHom a = 0) (i) :
    IsGreatest (lower t₀ (s i)) ((lastZero t₀ h e).toOrderHom i) :=
  (maxLower t₀ h e i).choose_spec

lemma zero_pre (h : Root a s) (e : t₀.toOrderHom a = 0) (f : l ⟶ m) :
    lastZero t₀ (h.pre f) e = f ≫ lastZero t₀ h e := by
  ext i : 3
  exact (zero_spec _ _ _ _).unique (zero_spec t₀ h e _)

lemma zero_push (f : l ⟶ n) {a : Index l} {s : Flag l m}
    (h : Root a s) (e : (f ≫ t₀).toOrderHom a = 0) :
    lastZero t₀ (h.push f) e = lastZero (f ≫ t₀) h e ≫ f := by
  ext i : 3
  apply (zero_spec _ _ _ _).unique
  have v := zero_spec (f ≫ t₀) h e i
  refine ⟨⟨Set.mem_image_of_mem _ v.1.1,v.1.2⟩,?_⟩
  rintro _ ⟨⟨k,w,rfl⟩,u⟩
  exact f.toOrderHom.monotone (v.2 ⟨w,u⟩)

lemma zero_eq (h : Admissible a b s) (e : t₀.toOrderHom a = 0) :
    lastZero t₀ (rooted h) e = lastLower t₀ h e := by
  ext i : 3
  exact (zero_spec _ _ _ _).unique (last_spec t₀ h e i)

lemma zero_end (h : Admissible a b s) (e : t₀.toOrderHom a = 0) (k : t₀.toOrderHom b = 0) :
    lastZero t₀ (rooted h) e = SimplexCategory.const m n b := by
  ext i : 3
  exact (zero_spec _ _ _ _).unique ⟨⟨(h.2 i).2.1,k⟩,fun _ w => ((h.2 i).2.2 w.1).2⟩

variable {z : (I ⊗ E).obj (op n)}

def vertical (z : (I ⊗ E).obj (op n)) (h : Root a s) (x : E.obj (op m)) :=
  if e : (clockOf z).toOrderHom a = 0 then E.map (lastZero (clockOf z) h e).op z.2 else x

lemma vertical_nat (h : Root a s) (f : l ⟶ m) (x : E.obj (op m)) :
    vertical z (h.pre f) (E.map f.op x) = E.map f.op (vertical z h x) := by
  unfold vertical
  split
  · rw [zero_pre,op_comp,E.map_comp]; rfl
  · rfl

lemma vertical_push (f : l ⟶ n) {a : Index l} {s : Flag l m} (h : Root a s) x :
    vertical ((I ⊗ E).map f.op z) h x = vertical z (h.push f) x := by
  change (if e : (f ≫ clockOf z).toOrderHom a = 0 then
    E.map (lastZero (f ≫ clockOf z) h e).op (E.map f.op z.2) else x) =
    if e : (f ≫ clockOf z).toOrderHom a = 0 then E.map (lastZero (clockOf z) (h.push f) e).op z.2 else x
  split
  · rw [zero_push,op_comp,E.map_comp]; rfl
  · rfl

lemma vertical_over (hz : Flat (p.app _ z.2)) (h : Root a s) x (hx : Input (bridge p) z a x) :
    Above (bridge p) z (peak h) (vertical z h x) := by
  let t := clockOf z
  refine ⟨?_,?_⟩
  · change p.app _ _ = p.app _ (E.map (peak h).op z.2)
    rw [NatTrans.naturality_apply]
    unfold vertical
    split
    · rw [NatTrans.naturality_apply]
      exact hz _ _
    · exact (input_graph.mp (input_bridge.mp hx).1).trans (hz _ _)
  · intro l f k
    have low (i) : t.toOrderHom ((peak h).toOrderHom (f.toOrderHom i)) = 0 := k i
    have e : t.toOrderHom a = 0 :=
      le_antisymm ((t.toOrderHom.monotone (h.low _ _ (peak_spec h _).1)).trans
        (le_of_eq (low 0))) (Fin.zero_le _)
    have u : f ≫ lastZero t h e = f ≫ peak h := by
      ext i : 3
      exact (zero_spec t h e (f.toOrderHom i)).unique
        ⟨⟨(peak_spec h _).1,low i⟩,fun _ w => (peak_spec h _).2 w.1⟩
    change E.map f.op (vertical z h x) = E.map f.op (E.map (peak h).op z.2)
    unfold vertical
    rw [dite_eq_left e,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← E.map_comp,
      ← E.map_comp,← op_comp,← op_comp,u]

lemma vertical_comp (h : Admissible a b s) (g : Root b t) (d : Root a r)
    (w : ∀ i, r i = s i ∪ t i) x :
    vertical z d x = vertical z g (vertical z (rooted h) x) := by
  let q := clockOf z
  by_cases k : q.toOrderHom b = 0
  · have e : q.toOrderHom a = 0 :=
      le_antisymm ((q.toOrderHom.monotone ((h.2 0).2.2 (h.2 0).1).2).trans k.le) (Fin.zero_le _)
    have u : lastZero q d e = lastZero q g k := by
      ext i : 3
      apply (zero_spec q d e i).unique
      have y := zero_spec q g k i
      rw [w]
      refine ⟨⟨.inr y.1.1,y.1.2⟩,?_⟩
      rintro j ⟨v|v,l⟩
      · exact ((h.2 i).2.2 v).2.trans (y.2 ⟨g.mem i,k⟩)
      · exact y.2 ⟨v,l⟩
    unfold vertical
    rw [dite_eq_left e,dite_eq_left k,u]
  · unfold vertical
    rw [dite_eq_right k]
    split
    · next e =>
      have u : lastZero q d e = lastZero q (rooted h) e := by
        ext i : 3
        apply (zero_spec q d e i).unique
        have y := zero_spec q (rooted h) e i
        rw [w]
        refine ⟨⟨.inl y.1.1,y.1.2⟩,?_⟩
        rintro j ⟨v|v,l⟩
        · exact y.2 ⟨v,l⟩
        · exact False.elim (k (le_antisymm ((q.toOrderHom.monotone (g.low i j v)).trans l.le)
            (Fin.zero_le _)))
      rw [u]
    · rfl

def verticalRows (hz : Flat (p.app _ z.2)) : Full (bridge p) z where
  get h _ x _ := vertical z h x
  over h _ := vertical_over hz h
  nat h _ x _ _ f _ := vertical_nat h f x
  unit h _ x hx := by
    unfold vertical
    split
    · next e =>
      rw [zero_end _ h e e]
      exact ((input_bridge.mp hx).2 e).symm
    · rfl
  comp h g d w _ _ _ x _ y _ eq := by subst y; exact vertical_comp h g d w x

variable (U : System (graph p))
lemma top_above (u : Upper (clockOf z)) {f : m ⟶ n} {x : E.obj (op m)}
    (h : Above (graph p) (p.app _ z.2) f x) : Above (bridge p) z f x := by
  refine ⟨Eq.trans h (NatTrans.naturality_apply p f.op z.2).symm,?_⟩
  intro l g e
  have k : (clockOf z).toOrderHom (f.toOrderHom (g.toOrderHom 0)) = 0 := e 0
  rw [u] at k
  contradiction

def upperRows (u : Upper (clockOf z)) : Full (bridge p) z where
  get h _ x hx := (U.data (p.app _ z.2)).get h trivial x (input_bridge.mp hx).1
  over h _ x _ := top_above u ((U.data _).over h trivial x _)
  nat h _ x hx _ f _ := (U.data _).nat h trivial x (input_bridge.mp hx).1 f trivial
  unit h _ x hx := (U.data _).unit h trivial x (input_bridge.mp hx).1
  comp h g d w _ _ _ x hx y hy eq := (U.data _).comp h g d w trivial trivial trivial x
    (input_bridge.mp hx).1 y (input_bridge.mp hy).1 eq

def rim (p : E ⟶ S) : (I ⊗ E).Subcomplex where
  obj _ := {z | Upper (clockOf z) ∨ Flat (p.app _ z.2)}
  map f := by
    rintro z (h|h)
    · exact .inl (fun _ => h _)
    · right
      change Flat (p.app _ (E.map f z.2))
      rw [NatTrans.naturality_apply]
      exact h.pre f.unop

def onRim (w : z ∈ (rim p).obj _) : Full (bridge p) z := by
  classical
  exact if e : Upper (clockOf z) then upperRows U e else verticalRows (Or.resolve_left (b := Flat (p.app _ z.2)) w e)

lemma onRim_upper (w : z ∈ (rim p).obj _) (u : Upper (clockOf z)) :
    onRim U w = upperRows U u := by unfold onRim; rw [dite_eq_left u]

def Normal (U : System (graph p)) :=
  ∀ {n} (z : S.obj (op n)) (hz : Flat z), U.data z = (flatSystem p).data z hz

variable (norm : Normal U)
set_option maxHeartbeats 650000 in
include norm in
lemma onRim_flat (w : z ∈ (rim p).obj _) (e : Flat (p.app _ z.2)) (h : Root a s) x hx :
    (onRim U w).get h trivial x hx = vertical z h x := by
  by_cases k : Upper (clockOf z)
  · rw [onRim_upper U w k]
    change (U.data (p.app _ z.2)).get h trivial x _ = _
    rw [norm _ e,vertical,dite_eq_right (show (clockOf z).toOrderHom a ≠ 0 by rw [k]; decide)]
    rfl
  · unfold onRim
    rw [dite_eq_right k]
    rfl

lemma sys_nat {l} (z : S.obj (op n)) (f : l ⟶ n) (v : S.obj (op l))
    (e : v = S.map f.op z) {a : Index l} {s : Flag l m}
    (h : Root a s) x hx hx' :
    (U.data v).get h trivial x hx = (U.data z).get (h.push f) trivial x hx' := by
  subst v
  exact U.nat z f h x hx

set_option maxHeartbeats 650000 in
include norm in
def rimSystem : Partial (bridge p) (rim p) where

  data _ w := onRim U w
  nat z w f m a s h x hx := by
    rcases (show Upper (clockOf z) ∨ Flat (p.app _ z.2) from w) with u|e
    · rw [onRim_upper U _ u,onRim_upper U _ (show Upper (clockOf ((I ⊗ E).map f.op z))
        from fun _ => u _)]
      exact sys_nat U (p.app _ z.2) f _ (NatTrans.naturality_apply p f.op z.2) h x
        ((input_bridge (z := (I ⊗ E).map f.op z) (a := a) (p := p)).mp hx).1
        ((input_bridge (z := z) (a := f.toOrderHom a) (p := p)).mp ((Above.face (R := bridge p) (z := z) (f := f) (k := SimplexCategory.const m _ a) (x := x)).mp hx)).1
    · have e' : Flat (p.app _ (((I ⊗ E).map f.op z).2)) := by
        change Flat (p.app _ (E.map f.op z.2))
        rw [NatTrans.naturality_apply]
        exact e.pre f
      exact (onRim_flat U norm ((rim p).map f.op w) e' h x hx).trans ((vertical_push f h x).trans
        (onRim_flat U norm w e (h.push f) x ((Above.face (R := bridge p) (z := z) (f := f) (k := SimplexCategory.const m _ a) (x := x)).mp hx)).symm)

structure Coherence (p : E ⟶ S) where
  base : System (graph p)
  prism : System (bridge p)
  upper : ∀ {n} (z : (I ⊗ E).obj (op n)) (u : Upper (clockOf z)),
    prism.data z = upperRows base u
  fiber : ∀ {n} (z : (I ⊗ E).obj (op n)), Flat (p.app _ z.2) →
    ∀ {m} {a : Index n} {s : Flag n m} (h : Root a s) x hx,
    (prism.data z).get h trivial x hx = vertical z h x

theorem coherence (hp : Twisted.Filling.Lifts p True) : Nonempty (Coherence p) := by
  obtain ⟨V,norm⟩ := extend (flatSystem p) (graph_left p hp)
  obtain ⟨W,r⟩ := extend (rimSystem V norm) (bridge_left p hp)
  refine ⟨⟨V,W,?_,?_⟩⟩
  · intro n z u
    have w : z ∈ (rim p).obj _ := Or.inl u
    exact (r z w).trans (onRim_upper V w u)
  · intro n z e m a s h x hx
    have w : z ∈ (rim p).obj _ := Or.inr e
    rw [r z w]
    exact onRim_flat V norm w e h x hx

end GeoVolumeTwo.MotYoneda.Transport

/- Small Kan models of the fibers and the corresponding coherent diagrams. -/
namespace GeoVolumeTwo.MotYoneda.Transport
open GeoVolumeTwo.Mot MotMappingCore LongHom SSet SimplexCategory
variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}
open Realization (atIndex at_map)
variable {D E S : SSet.{u+1}} {R : (D ⊗ E).Subcomplex} {z : D.obj (op n)}

structure Code (E : SSet.{u+1}) where
  obj : Space.{u}
  view : ∀ {m : SimplexCategory}, obj.val.obj (op m) → E.obj (op m)
  inj : ∀ m, Function.Injective (view (m := m))
  nat : ∀ {m l : SimplexCategory} (f : l ⟶ m) (x : obj.val.obj (op m)),
    view (obj.val.map f.op x) = E.map f.op (view x)

def Fits (R : (D ⊗ E).Subcomplex) (z : D.obj (op n)) (a : Index n) (A : Code E) : Prop :=
  ∀ {m} (x : E.obj (op m)), Input R z a x ↔ ∃ t, A.view t = x

variable {A B C : Code E}
lemma Fits.input (h : Fits R z a A) (x : A.obj.val.obj (op m)) :
    Input R z a (A.view x) := (h _).mpr ⟨_,rfl⟩

variable (V : Full R z) (i : Fits R z a A) (j : Fits R z b B)
def send (h : Admissible a b s) (x : A.obj.val.obj (op m)) :=
  ((j _).mp (V.endOver h trivial _ (i.input x))).choose

lemma view_send (h : Admissible a b s) (x : A.obj.val.obj (op m)) :
    B.view (send V i j h x) = V.get (rooted h) trivial _ (i.input x) :=
  ((j _).mp (V.endOver h trivial _ (i.input x))).choose_spec

lemma send_nat (h : Admissible a b s) (f : l ⟶ m)
    (k : Admissible a b (s ∘ f.toOrderHom)) (x : A.obj.val.obj (op m)) :
    send V i j k (A.obj.val.map f.op x) = B.obj.val.map f.op (send V i j h x) := by
  apply B.inj
  rw [B.nat,view_send,view_send,← V.nat (rooted h) trivial _ (i.input x) f trivial]
  exact get_congr V _ _ _ _ _ _ _ _ rfl rfl (A.nat f x)

def action (h : Admissible a b s) : Family m A.obj.val B.obj.val where
  app _ := ↾fun x => send V i j (MotMappingExistence.Crossing.preFlag h (stdSimplex.objEquiv x.1)) x.2
  naturality := by
    intro u v f
    apply ConcreteCategory.hom_ext
    intro x
    exact send_nat V i j (MotMappingExistence.Crossing.preFlag h (stdSimplex.objEquiv x.1))
      f.unop (MotMappingExistence.Crossing.preFlag h (f.unop ≫ stdSimplex.objEquiv x.1)) x.2

def simplex (L : Index n → Code E) (ok : ∀ i, Fits R z i (L i)) : Spaces.{u}.obj (op n) where
  ob i := (L i).obj
  act i j _ _ h := action V (ok i) (ok j) h
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit a _ _ h _ x := by
    change send V (ok a) (ok a) h x = x
    apply (L a).inj
    rw [view_send]
    exact V.unit h trivial _ _
  comp a b c _ _ _ _ h g d w x := by
    change send V (ok a) (ok c) d x =
      send V (ok b) (ok c) g (send V (ok a) (ok b) h x)
    apply (L c).inj
    rw [view_send,view_send]
    exact V.comp h (rooted g) (rooted d) w trivial trivial trivial _ _ _ _
      (view_send V (ok a) (ok b) h x).symm

lemma send_eq {D' : SSet.{u+1}} {R' : (D' ⊗ E).Subcomplex} {z' : D'.obj (op l)}
    {a' b' : Index l} {s' : Flag l m} {A' B' : Code E} (V' : Full R' z')
    (i' : Fits R' z' a' A') (j' : Fits R' z' b' B')
    (h : Admissible a b s) (k : Admissible a' b' s')
    (ea : A = A') (eb : B = B')
    (w : ∀ x hx hx', V.get (rooted h) trivial x hx = V'.get (rooted k) trivial x hx') :
    HEq (send V i j h) (send V' i' j' k) := by
  subst A' B'
  apply heq_of_eq
  funext x
  apply B.inj
  rw [view_send,view_send]
  exact w _ _ _

structure Layout (R : (D ⊗ E).Subcomplex) where
  label : ∀ {n}, D.obj (op n) → Index n → Code E
  ok : ∀ {n} (z : D.obj (op n)) i, Fits R z i (label z i)
  nat : ∀ {n l} (z : D.obj (op n)) (f : l ⟶ n) i,
    label (D.map f.op z) i = label z (f.toOrderHom i)

def diagram (U : System R) (L : Layout R) : D ⟶ Spaces.{u} where
  app _ := ↾fun z => simplex (U.data z) (L.label z) (L.ok z)
  naturality := by
    intro n l f
    apply ConcreteCategory.hom_ext
    intro z
    apply row_ext
    · funext i
      exact congrArg Code.obj (L.nat z f.unop i)
    intro a b m s h
    exact send_eq (U.data _) (L.ok _ a) (L.ok _ b) (U.data z)
      (L.ok z _) (L.ok z _) h (admissible_image f.unop h)
      (L.nat z f.unop a) (L.nat z f.unop b) (fun x hx _ => U.nat z f.unop (rooted h) x hx)

open MotMappingExistence Pointwise
variable {p : E ⟶ S}
abbrev Fib (p : E ⟶ S) (x : Vertex S) :=
  fiberProduct p (SSet.const (X := 𝟙_ SSet) x)

lemma fibKan (hp : Twisted.Filling.Lifts p True) (x : Vertex S) : (Fib p x).KanComplex := by
  let b := SSet.const (X := 𝟙_ SSet) x
  have := unitKan.{u+1}
  have hin : InnerFibration (second p b) := by
    constructor
    rintro _ _ _ ⟨i,l,r⟩
    have := hp i (.inl trivial) r
    exact (fiberProductSquare p b).hasLiftingProperty _
  have : (Fib p x).Quasicategory := quasicategory_of_innerFibration (second p b)
  apply Twisted.kanOfLeftTwo
  rw [show toUnit (Fib p x) = second p b from SemiCartesianMonoidalCategory.toUnit_unique _ _]
  have := hp (0 : Fin 3) (.inl trivial) (by decide)
  exact (fiberProductSquare p b).hasLiftingProperty _

lemma smallFib (h : Small.{u} E.N) (p : E ⟶ S) (x : Vertex S) :
    FunctorToTypes.Small.{u} (Fib p x) := by
  intro m
  have := smallLevels h m
  apply small_of_injective (f := fun z : (Fib p x).obj m => z.val.1)
  exact fun _ _ w => Subtype.ext (Prod.ext w (Subsingleton.elim (α := PUnit) _ _))

structure Models (p : E ⟶ S) where
  obj : Vertex S → Space.{u}
  iso : ∀ x, SSet.uliftFunctor.{u+1,u}.obj (obj x).val ≅ Fib p x

def models (h : Small.{u} E.N) (hp : Twisted.Filling.Lifts p True) : Models p where
  obj x := by
    have := fibKan hp x
    exact ⟨_,kanOfLiftIso _ (shrinkIso (smallFib h p x))⟩
  iso x := shrinkIso (smallFib h p x)

variable (M : Models p)
def Models.code (x : Vertex S) : Code E where
  obj := M.obj x
  view t := ((M.iso x).hom.app _ ⟨t⟩).val.1
  inj := by
    intro m t u h
    refine congrArg ULift.down (((mono_iff_injective ((M.iso x).hom.app (op m))).mp inferInstance) (a₁ := ⟨t⟩) (a₂ := ⟨u⟩) ?_)
    exact Subtype.ext (Prod.ext h (Subsingleton.elim (α := PUnit) _ _))
  nat := by
    intro m l f t
    exact congrArg (fun z => z.val.1) (NatTrans.naturality_apply (M.iso x).hom f.op ⟨t⟩)

lemma Models.range (x : Vertex S) (v : E.obj (op m)) :
    p.app _ v = S.map (SimplexCategory.const m ⦋0⦌ 0).op x ↔ ∃ t, (M.code x).view t = v := by
  constructor
  · intro h
    let z : (Fib p x).obj (op m) := ⟨(v,PUnit.unit),h⟩
    exact ⟨((M.iso x).inv.app _ z).down,congrArg (fun a => a.val.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (M.iso x).inv_hom_id _) z)⟩
  · rintro ⟨t,rfl⟩
    exact ((M.iso x).hom.app (op m) ⟨t⟩).property

lemma at_const (q : D.obj (op n)) (i : Index n) (m : SimplexCategory) :
    D.map (SimplexCategory.const m ⦋0⦌ 0).op (atIndex q i) =
      D.map (SimplexCategory.const m n i).op q := by
  unfold atIndex
  rw [← ConcreteCategory.comp_apply,← D.map_comp,← op_comp]
  rfl

def Models.layout : Layout (graph p) where
  label z i := M.code (atIndex z i)
  ok z a := by
    intro m x
    rw [input_graph,← M.range,at_const]
  nat z f i := congrArg M.code (at_map z f i)

def one : Space.{u} := ⟨𝟙_ SSet, unitKan⟩

def pointCode (e : Vertex E) : Code E where
  obj := one
  view {m} _ := E.map (SimplexCategory.const m ⦋0⦌ 0).op e
  inj _ _ _ _ := Subsingleton.elim (α := PUnit) _ _
  nat := by
    intro m l f x
    rw [← ConcreteCategory.comp_apply,← E.map_comp,← op_comp]
    rfl

def Models.pick (i : Fin 2) (e : Vertex E) (x : Vertex S) : Code E :=
  if i = 0 then pointCode e else M.code x

def Models.track : Layout (bridge p) where
  label z i := M.pick ((clockOf z).toOrderHom i) (atIndex z.2 i) (atIndex (p.app _ z.2) i)
  ok z a := by
    intro m x
    rw [input_bridge,input_graph,Models.pick]
    by_cases h : (clockOf z).toOrderHom a = 0
    · rw [ite_eq_left h]
      constructor
      · intro w
        exact ⟨PUnit.unit,(at_const z.2 a m).trans (w.2 h).symm⟩
      · rintro ⟨t,rfl⟩
        have e := at_const z.2 a m
        exact ⟨(congrArg (p.app _) e).trans (NatTrans.naturality_apply p _ z.2),fun _ => e⟩
    · rw [ite_eq_right h]
      rw [← M.range,at_const]
      simp [h]
  nat := by
    intro n l z f i
    change M.pick _ (atIndex (E.map f.op z.2) i) (atIndex (p.app _ (E.map f.op z.2)) i) = _
    rw [NatTrans.naturality_apply,at_map,at_map]
    rfl

variable (W : Coherence p)
open Mot.MappingCore
def pt := spaceSimplex one ⦋0⦌

lemma start : atEnd 0 E ≫ diagram W.prism M.track = SSet.const pt := by
  ext m e
  apply row_ext
  · rfl
  intro a b l s h
  apply heq_of_eq
  funext x
  exact Subsingleton.elim (α := PUnit) _ _

lemma finish : atEnd 1 E ≫ diagram W.prism M.track = p ≫ diagram W.base M.layout := by
  ext m e
  let z := (atEnd 1 E).app m e
  apply row_ext
  · rfl
  intro a b l s h
  refine send_eq (W.prism.data z) (M.track.ok z a) (M.track.ok z b) (W.base.data (p.app m e))
    (M.layout.ok _ a) (M.layout.ok _ b) h h rfl rfl ?_
  intro x hx hx'
  rw [W.upper z (fun _ => rfl)]
  rfl

end GeoVolumeTwo.MotYoneda.Transport

/- Comparison on each strict fiber with the enriched mapping space comparison. -/
namespace GeoVolumeTwo.MotYoneda.Transport
open GeoVolumeTwo.Mot MotMappingCore LongHom SSet SimplexCategory
variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}
open MotMappingExistence.Crossing MotMappingEnriched MotMappingColimits
open Realization (atIndex)
variable {E S : SSet.{u+1}} {p : E ⟶ S} (M : Models p) (W : Coherence p) (x : Vertex S)

def codeIso : Fib p x ≅ lifted one (M.obj x) where
  hom := transpose (X := one) (Y := M.obj x) (fst _ _ ≫ (M.iso x).inv)
  inv := lift (𝟙 _) (SSet.const (show Vertex (up one.val) from ⟨PUnit.unit⟩)) ≫
    evaluate (𝟙 (lifted one (M.obj x))) ≫ (M.iso x).hom
  hom_inv_id := by
    ext m : 1
    apply ConcreteCategory.hom_ext
    intro q
    let g := fst (Fib p x) (up one.val) ≫ (M.iso x).inv
    let pair : (Fib p x ⊗ up one.val).obj m := (q,⟨PUnit.unit⟩)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (evaluate_transpose (X := one) (Y := M.obj x) g) m) pair
    exact (congrArg ((M.iso x).hom.app m) h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (M.iso x).inv_hom_id m) q)
  inv_hom_id := by
    apply evaluate_inj
    rw [evaluate,comp_whiskerRight,Category.assoc]
    change _ ≫ evaluate (transpose (X := one) (Y := M.obj x) _) = _
    rw [evaluate_transpose]
    ext m : 1
    apply ConcreteCategory.hom_ext
    intro q
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.iso x).hom_inv_id m)
      ((evaluate (𝟙 (lifted one (M.obj x)))).app m q)

lemma code_action (q : (Fib p x).obj (op n)) (k : m ⟶ n) :
    (M.code x).view (run ((stdSimplex.map k ▷ one.val) ≫
      family one (M.obj x) (((codeIso M x).hom.app _ q).down)) PUnit.unit) =
      E.map k.op q.val.1 := by
  let g := fst (Fib p x) (up one.val) ≫ (M.iso x).inv
  change (M.code x).view (run (_ ≫ family one (M.obj x)
    (Resolution.pack one (M.obj x) (slice (X := one) (Y := M.obj x) g q)).down) _) = _
  rw [Resolution.unpack]
  change (M.code x).view (((M.iso x).inv.app _ ((Fib p x).map (𝟙 m ≫ k).op q)).down) = _
  rw [Category.id_comp]
  exact congrArg (fun a => a.val.1) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (M.iso x).inv_hom_id _) ((Fib p x).map k.op q))

lemma edge_eq {i j : Fin 2} (h : i ≤ j) {A B : Code E} {v w : Vertex E}
    (e : A = M.pick i v x) (d : B = M.pick j w x)
    (f : A.obj.val.obj (op m) → B.obj.val.obj (op m))
    (g : Cross one (M.obj x) i j m)
    (hi : i ≠ 0 → ∀ t, B.view (f t) = A.view t)
    (hj : ∀ a b t, B.view (f t) = (M.code x).view (run (g a b) PUnit.unit)) :
    HEq f (run (select one (M.obj x) i j h g)) := by
  subst A B
  fin_cases i <;> fin_cases j
  · apply heq_of_eq
    funext t
    exact Subsingleton.elim (α := PUnit) _ _
  · apply heq_of_eq
    funext t
    exact (M.code x).inj _ (hj rfl rfl t)
  · contradiction
  · apply heq_of_eq
    funext t
    exact (M.code x).inj _ (hi (by decide) t)

lemma at_fiber (q : (Fib p x).obj (op n)) (i : Index n) :
    atIndex (p.app _ q.val.1) i = x := by
  have e : p.app _ q.val.1 = S.map (SimplexCategory.const n ⦋0⦌ 0).op x := q.property
  rw [e, Realization.at_map,Realization.at_zero]

lemma prism_eq :
    (I ◁ first p (SSet.const (X := 𝟙_ SSet) x)) ≫ diagram W.prism M.track =
      (I ◁ (codeIso M x).hom) ≫ prism one (M.obj x) := by
  ext n y
  let q : (Fib p x).obj n := y.2
  let z : (I ⊗ E).obj n := (y.1,q.val.1)
  let t := clockOf z
  have el (i : Index n.unop) :
      M.track.label z i = M.pick (t.toOrderHom i) (atIndex z.2 i) x :=
    congrArg (M.pick _ _) (at_fiber x q i)
  have flat : Flat (p.app _ z.2) := by
    have e : p.app _ z.2 = S.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x := q.property
    rw [e]
    exact @flat_const _ _ x (SimplexCategory.const n.unop ⦋0⦌ 0)
  apply row_ext
  · funext i
    change (M.track.label z i).obj = side one (M.obj x) (t.toOrderHom i)
    rw [el]
    generalize t.toOrderHom i = j
    fin_cases j <;> rfl
  intro a b m s h
  refine edge_eq M x (ordered t h) (el a) (el b)
    (send (W.prism.data z) (M.track.ok z a) (M.track.ok z b) h)
    (fun e _ => (stdSimplex.map (lastLower t h e) ▷ one.val) ≫
      family one (M.obj x) ((codeIso M x).hom.app _ q).down) ?_ ?_
  · intro e u
    rw [view_send]
    exact (W.fiber z flat (rooted h) _ _).trans (dite_eq_right e)
  · intro e _ u
    rw [view_send]
    refine Eq.trans ?_ (code_action M x q (lastLower t h e)).symm
    refine (W.fiber z flat (rooted h) _ _).trans ?_
    unfold vertical
    rw [dite_eq_left e, zero_eq]

open Mot.MappingUniversal
lemma classified (hp : Twisted.Filling.Lifts p True) (V : Models p) (U : Coherence p) :
    UnderConstruction.Classified p := by
  refine ⟨diagram U.base V.layout,pt,curry (diagram U.prism V.track),rfl,?_,?_,?_⟩
  · rw [← end_uncurry,uncurry_curry,start]
  · rw [← end_uncurry,uncurry_curry,finish]
  intro z
  have ez : (diagram U.base V.layout).app _ z = vertex (V.obj z) := by
    refine (vertex_eq _).trans ?_
    change vertex (V.obj (atIndex z 0)) = _
    rw [Realization.at_zero]
  rw [ez]
  refine ⟨(codeIso V z).hom ≫ reverse (vertex one) (vertex (V.obj z)),?_,?_⟩
  · erw [Category.assoc]
    change (codeIso V z).hom ≫ curry (prism one (V.obj z)) = _
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry]
    exact (prism_eq V U z).symm
  · have := fibKan hp z
    have := liftedKan one (V.obj z)
    have := liftedKan ((vertex one).ob 0) ((vertex (V.obj z)).ob 0)
    have := kan (vertex one) (vertex (V.obj z))
    apply (weakCancelPost _ _ (MotMappingCopowers.reverseWeak one (V.obj z))).mpr
    exact (MotKan.weakIso (codeIso V z).hom).mpr (MotKan.anodyneIso (codeIso V z).hom (anodyneExtensions.of_isIso (codeIso V z).hom))

end GeoVolumeTwo.MotYoneda.Transport

namespace GeoVolumeTwo.MotYoneda

theorem under : Mot.KernelInterface.Expected.under.{u} := by
  apply UnderConstruction.ofStraightening
  intro E S _ p _ h hp
  obtain ⟨U⟩ := Transport.coherence hp
  exact Transport.classified hp (Transport.models h hp) U

end GeoVolumeTwo.MotYoneda
