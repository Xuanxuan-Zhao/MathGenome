import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeFamilies
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotLocal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Based.Blocks
open GeoVolumeTwo.MotYonedaFree Transport GeoVolumeTwo.MotMappingCore Pointwise
namespace Duality
variable {A B C : SSet.{u+1}}
lemma levels_K (n : ℕ) : FunctorToTypes.Small.{u} (K.{u} n) := by
  let X := Listing (⟨n⟩ : PointedArity.{u+2})
  have : Small.{u} X := by
    apply small_of_injective.{u} (f := fun l : X =>
      (⟨l.count,l.route⟩ : Σ k : ℕ, Fin n → Option (Fin k)))
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl,rfl⟩ := Sigma.mk.inj h
    rfl
  intro m
  let I := Fin (m.unop.len + 1)
  let code := Σ a : I → X, ∀ i j : I, (i ⟶ j) → (a i ⟶ a j)
  have : Small.{u} code := by unfold code; infer_instance
  apply small_of_injective (f := fun d : I ⥤ X => (⟨d.obj,fun _ _ f => d.map f⟩ : code))
  rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩ h
  obtain ⟨rfl,e⟩ := Sigma.mk.inj h
  have r := eq_of_heq e
  have : @b = @d := by funext i j f; exact congrFun (congrFun (congrFun r i) j) f
  subst d; rfl

lemma mapsSmall (a : FunctorToTypes.Small.{u} A) (b : FunctorToTypes.Small.{u} B) :
    Small.{u} (A ⟶ B) := by
  have ha (m) := a m
  have hb (m) := b m
  apply small_of_injective (f := fun f : A ⟶ B => fun m x => f.app m x)
  intro f g h
  ext m x
  exact congrFun (congrFun h m) x

lemma basicLevels (n : ℕ) : FunctorToTypes.Small.{u} (Basic.{u} n : SSet).op := by
  intro m
  have := levels_K.{u} n m
  exact small_of_injective (β := (K.{u} n).obj m) Subtype.val_injective

lemma commaSmall (n : ℕ) (x : Vertex (Basic.{u} n : SSet).op) :
    Small.{u} (elements (opFunctor.map (toBasic n)) x).N := by
  let L := elements (opFunctor.map (toBasic n)) x
  have levels (m : SimplexCategoryᵒᵖ) : Small.{u} (L.obj m) := by
    let D := SSet.stdSimplex.{u+1}.obj m.unop
    have h : FunctorToTypes.Small.{u} (Δ[1] ⊗ D) := by
      intro l
      have hs (i : SimplexCategory) : Small.{u} ((SSet.stdSimplex.{u+1}.obj i).obj l) :=
        small_of_injective SSet.stdSimplex.objEquiv.injective
      change Small.{u} ((Δ[1] : SSet.{u+1}).obj l × D.obj l)
      exact @small_prod _ _ (hs _) (hs _)
    have hm : Small.{u} ((Mapping Δ[1] (Basic.{u} n : SSet).op).obj m) := by
      have ht := mapsSmall h (basicLevels n)
      exact small_of_injective (β := Δ[1] ⊗ D ⟶ (Basic n : SSet).op)
        (fun {a b} e => SSet.yonedaEquiv.symm.injective (uncurry_injective e))
        (f := fun a => uncurry (SSet.yonedaEquiv.symm a))
    have hs := levels_K.{u} n m
    have : Small.{u} ((smallObjects.{u} n : SSet).op.obj m) :=
      small_of_injective (β := (K.{u} n).obj m) Subtype.val_injective
    exact small_of_injective (β := (smallObjects.{u} n : SSet).op.obj m × (Mapping Δ[1] (Basic.{u} n : SSet).op).obj m)
      Subtype.val_injective
  apply small_of_injective (f := fun a : L.N => (⟨a.dim,a.simplex⟩ : Σ d : ℕ, L _⦋d⦌))
  intro a b h
  apply (SSet.N.ext_iff _ _).mpr
  exact congrArg (fun z : Σ d : ℕ, L _⦋d⦌ => ({dim := z.1, simplex := z.2} : L.S)) h

lemma opFull (n : ℕ) : Contraction.FullOnVertices (opFunctor.map (toBasic.{u} n)) := by
  intro T p hp
  have h (m) (z : T.obj m) : (p.app m z).val ∈ (smallObjects n).obj m := by
    intro i
    obtain ⟨a,ha⟩ := hp (T.map (SimplexCategory.rev.map i.unop).op z)
    rw [NatTrans.naturality_apply,op_map] at ha
    simp only [Quiver.Hom.unop_op,SimplexCategory.rev_map_rev_map,Quiver.Hom.op_unop] at ha
    have e : a.val = (K n).map i (p.app m z).val := congrArg Subtype.val ha
    rw [← e]
    exact onPart (P := fun x => x ∈ (star n).obj _) a
  refine ⟨{app := fun m => ↾fun z => ⟨(p.app m z).val,h m z⟩
           naturality := ?_},rfl⟩
  intro m l f
  ext z
  apply Subtype.ext
  have e := congrArg Subtype.val (NatTrans.naturality_apply p f z)
  exact e

lemma opFamilies (n : ℕ) [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C.op) :
    KanFamilies (opFunctor.map (toBasic n)) C.op := by
  have : (K.{u} n).Quasicategory := inferInstanceAs
    (nerve (Listing (⟨n⟩ : PointedArity.{u+2}))).Quasicategory
  have : (Basic.{u} n : SSet).Quasicategory := fullQuasi _
  have := quasiOp (Basic.{u} n : SSet)
  have := quasiOp C
  have : Mono (opFunctor.map (toBasic.{u} n)) :=
    inferInstanceAs (Mono (opEquivalence.functor.map (toBasic.{u} n)))
  exact Coherence.ofExtension _ (opFull n) (Coherence.Patch.extend _ (commaSmall n) hc)

variable {X Y Z X' Y' Z' : SSet.{u}}

/-- Levelwise bijections interchanging the two simplicial actions under order reversal.
This presentation allows both the walking edge and the boundaries to be self-dual. -/
structure Dual (X X' : SSet.{u}) where
  e : ∀ m, X.obj m ≃ X'.obj m
  nat : ∀ {m n} (f : m ⟶ n) (x : X.obj m),
    e n (X.map f x) = X'.map (SimplexCategory.rev.map f.unop).op (e m x)

namespace Dual
def symm (a : Dual X X') : Dual X' X where
  e m := (a.e m).symm
  nat := by
    intro m n f x
    apply (a.e n).injective
    rw [Equiv.apply_symm_apply,a.nat]
    simp

def opposite (X : SSet.{u}) : Dual X X.op where
  e _ := opObjEquiv.symm
  nat := by intros; simp [op_map]

def prod (a : Dual X X') (b : Dual Y Y') : Dual (X ⊗ Y) (X' ⊗ Y') where
  e m := (a.e m).prodCongr (b.e m)
  nat f x := Prod.ext (a.nat f x.1) (b.nat f x.2)

def send (a : Dual X X') (b : Dual Y Y') (p : X ⟶ Y) : X' ⟶ Y' where
  app m := ↾fun x => b.e m (p.app m ((a.e m).symm x))
  naturality := by
    intro m n f
    ext x
    change b.e n (p.app n (a.symm.e n (X'.map f x))) = Y'.map f (b.e m (p.app m (a.symm.e m x)))
    rw [a.symm.nat,NatTrans.naturality_apply,b.nat]
    simp [symm]

lemma send_apply (a : Dual X X') (b : Dual Y Y') (p : X ⟶ Y) (m) (x : X.obj m) :
    (a.send b p).app m (a.e m x) = b.e m (p.app m x) := by
  change b.e m (p.app m ((a.e m).symm _)) = _
  rw [Equiv.symm_apply_apply]

/-- Reverse both arguments and transpose the transported evaluation map. -/
def expMap (a : Dual X X') (b : Dual Y Y') :
    (Mapping X Y).op ⟶ Mapping X' Y' :=
  curry ((a.prod (opposite _)).send b (uncurry (𝟙 (Mapping X Y))))

abbrev ev (X Y : SSet.{u}) := uncurry (𝟙 (Mapping X Y))

lemma eval_comp (f : Z ⟶ Mapping X Y) (m) (x : X.obj m) (z : Z.obj m) :
    (ev X Y).app m (x,f.app m z) = (uncurry f).app m (x,z) := by
  have h := uncurry_natural_left f (𝟙 (Mapping X Y))
  rw [Category.comp_id] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h.symm m) ((x,z) : (X ⊗ Z).obj m)

def expAt (a : Dual X X') (b : Dual Y Y') (m) (t : (Mapping X Y).obj m) :=
  (a.expMap b).app m (opObjEquiv.symm t)

lemma expEval (a : Dual X X') (b : Dual Y Y') (m) (x : X.obj m) (t : (Mapping X Y).obj m) :
    (ev X' Y').app m (a.e m x,a.expAt b m t) = b.e m ((ev X Y).app m (x,t)) := by
  unfold expAt
  rw [eval_comp,expMap,uncurry_curry]
  exact send_apply (a.prod (opposite _)) b _ m (x,t)

lemma expNat (a : Dual X X') (b : Dual Y Y') {m n} (f : m ⟶ n) (t : (Mapping X Y).obj m) :
    a.expAt b n ((Mapping X Y).map f t) =
    (Mapping X' Y').map (SimplexCategory.rev.map f.unop).op (a.expAt b m t) := by
  unfold expAt
  exact (congrArg ((a.expMap b).app n) ((opposite _).nat f t)).trans (NatTrans.naturality_apply (a.expMap b) _ _)

def twice (a : Dual X X') (b : Dual Y Y') : Mapping X Y ⟶ Mapping X Y :=
    { app k := ↾fun z => a.symm.expAt b.symm k (a.expAt b k z)
      naturality := by
        intro l k f
        ext z
        change a.symm.expAt b.symm k (a.expAt b k ((Mapping X Y).map f z)) =
          (Mapping X Y).map f (a.symm.expAt b.symm l (a.expAt b l z))
        rw [expNat,expNat]
        simp }

lemma twiceEval (a : Dual X X') (b : Dual Y Y') (k) (x : X.obj k) (z : (Mapping X Y).obj k) :
    (ev X Y).app k (x,a.symm.expAt b.symm k (a.expAt b k z)) = (ev X Y).app k (x,z) := by
  have e := expEval a.symm b.symm k (a.e k x) (a.expAt b k z)
  rw [expEval a b] at e
  change (ev X Y).app k ((a.e k).symm (a.e k x),a.symm.expAt b.symm k (a.expAt b k z)) = (b.e k).symm (b.e k ((ev X Y).app k (x,z))) at e
  rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at e

lemma twiceId (a : Dual X X') (b : Dual Y Y') : twice a b = 𝟙 _ := by
  apply uncurry_injective
  ext k z
  exact (eval_comp (twice a b) k z.1 z.2).symm.trans (twiceEval a b k z.1 z.2)

lemma expInv (a : Dual X X') (b : Dual Y Y') (m) (t : (Mapping X Y).obj m) :
    a.symm.expAt b.symm m (a.expAt b m t) = t :=
  by
    have h := congrArg (fun p : Mapping X Y ⟶ Mapping X Y => p.app m t) (twiceId a b)
    unfold twice at h
    exact h

def exp (a : Dual X X') (b : Dual Y Y') : Dual (Mapping X Y) (Mapping X' Y') where
  e m := ⟨a.expAt b m,a.symm.expAt b.symm m,a.expInv b m,a.symm.expInv b.symm m⟩
  nat := a.expNat b

/-- The two functors correspond under the given dualities. -/
def Rel (a : Dual X X') (b : Dual Y Y') (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∀ m x, g.app m (a.e m x) = b.e m (f.app m x)

lemma Rel.comp {a : Dual X X'} {b : Dual Y Y'} {c : Dual Z Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {p : Y ⟶ Z} {q : Y' ⟶ Z'}
    (h : a.Rel b f g) (k : b.Rel c p q) : a.Rel c (f ≫ p) (g ≫ q) := by
  intro m x
  change q.app m (g.app m _) = c.e m (p.app m _)
  rw [h,k]
  rfl

lemma Rel.symm {a : Dual X X'} {b : Dual Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : a.Rel b f g) : a.symm.Rel b.symm g f := by
  intro m x
  obtain ⟨x,rfl⟩ := (a.e m).surjective x
  rw [h]
  simp [Dual.symm]

lemma relUncurry {a : Dual X X'} {b : Dual Y Y'} {c : Dual Z Z'}
    {f : Z ⟶ Mapping X Y} {g : Z' ⟶ Mapping X' Y'} :
    c.Rel (a.exp b) f g ↔ (a.prod c).Rel b (uncurry f) (uncurry g) := by
  constructor
  · intro h m z
    refine (eval_comp g m (a.e m z.1) (c.e m z.2)).symm.trans ?_
    rw [h]
    exact (a.expEval b m z.1 (f.app m z.2)).trans (congrArg (b.e m) (eval_comp f m z.1 z.2))
  · intro h
    have e : c.send (a.exp b) f = g := by
      apply uncurry_injective
      ext m z
      obtain ⟨z,rfl⟩ := ((a.prod c).e m).surjective z
      refine (eval_comp _ m (a.e m z.1) (c.e m z.2)).symm.trans ?_
      rw [send_apply]
      exact (a.expEval b m z.1 (f.app m z.2)).trans
        ((congrArg (b.e m) (eval_comp f m z.1 z.2)).trans (h m z).symm)
    rw [← e]
    exact send_apply _ _ _

def simplex (n : ℕ) : Dual (Δ[n] : SSet.{u}) Δ[n] where
  e _ := opObjEquiv.symm.trans stdSimplex.opObjEquiv
  nat f x := (congrArg ((stdSimplex.opIso _).hom.app _) ((opposite _).nat f x)).trans
    (NatTrans.naturality_apply _ _ _)

def unit : Dual (𝟙_ SSet.{u}) (𝟙_ SSet) where
  e _ := Equiv.refl _
  nat _ _ := rfl

lemma relConst (a : Dual X X') (b : Dual Y Y') (y : Vertex Y) :
    a.Rel b (SSet.const y) (SSet.const (b.e _ y)) := by
  intro m x
  change Y'.map (m.unop.const ⦋0⦌ 0).op _ = b.e _ (Y.map (m.unop.const ⦋0⦌ 0).op y)
  rw [b.nat]
  congr 2

lemma relEnd (a : Dual X X') (i : Fin 2) :
    ((simplex 1).exp a).Rel a (evalAt X 1 i) (evalAt X' 1 i.rev) := by
  intro m t
  have h : (simplex 1).e m ((atVertex 1 i).app m PUnit.unit) =
      (atVertex 1 i.rev).app m PUnit.unit := by
    apply stdSimplex.objEquiv.injective
    ext j
    rfl
  have e := expEval (simplex 1) a m ((atVertex 1 i).app m PUnit.unit) t
  rw [h] at e
  exact e

def path {a : Dual X X'} {b : Dual Y Y'} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (h : a.Rel b f f') (k : a.Rel b g g') : Dual (paths f g) (paths g' f') where
  e m := Equiv.subtypeEquiv ((a.e m).prodCongr (((simplex 1).exp b).e m)) (by
    intro z
    let d := ((simplex 1).exp b).e m
    change (f.app m z.1,g.app m z.1) =
      ((evalAt Y 1 0).app m z.2,(evalAt Y 1 1).app m z.2) ↔
      (g'.app m (a.e m z.1),f'.app m (a.e m z.1)) =
      ((evalAt Y' 1 0).app m (d z.2),(evalAt Y' 1 1).app m (d z.2))
    have s : (evalAt Y' 1 0).app m (d z.2) = _ := relEnd b 1 m z.2
    have t : (evalAt Y' 1 1).app m (d z.2) = _ := relEnd b 0 m z.2
    rw [h,k,s,t,Prod.mk.injEq,Prod.mk.injEq,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq,and_comm])
  nat f z := Subtype.ext (Prod.ext (a.nat f z.val.1) (((simplex 1).exp b).nat f z.val.2))

def between (a : Dual X X') (x y : Vertex X) :
    Dual (mappingSpace x y) (mappingSpace (a.e _ y) (a.e _ x)) :=
  path (relConst unit a x) (relConst unit a y)

def boundaryDual (n : ℕ) : Dual (∂Δ[n] : SSet.{u}) (∂Δ[n] : SSet) where
  e m := Equiv.subtypeEquiv ((simplex n).e m) (by
    intro x
    have h := congrArg (fun S : (Δ[n] : SSet.{u}).Subcomplex => x ∈ S.obj m) (op_boundary n)
    exact (Iff.of_eq h).symm)
  nat f z := Subtype.ext ((simplex n).nat f z.val)

lemma contract (a : Dual X X') (h : Contractible X) : Contractible X' := by
  intro n p
  obtain ⟨g,e⟩ := h n ((boundaryDual n).symm.send a.symm p)
  refine ⟨(simplex n).send a g,?_⟩
  ext m z
  obtain ⟨z,rfl⟩ := ((boundaryDual n).e m).surjective z
  refine (send_apply _ _ g m z.val).trans ?_
  have v := congrArg (fun q : (∂Δ[n] : SSet) ⟶ X => q.app m z) e
  change g.app m z.val = (a.e m).symm (p.app m ((boundaryDual n).e m z)) at v
  rw [v,Equiv.apply_symm_apply]
  rfl

lemma relFixed {a : Dual X X'} {b : Dual Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : a.Rel b f g) : b.Rel (a.exp b) (fixedDiagram f) (fixedDiagram g) := by
  have hn : unit.Rel (a.exp b) (name f) (name g) := by
    rw [relUncurry,name,name,uncurry_curry,uncurry_curry]
    exact Rel.comp (a := a.prod unit) (b := a) (fun _ _ => rfl) h
  exact Rel.comp (a := b) (b := unit) (fun _ _ => rfl) hn

lemma relDiag (a : Dual X X') (b : Dual Y Y') :
    b.Rel (a.exp b) (diagonal X Y) (diagonal X' Y') := by
  rw [relUncurry,diagonal,diagonal,uncurry_curry,uncurry_curry]
  intro m z
  rfl

def cone {a : Dual X X'} {b : Dual Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : a.Rel b f g) : Dual (cones f) (cocones g) :=
  path (relDiag a b) (relFixed h)

lemma limit_iff {a : Dual X X'} {b : Dual Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : a.Rel b f g) (c : Vertex (cones f)) :
    IsLimit f c ↔ IsColimit g ((cone h).e _ c) := by
  constructor
  · intro hc d
    obtain ⟨d,rfl⟩ := ((cone h).e _).surjective d
    exact ((cone h).between d c).contract (hc d)
  · intro hc d
    exact ((cone h).between d c).symm.contract (hc _)

open GeoVolumeTwo.MotYonedaFree.Transport

lemma relUnname (a : Dual X X') (b : Dual Y Y') (v : Vertex (Mapping X Y)) :
    a.Rel b (unname v) (unname ((a.exp b).e _ v)) :=
  Rel.comp (a := a) (b := a.prod unit) (f := (ρ_ _).inv) (g := (ρ_ _).inv)
    (fun _ _ => rfl) (relUncurry.mp (relConst unit (a.exp b) v))

lemma relLegs {a : Dual X X'} {b : Dual Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : a.Rel b f g) (c : Vertex (cones f)) :
    a.Rel ((simplex 1).exp b) (coneLegs f c) (legs g ((cone h).e _ c)) := by
  rw [relUncurry,coneLegs,legs]
  dsimp only
  rw [uncurry_curry,uncurry_curry]
  exact Rel.comp (a := (simplex 1).prod a) (b := a.prod (simplex 1))
    (fun _ _ => rfl) (relUncurry.mp (relUnname (simplex 1) (a.exp b) c.val.2))

lemma relPost (a : Dual X X') {b : Dual Y Y'} {c : Dual Z Z'}
    {p : Y ⟶ Z} {q : Y' ⟶ Z'} (h : b.Rel c p q) :
    (a.exp b).Rel (a.exp c) ((ihom X).map p) ((ihom X').map q) := by
  rw [relUncurry]
  have l (U : SSet.{u}) {V W : SSet.{u}} (r : V ⟶ W) :
      uncurry ((ihom U).map r) = ev U V ≫ r := by
    simpa only [Category.id_comp] using uncurry_natural_right (𝟙 (Mapping U V)) r
  rw [l,l]
  exact Rel.comp (fun m z => expEval a b m z.1 z.2) h

lemma Rel.eq_iff {a : Dual X X'} {b : Dual Y Y'}
    {f g : X ⟶ Y} {p q : X' ⟶ Y'} (h : a.Rel b f p) (k : a.Rel b g q) :
    f = g ↔ p = q := by
  constructor
  · rintro rfl
    ext m x
    obtain ⟨x,rfl⟩ := (a.e m).surjective x
    exact (h m x).trans (k m x).symm
  · rintro rfl
    ext m x
    exact (b.e m).injective ((h m x).symm.trans (k m x))

open GeoVolumeTwo.MotYonedaFree
/-- Reversal exchanges the two path comma objects. The dual cone has the
prescribed legs by transposition, so this also compares the strict leg equations. -/
lemma extension_iff {a : Dual X X'} {b : Dual Y Y'} {c : Dual Z Z'}
    {i : X ⟶ Y} {j : X' ⟶ Y'} {p : Y ⟶ Z} {q : Y' ⟶ Z'}
    (h : a.Rel b i j) (k : b.Rel c p q) :
    RightExtension i p ↔ PointwiseExtension j q := by
  unfold RightExtension PointwiseExtension
  rw [← Equiv.forall_congr_right (b.e (op ⦋0⦌))]
  apply forall_congr'
  intro x
  let d := path (relConst a b x) h
  have ho : d.Rel a (first _ _) (objects j (b.e _ x)) := fun _ _ => rfl
  have hl : d.Rel ((simplex 1).exp b) (second _ _) (arrows j (b.e _ x)) := fun _ _ => rfl
  have w := (ho.comp h).comp k
  rw [← Equiv.exists_congr_right ((cone w).e (op ⦋0⦌))]
  apply exists_congr
  intro z
  have he : z.val.1 = p.app _ x ↔ ((cone w).e _ z).val.1 = q.app _ (b.e _ x) := by
    rw [k]
    exact (c.e _).apply_eq_iff_eq.symm
  exact and_congr he (and_congr ((relLegs w z).eq_iff (hl.comp (relPost (simplex 1) k)))
    (limit_iff w z))

lemma relPre {a : Dual X X'} {b : Dual Y Y'} (c : Dual Z Z')
    {i : X ⟶ Y} {j : X' ⟶ Y'} (h : a.Rel b i j) :
    (b.exp c).Rel (a.exp c) ((pre i).app Z) ((pre j).app Z') := by
  rw [relUncurry]
  have l {U V : SSet.{u}} (r : U ⟶ V) (W : SSet.{u}) :
      uncurry ((pre r).app W) = (r ▷ Mapping V W) ≫ ev V W := by
    simpa only [Category.id_comp] using uncurry_pre_app W (𝟙 (Mapping V W)) r
  rw [l,l]
  exact Rel.comp (b := b.prod (b.exp c)) (fun m z => Prod.ext (h m z.1) rfl)
    (fun m z => expEval b c m z.1 z.2)

lemma relSend (a : Dual X X') (b : Dual Y Y') (f : X ⟶ Y) : a.Rel b f (a.send b f) :=
  send_apply _ _ _

lemma rightFamilies {a : Dual X X'} {b : Dual Y Y'} (c : Dual Z Z')
    {i : X ⟶ Y} {j : X' ⟶ Y'} (h : a.Rel b i j) (hf : KanFamilies j Z') :
    ∀ (n : ℕ) (p : (∂Δ[n] : SSet) ⟶ Mapping Y Z) (q : Δ[n] ⟶ Mapping X Z),
    (∀ t : Vertex (∂Δ[n] : SSet), RightExtension i (unname (p.app _ t))) →
    p ≫ (pre i).app Z = ∂Δ[n].ι ≫ q →
    ∃ r : Δ[n] ⟶ Mapping Y Z, ∂Δ[n].ι ≫ r = p ∧ r ≫ (pre i).app Z = q ∧
      ∀ t : Vertex Δ[n], RightExtension i (unname (r.app _ t)) := by
  intro n p q hp e
  have hb : (boundaryDual n).Rel (simplex n) ∂Δ[n].ι ∂Δ[n].ι := fun _ _ => rfl
  have m := relPre c h
  have u := relSend (boundaryDual n) (b.exp c) p
  have v := relSend (simplex n) (a.exp c) q
  obtain ⟨r,s,t,w⟩ := hf n _ _ (by
    intro x
    obtain ⟨x,rfl⟩ := ((boundaryDual n).e _).surjective x
    rw [u]
    exact (extension_iff h (relUnname b c _)).mp (hp x))
    (((u.comp m).eq_iff (hb.comp v)).mp e)
  have l := (relSend (simplex n).symm (b.exp c).symm r).symm
  change (simplex n).Rel (b.exp c) _ r at l
  refine ⟨_,((hb.comp l).eq_iff u).mpr s,((l.comp m).eq_iff v).mpr t,?_⟩
  intro x
  have z := w ((simplex n).e _ x)
  rw [l] at z
  exact (extension_iff h (relUnname b c _)).mpr z

lemma colimitsOpposite (X : SSet.{u}) (h : ∀ (J : SSet.{u}), Small.{v} J.N →
    ∀ f : J ⟶ X, ∃ c, IsLimit f c) : HasSmallColimits.{u,v} X.op := by
  intro J s f
  have w := (relSend (opposite J) (opposite X).symm f).symm
  obtain ⟨c,hc⟩ := h J.op (small_of_injective (N.opEquiv (X := J)).injective)
    ((opposite J).send (opposite X).symm f)
  exact ⟨_,(limit_iff w c).mp hc⟩
end Dual

/-- Restriction of right extensions along the full inclusion, with arbitrary
value at the empty listing. -/
theorem restriction (n : ℕ) [C.Quasicategory] (hc : ∀ (J : SSet.{u+1}), Small.{u} J.N →
    ∀ f : J ⟶ C, ∃ c, IsLimit f c) :
    Kan.Trivial ((fullPart (Mapping (Basic n : SSet) C)
      (fun v => RightExtension (toBasic n) (unname v))).ι ≫ (pre (toBasic n)).app C) := by
  have h : (Dual.opposite _).Rel (Dual.opposite _) (toBasic.{u} n)
      (opFunctor.map (toBasic n)) := fun _ _ => rfl
  have hf := Dual.rightFamilies (Dual.opposite C) h (opFamilies n (Dual.colimitsOpposite C hc))
  let P := fun v : Vertex (Mapping (Basic n : SSet) C) => RightExtension (toBasic n) (unname v)
  apply (GeoVolumeTwo.MotKan.boundary _).mp
  intro m
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨d,s,t,v⟩ := hf m (a ≫ (fullPart _ P).ι) b (fun x => onPart (a.app _ x))
    (by rw [Category.assoc]; exact w.w)
  refine ⟨⟨intoPart (P := P) d v,?_,t⟩⟩
  apply (cancel_mono (fullPart _ P).ι).mp
  exact s
end Duality

namespace Completion
open GeoVolumeTwo.MotMappingCore Pointwise Comparison GeoVolumeTwo.MotMappingPointwise
open MappingUniversal MappingUniversal.Square SSet.HomotopyCategory
variable {J C D : SSet.{u}}

def readFamily {n : ℕ} (v : J ⟶ Mapping Δ[n] C) : pt ⟶ Mapping Δ[n] (Mapping J C) :=
  name (SSet.yonedaEquiv.symm ((Pointwise.flip J C n).symm v))

lemma readFamily_eq {n : ℕ} (v : J ⟶ Mapping Δ[n] C) :
    readSimplex (readFamily v) = (Pointwise.flip J C n).symm v := by
  rw [readSimplex,readFamily,name,uncurry_curry,← Category.assoc,Iso.inv_hom_id,
    Category.id_comp,Equiv.apply_symm_apply]

lemma readInj {n : ℕ} {a b : pt ⟶ Mapping Δ[n] C}
    (h : readSimplex a = readSimplex b) : a = b :=
  uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

lemma readFaceFamily (v : J ⟶ Tri C) (i : Fin 3) :
    readFamily v ≫ edgeRestriction _ i = readFamily (v ≫ edgeRestriction _ i) :=
  readInj (by rw [← readFace,readFamily_eq,face_flip,readFamily_eq])

lemma readCone (f : J ⟶ C) (c : Vertex (cones f)) :
    readFamily (coneLegs f c) = SSet.const c.val.2 := by
  apply readInj
  rw [readFamily_eq,Equiv.symm_apply_eq,flip_def,readSimplex,Equiv.symm_apply_apply]
  rfl

lemma readConstant (a : C _⦋1⦌) :
    readFamily (J := J) (SSet.const (Named (SSet.yonedaEquiv.symm a))) =
      name (SSet.yonedaEquiv.symm a) ≫ act (diagonal J C) := by
  apply readInj
  rw [readFamily_eq,readSimplex,Equiv.symm_apply_eq,flip_def,Equiv.symm_apply_apply,
    act,uncurry_natural_right,name,uncurry_curry,← Category.assoc,← Category.assoc,
    Iso.inv_hom_id,Category.id_comp,diagonal,uncurry_natural_left,uncurry_curry,
    constName,name,← curry_natural_left]
  rfl

lemma constPt (p : pt ⟶ C) : p = SSet.const (p.app _ PUnit.unit) := by
  rw [← const_comp (X := pt) PUnit.unit p,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma nameSrc {x y : Vertex C} (e : Edge x y) :
    name (SSet.yonedaEquiv.symm e.edge) ≫ src C = SSet.const x := by
  rw [constPt (name _ ≫ _)]
  congr 1
  refine Eq.trans ?_ e.src_eq
  change (name _ ≫ evalAt C 1 0).app _ PUnit.unit = _
  rw [← end_uncurry,name,uncurry_curry]
  change C.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 0 (op ⦋0⦌))).op e.edge = _
  rw [show SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 0 (op ⦋0⦌)) = SimplexCategory.δ (1 : Fin 2) by decide]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A triangle factoring the legs through an edge gives an edge of cones
over that edge. The other half of the square is degenerate at the diagram. -/
lemma changeApex (f : J ⟶ C) (c : Vertex (cones f)) {y : Vertex C}
    (e : Edge c.val.1 y) (v : J ⟶ Tri C)
    (l : v ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm e.edge)))
    (m : v ≫ edgeRestriction C 1 = coneLegs f c) :
    ∃ (d : Vertex (cones f)) (p : pt ⟶ Arr (cones f)),
      p ≫ src _ = SSet.const c ∧ p ≫ tgt _ = SSet.const d ∧
      p ≫ act (first _ _) = name (SSet.yonedaEquiv.symm e.edge) := by
  let b := SSet.const (X := pt) c.val.2
  let a := name (SSet.yonedaEquiv.symm e.edge)
  obtain ⟨w,s,t⟩ := Square.glue (deg 1 b) (readFamily v)
    (by rw [degId 1 b 1 (.inl rfl),readFaceFamily,m,readCone])
  have u : w ≫ act (src _) = a ≫ act (diagonal J C) := by
    rw [← left,t,readFaceFamily,l,readConstant]
  have r : w ≫ act (tgt _) = a ≫ act (fixedDiagram f) := by
    rw [← right,s,fixedDiagram,← constName]
    refine degConst 1 b a _ 0 ?_ (.inr ⟨rfl,rfl⟩)
    exact (barEnds c pt).2.trans ((congrArg (SSet.const (X := pt) c.val.1 ≫ ·) (constName C f).symm).trans (comp_const _ _))
  obtain ⟨p,h,k⟩ := bundle a w u r
  refine ⟨(p ≫ tgt _).app _ PUnit.unit,p,?_,?_,h⟩
  · apply over_ext
    · change (p ≫ evalAt _ 1 0) ≫ first _ _ = _
      erw [← ev p (MappingUniversal.base (diagonal J C) (fixedDiagram f)) 0,h,const_comp]
      exact nameSrc e
    · change (p ≫ evalAt _ 1 0) ≫ second _ _ = _
      erw [← ev p (leg (diagonal J C) (fixedDiagram f)) 0,k,← show src _ = evalAt _ 1 0 from rfl,← bottom,s,degId 1 b 2 (.inr rfl),const_comp]
      rfl
  · exact constPt _

lemma retract [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cones f)) (hc : IsLimit f c)
    {y : Vertex C} (e : Edge c.val.1 y) (v : J ⟶ Tri C)
    (l : v ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm e.edge)))
    (m : v ≫ edgeRestriction C 1 = coneLegs f c) :
    ∃ r : mk y ⟶ mk c.val.1, homMk e ≫ r = 𝟙 _ := by
  have : (cones f).Quasicategory := pathsQuasi _ _
  obtain ⟨d,p,s,t,h⟩ := changeApex f c e v l m
  obtain ⟨q,_⟩ := obtainArrow (hc d)
  let b := q ≫ forgetEndpoints _ _
  let j : cones f ⟶ C := first _ _
  have w := compId (hc c) p b s t (mem q).1 (mem q).2
  have r := congrArg (mapHomotopyCategory j).map w
  rw [Functor.map_comp,CategoryTheory.Functor.map_id] at r
  have eq : j.app _ (edgeOf p s t).edge = e.edge := by
    change j.app _ (readSimplex p) = _
    rw [← readAct]
    change readSimplex (p ≫ act (first _ _)) = _
    rw [h,readSimplex,name,uncurry_curry,← Category.assoc,Iso.inv_hom_id,
      Category.id_comp,Equiv.apply_symm_apply]
  have hy : j.app _ d = y := by
    have k := ((edgeOf p s t).map j).tgt_eq
    change C.δ 0 (j.app _ (edgeOf p s t).edge) = _ at k
    rw [eq,e.tgt_eq] at k
    exact k.symm
  subst y
  have he : (edgeOf p s t).map j = e := by ext; exact eq
  rw [← he]
  exact ⟨_,r⟩

lemma coneEnds (f : J ⟶ C) (c : Vertex (cones f)) :
    coneLegs f c ≫ src C = SSet.const c.val.1 ∧ coneLegs f c ≫ tgt C = f := by
  have eq : (Pointwise.flip J C 1).symm (coneLegs f c) =
      readSimplex (SSet.const (X := pt) c.val.2) := by rw [← readCone,readFamily_eq]
  have h := (barEnds c pt)
  have s : SSet.const (X := pt) c.val.2 ≫ src _ =
      SSet.const ((diagonal J C).app _ c.val.1) :=
    h.1.trans (const_comp _ _)
  have t : SSet.const (X := pt) c.val.2 ≫ tgt _ = SSet.const (Named f) :=
    h.2.trans ((congrArg (SSet.const (X := pt) c.val.1 ≫ ·) (constName C f).symm).trans (comp_const _ _))
  have ff (a : J ⟶ C) : Pointwise.flip J C 0 (Named a) = a ≫ diagonal Δ[0] C := by
    rw [flip_def,yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,
      uncurry_curry,diagonal,← curry_natural_left]
    rfl
  have := diagZeroMono C
  have l := flip_ends (coneLegs f c) 1
  have r := flip_ends (coneLegs f c) 0
  erw [eq,readEnd _ _ 0 s,diagonalNamed,ff,← Category.assoc] at l
  erw [eq,readEnd _ _ 1 t,ff,← Category.assoc] at r
  exact ⟨(cancel_mono (diagonal Δ[0] C)).mp l.symm,(cancel_mono (diagonal Δ[0] C)).mp r.symm⟩

open GeoVolumeTwo.MotRelationsTransfer (extendTriangle Full inclusion_mono lift_family)
lemma splitUnit [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cones f)) (hc : IsLimit f c)
    {y : Vertex C} (e : Edge c.val.1 y)
    (he : ∀ j : Vertex J, Relations.Orthogonal e.edge (f.app _ j)) :
    ∃ r : mk y ⟶ mk c.val.1, homMk e ≫ r = 𝟙 _ := by
  obtain ⟨s,t⟩ := coneEnds f c
  obtain ⟨v,l,m,_⟩ := extendTriangle e.edge (Limits.initial.to J) (coneLegs f c)
    (by rw [e.src_eq]; exact s) (by rw [t]; exact he)
    (Limits.initial.to _) (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  exact retract f c hc e v l m

variable {i : D ⟶ C} {T : SSet.{u}}
lemma homMono [Mono i] (J : SSet.{u}) : Mono ((ihom J).map i) := by
  constructor
  intro T a b e
  apply uncurry_injective
  apply (cancel_mono i).mp
  rw [← uncurry_natural_right,← uncurry_natural_right,e]

lemma coneMono [Mono i] (f : J ⟶ D) : Mono (mapCone f i) := by
  have := homMono (i := i) J
  have := homMono (i := (ihom J).map i) Δ[1]
  constructor
  intro T a b e
  apply over_ext
  · apply (cancel_mono i).mp
    exact congrArg (· ≫ first _ _) e
  · apply (cancel_mono ((ihom Δ[1]).map ((ihom J).map i))).mp
    exact congrArg (· ≫ second _ _) e

lemma coneLift (hi : Full i) (f : J ⟶ D) (a : T ⟶ cones (f ≫ i)) (p : T ⟶ D)
    (e : p ≫ i = a ≫ first _ _) :
    ∃ b : T ⟶ cones f, b ≫ mapCone f i = a := by
  let v := a ≫ second _ _
  have s : v ≫ src _ = (p ≫ diagonal J D) ≫ (ihom J).map i := by
    rw [Category.assoc,← diagNat,← Category.assoc,e]
    exact (endsOf a).1
  have t : v ≫ tgt _ = (p ≫ fixedDiagram f) ≫ (ihom J).map i := by
    rw [Category.assoc,← fixedNat,← Category.assoc,e]
    exact (endsOf a).2
  obtain ⟨w,d,l,r⟩ := lift_family hi (Border.swap v)
    (uncurry (p ≫ diagonal J D)) (uncurry (p ≫ fixedDiagram f))
    (by rw [src,Border.swapEnd,s,uncurry_natural_right])
    (by rw [tgt,Border.swapEnd,t,uncurry_natural_right])
  obtain ⟨z,rfl⟩ := Border.swapSurj w
  have h := Border.swapInj (a := z ≫ act ((ihom J).map i)) (b := v)
    (by rw [Border.swapRight,d])
  exact ⟨pack p z (uncurry_injective ((Border.swapEnd z 0).symm.trans l))
    (uncurry_injective ((Border.swapEnd z 1).symm.trans r)),over_ext e h⟩

lemma coneFull (hi : Full i) (f : J ⟶ D) : Full (mapCone f i) := by
  have := inclusion_mono hi
  have := coneMono (i := i) f
  intro T a h
  obtain ⟨p,e,_⟩ := hi T (a ≫ first _ _) (by
    intro x
    obtain ⟨z,hz⟩ := h x
    exact ⟨z.val.1,congrArg (fun z => z.val.1) hz⟩)
  obtain ⟨b,w⟩ := coneLift hi f a p e
  exact ⟨b,w,fun z hz => (cancel_mono (mapCone f i)).mp (hz.trans w.symm)⟩

lemma liftVertex (hi : Full i) (f : J ⟶ D) (c : Vertex (cones (f ≫ i)))
    (x : Vertex D) (h : i.app _ x = c.val.1) :
    ∃ b : Vertex (cones f), (mapCone f i).app _ b = c := by
  obtain ⟨p,e⟩ := coneLift hi f (SSet.const (X := pt) c) (SSet.const x)
    (by erw [const_comp,const_comp,h]; rfl)
  exact ⟨p.app _ PUnit.unit,(congrArg (fun q : pt ⟶ cones (f ≫ i) => q.app _ PUnit.unit) e).trans
    (constVertex c _)⟩

/-- Full inclusions reflect terminality by lifting the entire filling family. -/
lemma reflectsTerminal {j : D ⟶ C} (h : Full j) (x : Vertex D)
    (ht : ∀ z, Contractible (mappingSpace z (j.app _ x))) :
    ∀ y, Contractible (mappingSpace y x) := by
  have := inclusion_mono h
  intro y n a
  let b := a ≫ forgetEndpoints _ _
  let u := restrictTo (b ≫ act j) (x := j.app _ y) (y := j.app _ x)
    (by rw [src,ev]; exact ((mem a).1 ▸ by rw [const_comp]))
    (by rw [tgt,ev]; exact ((mem a).2 ▸ by rw [const_comp]))
  obtain ⟨d,e⟩ := ht _ n u
  obtain ⟨g,w,s,t⟩ := lift_family h (d ≫ forgetEndpoints _ _) (SSet.const y) (SSet.const x)
    (by rw [const_comp]; exact (mem d).1) (by rw [const_comp]; exact (mem d).2)
  refine ⟨restrictTo g s t,mapExt ?_⟩
  change ∂Δ[n].ι ≫ g = b
  have := homMono (i := j) Δ[1]
  apply (cancel_mono (act j)).mp
  rw [Category.assoc,w,← Category.assoc,e]
  rfl

lemma limitOfFull (hi : Full i) (f : J ⟶ D) (c : Vertex (cones (f ≫ i)))
    (hc : IsLimit _ c) (x : Vertex D) (hx : i.app _ x = c.val.1) :
    ∃ d, IsLimit f d := by
  obtain ⟨b,rfl⟩ := liftVertex hi f c x hx
  exact ⟨b,reflectsTerminal (coneFull hi f) b hc⟩

lemma limitIso [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cones f)) (hc : IsLimit f c)
    {y : Vertex C} (e : Edge c.val.1 y)
    (he : ∀ j : Vertex J, Relations.Orthogonal e.edge (f.app _ j))
    (ht : Function.Injective (fun g : mk y ⟶ mk y => homMk e ≫ g)) :
    Nonempty (mk c.val.1 ≅ mk y) := by
  obtain ⟨r,h⟩ := splitUnit f c hc e he
  refine ⟨⟨homMk e,r,h,ht ?_⟩⟩
  change homMk e ≫ r ≫ homMk e = homMk e ≫ 𝟙 _
  rw [← Category.assoc,h,Category.id_comp,Category.comp_id]

open Motivic
lemma quasi {E : SSet.{u+1}} {G : Vertex E → Prop} (h : CompactGeneration.Conclusion E G) :
    E.Quasicategory := by
  obtain ⟨κ,hκ⟩ := h.1.1
  exact hκ.1

/-- A limit in the ambient category of a diagram of local objects has local apex.
The unit extends the legs and hence splits by terminality in the category of cones.
Orthogonality at the reflected apex makes the splitting two-sided. -/
lemma localLimits [C.Quasicategory] {S : Set (Relations.Arrow C)} {L : C ⟶ D}
    (hi : Relations.LocalImage S i) (hu : Relations.UnitProperty S L i)
    (hc : Diagram.HasLimits.{u,v} C) : Diagram.HasLimits.{u,v} D := by
  intro J sj f
  obtain ⟨c,hc⟩ := hc J sj (f ≫ i)
  obtain ⟨H,s,t,h⟩ := hu
  let e := MotRelations.Classes.unitEdge H s t c.val.1
  have hy := hi.1 (L.app _ c.val.1)
  have ho (z : Vertex C) (hz : Relations.Local S z) : Relations.Orthogonal e.edge z := by
    unfold e
    rw [MotRelations.Classes.unitEdge_eq]
    exact h _ z hz
  obtain ⟨u⟩ := limitIso (f ≫ i) c hc e (fun j => ho _ (hi.1 (f.app _ j)))
    (MotRelationsCells.Classes.tests_of_orthogonal e (ho _ hy)).1
  obtain ⟨x,hx⟩ := MotRelations.Reflection.local_lift hi (MotLocal.isoLocal u hy)
  exact limitOfFull (MotRelations.Classes.full_of_local hi) f c hc x hx

theorem motivicLimits {k : Type u} [Field k] (M : Model k) :
    Diagram.HasLimits.{u+1,u} (H M) := by
  have := quasi M.ambient
  have := quasi M.nis.generated
  have hs := MotLocal.siteSmall k
  have hp : Diagram.HasLimits.{u+1,u} (P k) :=
    (MotMapping.pointwise (B k).op (small_of_injective (N.opEquiv (X := B k)).injective)).1
  exact localLimits M.line.full M.line.unit (localLimits M.nis.full M.nis.unit hp)

end Completion

theorem products : Expected.products.{u} := by
  intro k inst M n
  have := Completion.quasi M.line.generated
  exact Duality.restriction n (Completion.motivicLimits M)

end GeoVolumeTwo.Mot.Based.Blocks
