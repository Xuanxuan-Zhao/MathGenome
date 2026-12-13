import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotationCube
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationSquares

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRotation
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Rotation
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.MotMappingCore
open MappingUniversal Border SSet Pointwise Pointwise.Comparison MappingUniversal.Square
open SSet.HomotopyCategory
variable {T A B C : SSet.{u}}

namespace Cube

lemma unitArrow (a b : T ⟶ Rotation.Arr pt) : a = b :=
  uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma localZero {z : Vertex C} (h : Rotation.Zero z) (x : Vertex C) :
    Local (toUnit C) x z := by
  intro K L a b s t _ _ _
  obtain ⟨d,e⟩ := extendContractible (h x).2 L (restrictTo a s t)
  refine ⟨_,(mem d).1,(mem d).2,?_,unitArrow _ _⟩
  rw [← Category.assoc,e]
  rfl

local instance [C.Quasicategory] : InnerFibration (toUnit C) :=
  (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
local instance : pt.{u}.Quasicategory := by
  have := Pointwise.unitKan.{u}
  infer_instance

lemma extendLeg [C.Quasicategory] {z : Vertex C} (h : Rotation.Zero z)
    (L : T.Subcomplex)
    (f : T ⟶ C) (a : (L : SSet) ⟶ Rotation.Arr C)
    (s : a ≫ atI 0 C = L.ι ≫ f)
    (t : ∀ x : Vertex (L : SSet), (a ≫ atI 1 C).app _ x = z) :
    ∃ b : T ⟶ Rotation.Arr C, b ≫ atI 0 C = f ∧ L.ι ≫ b = a := by
  obtain ⟨g,_,r,v⟩ := relativeLift (toUnit C) (toUnit T) L (a ≫ atI 1 C)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (fun _ => z) (fun _ => rfl)
    t (fun _ _ _ => localZero h z)
  obtain ⟨b,l,_,_,e⟩ := relArrowSub (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (fun x y => by rw [v]; exact localZero h _)
    L a s r.symm (unitArrow _ _)
  exact ⟨b,l,e⟩

/-- The nerve of the groupoid with two objects and one arrow per pair. -/
def I : SSet.{u} where
  obj m := Fin (m.unop.len+1) → ULift.{u} (Fin 2)
  map f := ↾fun x j => x (f.unop.toOrderHom j)
  map_id _ := rfl
  map_comp _ _ := rfl

def pole (i : Fin 2) : Vertex I.{u} := fun _ => ⟨i⟩

def step (i j : Fin 2) : Edge (pole.{u} i) (pole j) where
  edge := fun k => ⟨if k = 0 then i else j⟩
  src_eq := by funext k; fin_cases k; rfl
  tgt_eq := by funext k; fin_cases k; rfl

lemma back (i j : Fin 2) : homMk (step.{u} i j) ≫ homMk (step j i) = 𝟙 _ := by
  rw [← homMk_id]
  apply homMk_comp_homMk
  refine ⟨fun k => ⟨if k = 1 then j else i⟩,?_,?_,?_⟩ <;> funext k <;> fin_cases k <;> rfl

def endsI (T : SSet.{u}) : (T ⊗ I).Subcomplex where
  obj _ := {z | ∀ j k, z.2 j = z.2 k}
  map f := by intro z hz j k; exact hz (f.unop.toOrderHom j) (f.unop.toOrderHom k)

lemma covers (x : Vertex (T ⊗ I)) : x ∈ (endsI T).obj _ := by
  intro j k
  exact congrArg x.2 (show j = k from @Subsingleton.elim (Fin 1) _ j k)

def pairI (a b : T ⟶ A) : (endsI T : SSet) ⟶ A where
  app m := ↾fun z => if (z.val.2 0).down = 0 then a.app m z.val.1 else b.app m z.val.1
  naturality := by
    intro m n f
    ext z
    change (if (z.val.2 (f.unop.toOrderHom 0)).down = 0 then a.app _ (T.map f z.val.1)
      else b.app _ (T.map f z.val.1)) =
      A.map f (if (z.val.2 0).down = 0 then a.app _ z.val.1 else b.app _ z.val.1)
    rw [z.property _ 0]
    split <;> apply NatTrans.naturality_apply

lemma interpolate (a b : T ⟶ A) (w : T ⊗ I ⟶ A) (e : (endsI T).ι ≫ w = pairI a b) :
    NaturallyEquivalent a b := by
  let iso : mk (pole.{u} 0) ≅ mk (pole 1) :=
    ⟨homMk (step 0 1),homMk (step 1 0),back _ _,back _ _⟩
  have val (i : Fin 2) : (curry w).app _ (pole i) = Named (chooseEnd i a b) := by
    have h : SSet.const (X := pt) (pole i) ≫ curry w = name (chooseEnd i a b) := by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
      apply NatTrans.ext; funext m; ext z
      have q := ConcreteCategory.congr_hom (NatTrans.congr_app e m)
        (⟨(z.1,fun _ => ⟨i⟩),fun _ _ => rfl⟩ : (endsI T : SSet).obj m)
      fin_cases i <;> exact q
    rw [const_comp] at h
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex] at q
    exact q
  have l : (curry w).app _ (pole 0) = Named a := val 0
  have r : (curry w).app _ (pole 1) = Named b := val 1
  unfold NaturallyEquivalent
  rw [← l,← r]
  exact ⟨(mapHomotopyCategory (curry w)).mapIso iso⟩

lemma pairPostI (a b : T ⟶ A) (p : A ⟶ B) :
    pairI a b ≫ p = pairI (a ≫ p) (b ≫ p) := by
  apply NatTrans.ext; funext m; ext z
  change p.app _ (if (z.val.2 0).down = 0 then _ else _) =
    (if (z.val.2 0).down = 0 then _ else _)
  split <;> rfl

lemma pairSame (a : T ⟶ A) : pairI a a = (endsI T).ι ≫ fst _ _ ≫ a := by
  apply NatTrans.ext; funext m; ext z
  change (if (z.val.2 0).down = 0 then a.app _ z.val.1 else a.app _ z.val.1) = _
  split <;> rfl

def ZeroTip (z : Vertex C) (a : T ⟶ Rotation.Arr C) :=
  ∀ x : Vertex T, (a ≫ atI 1 C).app _ x = z

lemma pairLeg [C.Quasicategory] {z : Vertex C} (h : Rotation.Zero z)
    (a b : T ⟶ Rotation.Arr C) (f : T ⟶ C)
    (l : a ≫ atI 0 C = f) (r : b ≫ atI 0 C = f) (u : ZeroTip z a) (v : ZeroTip z b) :
    ∃ d : T ⊗ I ⟶ Rotation.Arr C, d ≫ atI 0 C = fst _ _ ≫ f ∧ (endsI T).ι ≫ d = pairI a b := by
  apply extendLeg h
  · rw [pairPostI,l,r,pairSame]
  · rw [pairPostI]
    intro x
    change (if (x.val.2 0).down = 0 then _ else _) = _
    split
    · exact u _
    · exact v _

/-- Compare suspension families over a common source. Each off-diagonal
family need only be zero on vertices. Extend its incoming leg across the
walking isomorphism and use relative pushout extension on the two legs. -/
lemma compare [C.Quasicategory] (hc : FiniteComplete C) {z : Vertex C} (h : Rotation.Zero z)
    (w v : T ⟶ SqC C) (e : w ≫ tipAt 0 C = v ≫ tipAt 0 C)
    (a : ZeroTip z (w ≫ atI 0 _)) (b : ZeroTip z (w ≫ side 0 C))
    (c : ZeroTip z (v ≫ atI 0 _)) (d : ZeroTip z (v ≫ side 0 C))
    (u : ∀ x : Vertex T, ExactAt 0 (w.app _ x))
    (t : ∀ x : Vertex T, ExactAt 0 (v.app _ x)) :
    NaturallyEquivalent (w ≫ tipAt 1 C) (v ≫ tipAt 1 C) := by
  obtain ⟨l,ls,le⟩ := pairLeg h _ _ (w ≫ tipAt 0 C) (Category.assoc _ _ _)
    ((Category.assoc _ _ _).trans e.symm) a c
  obtain ⟨r,rs,re⟩ := pairLeg h _ _ (w ≫ tipAt 0 C)
    ((meet 0 w).trans (Category.assoc _ _ _))
    ((meet 0 v).trans ((Category.assoc _ _ _).trans e.symm)) b d
  have hx (x : Vertex (endsI T : SSet)) : ExactAt 0 ((pairI w v).app _ x) := by
    change ExactAt 0 (if (x.val.2 0).down = 0 then _ else _)
    split
    · exact u _
    · exact t _
  obtain ⟨q,_,_,eq⟩ := cornerExtension hc 0 _ covers l r (ls.trans rs.symm) (pairI w v)
    (by rw [pairPostI,le]) (by rw [pairPostI,re]) (fun _ _ _ => hx _)
  exact interpolate _ _ (q ≫ tipAt 1 C) (by rw [← Category.assoc,eq,pairPostI])

def curryMap (T C : SSet.{u}) : Mapping (Δ[1] ⊗ T) C ⟶ Mapping T (Rotation.Arr C) :=
  curry (curry ((α_ _ _ _).inv ≫ uncurry (𝟙 _)))

lemma curryName (a : Δ[1] ⊗ T ⟶ C) :
    (curryMap T C).app _ (Named a) = Named (curry a) := by
  have e : name a ≫ curryMap T C = name (curry a) := by
    rw [curryMap,← curry_natural_left,name]
    apply congrArg curry
    rw [← curry_natural_left,← curry_natural_left,← Category.assoc,
      associator_inv_naturality_right,Category.assoc,← uncurry_natural_left,Category.comp_id,
      uncurry_curry,← Category.assoc]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

lemma flipStill (a : T ⟶ C) : simpOf (still a) = (Mapping T C).σ 0 (Named a) := by
  apply (Pointwise.flip T C 1).injective
  rw [simpOf,Equiv.apply_symm_apply,Pointwise.flip_def,← stdSimplex.σ_comp_yonedaEquiv_symm,
    yonedaEquiv_symm_zero,← comp_const (toUnit Δ[0]) (Named a),Named,← readConst (name a),uncurry_natural_left,uncurry_natural_left,
    name,uncurry_curry]
  rfl

lemma across (a : T ⟶ Rotation.Arr C) (h : Good (simpOf a)) :
    NaturallyEquivalent (a ≫ atI 0 _) (a ≫ atI 1 _) := by
  have e (i : Fin 2) : (Mapping T C).δ i (simpOf a) = Named (a ≫ atI i.rev _) := by
    have q := (endpoint_iff a (still (a ≫ atI i.rev _)) i 1).mpr (stillEnd _ _).symm
    change _ = (Mapping T C).δ 1 (simpOf (still _)) at q
    rw [flipStill] at q
    exact q.trans (δ_comp_σ_succ_apply 0 _)
  let f : Edge (Named (a ≫ atI 0 _)) (Named (a ≫ atI 1 _)) := ⟨simpOf a,e 1,e 0⟩
  have : IsIso (homMk f) := (good_iff f).mp h
  exact ⟨asIso (homMk f)⟩

lemma flatGood [C.Quasicategory] (w : T ⟶ SqC C)
    (s : ∀ i, ∃ x, w ≫ side i C = still x) : Good (simpOf w) := by
  apply detect
  intro j
  apply detect
  intro k
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  obtain ⟨x,h⟩ := s i
  change Good ((atI i C).app _ ((Mot.MappingCore.evaluate _ j).app _ (simpOf w)))
  rw [simpOf,eval_flip]
  change Good ((atI i C).app _ (readSimplex (SSet.const (w.app _ j))))
  rw [← readAct,← const_comp (X := pt) j w,Category.assoc,h,stillPre]
  have g : Good (simpOf (still x)) := by rw [flipStill]; exact goodConstant _ _
  have p := (good_map (Mot.MappingCore.evaluate C j) g)
  rw [simpOf,eval_flip,← const_comp (X := pt) j (still x),stillPre] at p
  exact p

/-- Deleting a degenerate factor in a triangle preserves the arrow
up to a coherent equivalence, by pointwise detection on the flat square. -/
lemma short [C.Quasicategory] (i : Fin 2) (t : T ⟶ Tri C)
    (x : T ⟶ C) (h : t ≫ face i.rev C = still x) :
    NaturallyEquivalent (t ≫ face i C) (t ≫ edgeRestriction C 1) := by
  obtain ⟨w,f⟩ := flatExists i t
  have s : ∀ j, ∃ y, w ≫ side j C = still y := by
    intro j
    by_cases e : j = i
    · subst j; exact ⟨_,f.sides.2.2⟩
    · have q : j = i.rev := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
      rw [q,← triSide,Fin.rev_rev,f.1]
      exact ⟨x,h⟩
  rw [← f.sides.1,← f.sides.2.1]
  have e := across w (flatGood w s)
  fin_cases i
  · exact e
  · exact sym e

structure SuspSq (z : Vertex C) (a : T ⟶ SqC C) : Prop where
  top : (a ≫ atI 0 _) ≫ atI 1 C = SSet.const z
  bot : (a ≫ atI 1 _) ≫ atI 0 C = SSet.const z
  exactSq : ∀ x : Vertex T, ExactAt 0 (a.app _ x)

lemma SuspSq.turn {z : Vertex C} {a : T ⟶ SqC C} (h : SuspSq z a) :
    SuspSq z (a ≫ squareTranspose C) := by
  constructor
  · rw [Category.assoc a,turnRow,side,ev]; exact h.bot
  · rw [Category.assoc a,turnRow,side,ev]; exact h.top
  · exact fun x => turnExact _ (h.exactSq x)

set_option maxHeartbeats 600000 in
lemma suspensionArrow [C.Quasicategory] (hc : FiniteComplete C) {z : Vertex C} (h : Rotation.Zero z)
    {S : C ⟶ C} (s : Suspension z S) (a : T ⟶ Rotation.Arr (SqC C))
    (l : SuspSq z (a ≫ atI 0 _)) (r : SuspSq z (a ≫ atI 1 _)) :
    NaturallyEquivalent (a ≫ act (tipAt 1 C)) ((a ≫ act (tipAt 0 C)) ≫ act S) := by
  obtain ⟨H,h₀,h₁,h₂,h₃,u⟩ := s
  let w := uncurry a
  let v := (w ≫ tipAt 0 C) ≫ H
  have hw (x : Vertex (Δ[1] ⊗ T)) : ∃ i : Fin 2, w.app _ x = (a ≫ atI i _).app _ x.2 := by
    obtain ⟨j,t⟩ := x
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    refine ⟨i,?_⟩
    rw [atI,← end_uncurry]
    rfl
  have p (i : Fin 2) : SuspSq z (a ≫ atI i _) := by fin_cases i; exact l; exact r
  have zero (i : Fin 2) (x : Vertex (Δ[1] ⊗ T)) :
      ((w ≫ atI i _) ≫ atI i.rev C).app _ x = z := by
    obtain ⟨j,e⟩ := hw x
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.comp_app,ConcreteCategory.comp_apply,e]
    have q : ((a ≫ atI j _) ≫ atI i _) ≫ atI i.rev C = SSet.const z := by
      fin_cases i
      · exact (p j).top
      · exact (p j).bot
    have qx := ConcreteCategory.congr_hom (NatTrans.congr_app q (Opposite.op ⦋0⦌)) x.2
    rw [constVertex] at qx
    exact qx
  have eq : NaturallyEquivalent (w ≫ tipAt 1 C) (v ≫ tipAt 1 C) := by
    apply compare hc h
    · unfold v
      rw [Category.assoc,show H ≫ tipAt 0 C = 𝟙 _ from h₀,Category.comp_id]
    · exact zero 0
    · unfold ZeroTip
      rw [side,ev]; exact zero 1
    · unfold ZeroTip v
      rw [Category.assoc,Category.assoc,show H ≫ atI 0 _ ≫ atI 1 C = _ from h₁,comp_const]
      exact fun _ => constVertex _ _
    · unfold ZeroTip v
      rw [side,ev,Category.assoc,Category.assoc,show H ≫ atI 1 _ ≫ atI 0 C = _ from h₂,comp_const]
      exact fun _ => constVertex _ _
    · intro x
      obtain ⟨j,e⟩ := hw x
      rw [e]; exact (p j).exactSq _
    · exact fun _ => u _
  unfold v at eq
  rw [Category.assoc,show H ≫ tipAt 1 C = S from h₃] at eq
  have d := transport (curryMap _ _) (curryName _) (curryName _) eq
  unfold w at d
  rw [curry_natural_right,curry_natural_right,curry_natural_right,curry_uncurry] at d
  exact d

/-- Compose the two cubes through their common face. The first cube
is stationary at the pushout vertex and the second at the source vertex. -/
lemma grid [C.Quasicategory] (hc : FiniteComplete C) {z : Vertex C} (h : Rotation.Zero z)
    {S : C ⟶ C} (s : Suspension z S) (a b : T ⟶ Rotation.Arr (SqC C))
    (e : a ≫ atI 1 _ = b ≫ atI 0 _)
    (l : SuspSq z (a ≫ atI 0 _)) (r : SuspSq z (b ≫ atI 1 _))
    (x y : T ⟶ C) (p : a ≫ act (tipAt 1 C) = still x)
    (q : b ≫ act (tipAt 0 C) = still y) :
    NaturallyEquivalent (b ≫ act (tipAt 1 C)) ((a ≫ act (tipAt 0 C)) ≫ act S) := by
  obtain ⟨t,m,n⟩ := Pointwise.Comparison.compose a b e
  let d := t ≫ edgeRestriction _ 1
  have f : d ≫ atI 0 _ = a ≫ atI 0 _ := (faceEnds t).1.trans (by rw [m])
  have g : d ≫ atI 1 _ = b ≫ atI 1 _ := (faceEnds t).2.1.trans (by rw [n])
  have k := suspensionArrow hc h s d (by rw [f]; exact l) (by rw [g]; exact r)
  have u := short 1 (t ≫ mapTri (tipAt 1 C)) x (by
    change _ ≫ edgeRestriction _ 2 = _
    rw [edgeMap,m,p])
  have v := short 0 (t ≫ mapTri (tipAt 0 C)) y (by
    change _ ≫ edgeRestriction _ 0 = _
    rw [edgeMap,n,q])
  change NaturallyEquivalent (_ ≫ edgeRestriction _ 0) _ at u
  change NaturallyEquivalent (_ ≫ edgeRestriction _ 2) _ at v
  rw [edgeMap,edgeMap,n] at u
  rw [edgeMap,edgeMap,m] at v
  exact join u (join k (postcompose (sym v) _))

lemma tipArrow (a : T ⟶ Rotation.Arr (SqC C)) (i : Fin 2) :
    a ≫ act (tipAt i C) = (a ≫ side i _) ≫ side i C := by
  rw [side,side,act,act,act,tipAt,Functor.map_comp,Category.assoc]

lemma tipTurn (a : T ⟶ Rotation.Arr (SqC C)) (i : Fin 2) :
    (a ≫ act (squareTranspose C)) ≫ act (tipAt i C) = a ≫ act (tipAt i C) := by
  have m : squareTranspose C ≫ tipAt i C = tipAt i C := by
    rw [tipAt,← Category.assoc,turnRow]
    exact evaluateMap _ _
  rw [Category.assoc,act,act,← Functor.map_comp,m]

lemma cross (a : T ⟶ Rotation.Arr (SqC C)) (i j : Fin 2) :
    (a ≫ atI j _) ≫ atI i _ = (a ≫ side i _) ≫ atI j _ := (ev a _ _).symm

end Cube
open Cube

/-- Third cofiber rotation, as in Groth–Ponto–Shulman, Lemma 5.13.
Transposing the first cube makes its middle face agree with the second
and accounts for the interchange of zero endpoints. -/
theorem rotationCube {C : SSet.{u}} [C.Quasicategory] (hc : FiniteComplete C)
    (z : Vertex C) (h : Rotation.Zero z) (S : C ⟶ C) (s : Suspension z S)
    (_ : CategoricalEquivalence S) (R : Rotation.Arr C ⟶ Rotation.Arr C)
    (r : CofiberRotation z R) :
    NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S) := by
  obtain ⟨H,l,m,n,k⟩ := r
  change H ≫ atI 0 _ = 𝟙 _ at l
  change H ≫ atI 1 _ ≫ atI 0 C = SSet.const z at m
  change H ≫ side 1 C = R at n
  let B := R ≫ H
  let D := R ≫ B
  have bz : (B ≫ atI 1 _) ≫ atI 0 C = SSet.const z := by
    unfold B; rw [Category.assoc,Category.assoc,m,comp_const]
  have dz : (D ≫ atI 1 _) ≫ atI 0 C = SSet.const z := by
    unfold D; rw [Category.assoc,Category.assoc,← Category.assoc B,bz,comp_const]
  have bt : B ≫ atI 0 _ = R := by unfold B; rw [Category.assoc,l,Category.comp_id]
  have br : B ≫ side 1 C = R ≫ R := by unfold B; rw [Category.assoc,n]
  have be : ∀ x : Vertex (Rotation.Arr C), ExactAt 0 (B.app _ x) := fun _ => k _
  obtain ⟨a,ar,a₀,a₁,ha,_⟩ := triangleCube hc (H ≫ squareTranspose C) B
    (by rw [Category.assoc,turnRow,n,bt]) (fun x => turnExact _ (k x)) be
  obtain ⟨_,_,_,_,_,b,bl,b₀,b₁,hb⟩ := triangleCube hc (B ≫ squareTranspose C) D
    (by rw [Category.assoc,turnRow,br]; unfold D; rw [Category.assoc,bt])
    (fun x => turnExact _ (be x)) (fun _ => be _)
  have u : SuspSq z (a ≫ atI 0 _) := by
    refine ⟨?_,?_,ha⟩
    · rw [cross,a₀,Category.assoc H,turnRow,side,ev,Category.assoc,m]
    · rw [cross,a₁,stillEnd]; exact bz
  have v : SuspSq z (b ≫ atI 1 _) := by
    refine ⟨?_,?_,hb⟩
    · rw [cross,b₀,stillEnd,Category.assoc B,turnRow,side,ev]; exact bz
    · rw [cross,b₁]; exact dz
  have result := grid hc h s (a ≫ act (squareTranspose C)) b
    (by rw [ev,ar,bl]) (by rw [ev]; exact u.turn) v
    ((B ≫ atI 1 _) ≫ atI 1 C) (((B ≫ squareTranspose C) ≫ atI 0 _) ≫ atI 0 C)
    (by rw [tipTurn,tipArrow,a₁,side,stillPost])
    (by rw [tipArrow,b₀,side,stillPost])
  rw [tipTurn,tipArrow,tipArrow,a₀,b₁,Category.assoc H,turnSide,l,Category.id_comp] at result
  unfold D at result
  rw [Category.assoc,br] at result
  exact result

end GeoVolumeTwo.MotRotation
