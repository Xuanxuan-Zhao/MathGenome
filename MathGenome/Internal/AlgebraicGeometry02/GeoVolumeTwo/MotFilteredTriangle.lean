import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTriangle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFilteredTriangle
open GeoVolumeTwo.Mot Mot.FilteredTriangle MotMappingExistence.Crossing SSet
variable {K : SSet.{u+1}} {A : K ⟶ Spaces.{u}} {X Y : Vertex Spaces.{u}}

lemma decode_same {B : SSet.{u}} (H : Leg A X) (p : Obj X ⟶ B)
    (G : Leg A Y) (q : Obj Y ⟶ B) :
    SameAfter H p G q ↔
    ∀ {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
      (d : Admissible a b s) i j x,
      p.app _ ((decode H).send z d i j x) = q.app _ ((decode G).send z d i j x) := by
  constructor
  · intro e n z a b m s d i j x
    obtain ⟨f,g,h,k,l⟩ := e z d i j
    have u : f = (decode H).send z d i j :=
      eq_of_heq (h.trans (readCross_heq z H d i j).symm)
    have v : g = (decode G).send z d i j :=
      eq_of_heq (k.trans (readCross_heq z G d i j).symm)
    subst f g
    exact l x
  · intro e n z a b m s d i j
    exact ⟨_,_,readCross_heq z H d i j,readCross_heq z G d i j,e z d i j⟩

lemma decode_post {H : Leg A X} {p : Obj X ⟶ Obj Y} {G : Leg A Y}
    (e : Post H p G) {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
    (d : Admissible a b s) i j x :
    p.app _ ((decode H).send z d i j x) = (decode G).send z d i j x :=
  (decode_same H p G (𝟙 _)).mp e z d i j x

open GeoVolumeTwo.MotMappingColimits
open HomotopicalAlgebra

open MotMappingCore.LongHom
open Limit.Decoration (face)
open Rows

/-- A Kan fibration of targets induces an inner fibration on the simplicial sets of decorated rows. -/
lemma rowsInner {U V : SSet.{u+1}} (p : U ⟶ V) [Fibration p] :
    InnerFibration (Rows.project p) := by
  rw [innerFibration_iff]
  intro _ _ _ h
  obtain @⟨n,k,lo,hi⟩ := h
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨⟨Z,R⟩,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have read (f : ⦋n+2⦌ ⟶ ⦋n+2⦌) (l : Missing k f) :
      (Rows.project p).app _ (a.app _ (inHorn f l)) = (⟨_,res f R⟩ : Decor V _) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w.w _) (inHorn f l)
  have existsFace (f : ⦋n+2⦌ ⟶ ⦋n+2⦌) (l : Missing k f) :
      ∃ r : Full (face Z f) U, (⟨_,r⟩ : Decor U _) = a.app _ (inHorn f l) :=
    place _ (congrArg (fun t : Decor V _ => t.1) (read f l))
  choose r hr using existsFace
  let D : Patch k Z U := ⟨a,r,hr⟩
  have agr : Patch.Agrees R (push p D.partialRows) := by
    apply D.agrees
    intro f l
    have e := read f l
    rw [← hr] at e
    exact eq_of_heq (Sigma.mk.inj e).2
  obtain ⟨S,hs,hp⟩ := inner_complete lo hi D.partialRows R agr
  refine ⟨⟨_,D.recover S hs,?_⟩⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  exact congrArg (Sigma.mk Z) hp

lemma relative {L U V : SSet.{u+1}} (j : L ⟶ K) [Mono j] (p : U ⟶ V) [Fibration p]
    (a : L ⊗ Δ[2] ⟶ total U) (b : K ⊗ (Λ[2,1] : SSet) ⟶ total U)
    (c : K ⊗ Δ[2] ⟶ total V)
    (e : L ◁ Λ[2,1].ι ≫ a = (j ▷ _) ≫ b)
    (ha : a ≫ Rows.project p = (j ▷ _) ≫ c)
    (hb : b ≫ Rows.project p = K ◁ Λ[2,1].ι ≫ c) :
    ∃ d : K ⊗ Δ[2] ⟶ total U, (j ▷ _) ≫ d = a ∧
      K ◁ Λ[2,1].ι ≫ d = b ∧ d ≫ Rows.project p = c := by
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j Λ[2,1].ι
  have h := innerAnodyneExtensions_pushoutObjObjι t
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))
  have := rowsInner p
  have : HasLiftingProperty t.ι (Rows.project p) := h _ (mem_innerFibrations _)
  have w : CommSq (t.isPushout.desc _ _ e.symm) t.ι (Rows.project p) c := by
    constructor
    apply t.isPushout.hom_ext
    · rw [t.isPushout.inl_desc_assoc,t.inl_ι_assoc]; exact hb
    · rw [t.isPushout.inr_desc_assoc,t.inr_ι_assoc]; exact ha
  refine ⟨w.lift,?_,?_,w.fac_right⟩
  · change ((curriedTensor SSet).map j).app _ ≫ _ = _
    rw [← t.inr_ι,Category.assoc,w.fac_left,t.isPushout.inr_desc]
  · change ((curriedTensor SSet).obj K).map _ ≫ _ = _
    rw [← t.inl_ι,Category.assoc,w.fac_left,t.isPushout.inl_desc]


lemma upFib {B C : SSet.{u}} (p : B ⟶ C) [Fibration p] :
    Fibration (SSet.uliftFunctor.{u+1,u}.map p) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a b} w => ?_⟩
  let l : (horn _ i : SSet.{u}) ⟶ B :=
    { app m := ↾fun z => (a.app m ⟨⟨z.val.down⟩,z.property⟩).down
      naturality := by
        intro m k f
        ext z
        exact congrArg ULift.down (NatTrans.naturality_apply a f ⟨⟨z.val.down⟩,z.property⟩) }
  let r : Δ[_] ⟶ C :=
    { app m := ↾fun z => (b.app m ⟨z.down⟩).down
      naturality := by
        intro m k f
        ext z
        exact congrArg ULift.down (NatTrans.naturality_apply b f ⟨z.down⟩) }
  have sq : CommSq l Λ[_,i].ι p r := by
    constructor
    ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app w.w m)
      ⟨⟨z.val.down⟩,z.property⟩)
  have hl : HasLiftingProperty Λ[_,i].ι p := anodyneExtensions.horn_ι i _
    ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  let d : Δ[_] ⟶ up B :=
    { app m := ↾fun z => ⟨sq.lift.app m ⟨z.down⟩⟩
      naturality := by
        intro m k f
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply sq.lift f ⟨z.down⟩) }
  refine ⟨⟨d,?_,?_⟩⟩
  · ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
      ⟨⟨z.val.down⟩,z.property⟩)
  · ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m)
      ⟨z.down⟩)


namespace Mark
open Limit.Decoration (Frame tick)
variable {B : SSet.{u}} {z : Frame.{u} ⦋2⦌} {m l : SimplexCategory}
  {a b c : Index ⦋2⦌} {s t r : Flag ⦋2⦌ m}

/-- Fill the interval between the ends of the flag as soon as the path parameter is positive. -/
def add (s : Flag ⦋2⦌ m) (v : m ⟶ ⦋1⦌) : Flag ⦋2⦌ m :=
  fun i => s i ∪ {k | 0 < v.toOrderHom i ∧ ∃ d e, d ∈ s i ∧ e ∈ s i ∧ d ≤ k ∧ k ≤ e}

lemma ok (h : Admissible a b s) (v : m ⟶ ⦋1⦌) : Admissible a b (add s v) := by
  refine ⟨?_,fun i => ⟨Or.inl (h.2 i).1,Or.inl (h.2 i).2.1,?_⟩⟩
  · intro i j e k hk
    rcases hk with g | ⟨w,d,f,u,l,p,q⟩
    · exact Or.inl (h.1 e g)
    · exact Or.inr ⟨w.trans_le (v.toOrderHom.monotone e),d,f,h.1 e u,h.1 e l,p,q⟩
  · rintro k (g | ⟨_,d,f,u,l,p,q⟩)
    · exact (h.2 i).2.2 g
    · exact ⟨((h.2 i).2.2 u).1.trans p,q.trans ((h.2 i).2.2 l).2⟩

lemma mem (h : Admissible a b s) (v : m ⟶ ⦋1⦌) (i : Index m) (k : Index ⦋2⦌) :
    k ∈ add s v i ↔ k ∈ s i ∨ 0 < v.toOrderHom i ∧ a ≤ k ∧ k ≤ b := by
  constructor
  · intro g
    exact g.imp_right fun w => ⟨w.1,(ok h v |>.2 i).2.2 g⟩
  · exact Or.imp_right fun w => ⟨w.1,a,b,(h.2 i).1,(h.2 i).2.1,w.2⟩

lemma add_eq (h : Admissible a b s) (v : m ⟶ ⦋1⦌) (e : b.val ≤ a.val + 1) :
    add s v = s := by
  funext i
  ext k
  rw [mem h]
  refine or_iff_left_of_imp fun w => ?_
  have u := Fin.le_def.mp w.2.1
  have v := Fin.le_def.mp w.2.2
  rcases (show ∀ a b k : Fin 3, b.val ≤ a.val + 1 → a ≤ k → k ≤ b → k = a ∨ k = b by decide) a b k e w.2.1 w.2.2 with rfl | rfl
  · exact (h.2 i).1
  · exact (h.2 i).2.1

def path (D : Full z (up B)) (h : Admissible a b s) (i : Limit.Decoration.tick z a = 0) (j : Limit.Decoration.tick z b = 1) (x : Input z a m) :
    Δ[1] ⊗ stdSimplex.obj m ⟶ B where
  app _ := ↾fun w => (D.get (ok (preFlag h (stdSimplex.objEquiv w.2))
    (stdSimplex.objEquiv w.1)) i j trivial
    ((z.1.ob a).val.map (stdSimplex.objEquiv w.2).op x)).down
  naturality := by
    intro l k f
    ext w
    let g := stdSimplex.objEquiv w.2
    change (D.get (ok (preFlag h (f.unop ≫ g)) _) i j trivial
      ((z.1.ob a).val.map (f.unop ≫ g).op x)).down = _
    rw [op_comp,Functor.map_comp]
    exact congrArg ULift.down (D.nat (ok (preFlag h g) (stdSimplex.objEquiv w.1))
      i j trivial f.unop trivial _)

def value (D : Full z (up B)) (h : Admissible a b s) (i : Limit.Decoration.tick z a = 0) (j : Limit.Decoration.tick z b = 1) (x : Input z a m) :
    (up (Mapping Δ[1] B)).obj (op m) := ⟨SSet.yonedaEquiv (curry (path D h i j x))⟩

lemma value_nat (D : Full z (up B)) (h : Admissible a b s) i j (f : l ⟶ m) x :
    value D (preFlag h f) i j ((z.1.ob a).val.map f.op x) =
      (up (Mapping Δ[1] B)).map f.op (value D h i j x) := by
  apply ULift.ext
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) =
    SSet.yonedaEquiv.symm ((Mapping Δ[1] B).map f.op (SSet.yonedaEquiv (curry _)))
  rw [SSet.yonedaEquiv_naturality,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,uncurry_curry]
  ext k w
  let g := stdSimplex.objEquiv w.2
  change _ = (D.get (ok (preFlag h (g ≫ f)) _) i j trivial
    ((z.1.ob a).val.map (g ≫ f).op x)).down
  rw [op_comp,Functor.map_comp]
  rfl


lemma join (h : Admissible a b s) (k : Admissible b c t) (d : Admissible a c r)
    (e : ∀ q, r q = s q ∪ t q) (v : m ⟶ ⦋1⦌) (q : Index m) :
    add r v q = add s v q ∪ add t v q := by
  ext x
  rw [mem d,Set.mem_union,mem h,mem k,e,Set.mem_union]
  have ab := ((h.2 q).2.2 (h.2 q).1).2
  have bc := ((k.2 q).2.2 (k.2 q).1).2
  grind [le_total]

lemma sameGet (D : Full z (up B)) {s' : Flag ⦋2⦌ m}
    (h : Admissible a b s) (g : Admissible a b s') (e : s = s') i j :
    D.get h i j trivial = D.get g i j trivial := by subst s'; rfl

def liftData (D : Full z (up B))
    (end₂ : ∀ x, Limit.Decoration.tick z x = 1 ↔ x = 2) :
    Full z (up (Mapping Δ[1] B)) where
  get h i j _ := value D h i j
  nat h i j _ _ f _ := value_nat D h i j f
  low := by
    intro a b c m s t r h k d e i j l _ _ x
    have hb : b ≠ 2 := fun w => (by decide : (0 : Fin 2) ≠ 1) (j.symm.trans ((end₂ b).mpr w))
    have short := (show ∀ a b : Fin 3, b ≠ 2 → b.val ≤ a.val + 1 by decide) a b hb
    apply ULift.ext
    apply congrArg SSet.yonedaEquiv
    apply congrArg curry
    ext n w
    let f := stdSimplex.objEquiv w.2
    let v := stdSimplex.objEquiv w.1
    have u := D.low (ok (preFlag h f) v) (ok (preFlag k f) v) (ok (preFlag d f) v)
      (join (preFlag h f) (preFlag k f) (preFlag d f) (fun _ => e _) v) i j l trivial trivial
      ((z.1.ob a).val.map f.op x)
    have w₁ := eq_of_heq (row_congr (X := z.1) (ok (preFlag h f) v) (preFlag h f) rfl rfl rfl (add_eq (preFlag h f) v short))
    rw [w₁,row_nat z.1 h f (preFlag h f)] at u
    exact congrArg ULift.down u
  high := by
    intro a b c m s t r h k d e i j l _ _ x
    apply ULift.ext
    apply congrArg SSet.yonedaEquiv
    apply congrArg curry
    ext n w
    let f := stdSimplex.objEquiv w.2
    let v := stdSimplex.objEquiv w.1
    exact congrArg ULift.down (D.high (ok (preFlag h f) v) (ok (preFlag k f) v)
      (ok (preFlag d f) v) (join (preFlag h f) (preFlag k f) (preFlag d f)
        (fun _ => e _) v) i j l trivial trivial _)


lemma eval_value (D : Full z (up B)) (h : Admissible a b s) i j x (l : Fin 2) :
    (evalAt B 1 l).app _ (value D h i j x).down =
      (D.get (ok h (m.const ⦋1⦌ l)) i j trivial x).down := by
  let p := curry (path D h i j x)
  change SSet.yonedaEquiv (p ≫ evalAt B 1 l) = _
  rw [← MotMappingCore.end_uncurry]
  unfold p
  rw [uncurry_curry]
  change (D.get (ok (preFlag h (𝟙 m)) (m.const ⦋1⦌ l)) i j trivial
    ((z.1.ob a).val.map (𝟙 m).op x)).down = _
  rw [op_id,(z.1.ob a).val.map_id]
  rfl

lemma zero (D : Full z (up B)) (h : Admissible a b s) i j x :
    (evalAt B 1 0).app _ (value D h i j x).down = (D.get h i j trivial x).down := by
  rw [eval_value,sameGet D _ h _ i j]
  funext q
  ext k
  rw [mem h]
  exact or_iff_left_of_imp fun w => (lt_irrefl _ w.1).elim


def flat (B : SSet.{u}) : B ⟶ Mapping Δ[1] B := curry (snd _ _)

lemma flat_eval (l : Fin 2) : flat B ≫ evalAt B 1 l = 𝟙 _ := by
  rw [← MotMappingCore.end_uncurry,flat,uncurry_curry]; rfl

lemma shortValue (D : Full z (up B)) (h : Admissible a b s) i j x
    (w : b.val ≤ a.val + 1) :
    (value D h i j x).down = (flat B).app _ (D.get h i j trivial x).down := by
  let y := (D.get h i j trivial x).down
  have e : path D h i j x = snd _ _ ≫ SSet.yonedaEquiv.symm y := by
    ext n u
    let f := stdSimplex.objEquiv u.2
    let v := stdSimplex.objEquiv u.1
    change (D.get (ok (preFlag h f) v) i j trivial ((z.1.ob a).val.map f.op x)).down = _
    rw [sameGet D _ (preFlag h f) (add_eq (preFlag h f) v w) i j]
    exact congrArg ULift.down (D.nat h i j trivial f trivial x)
  change SSet.yonedaEquiv (curry (path D h i j x)) = (flat B).app _ y
  have w' := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm y) (flat B)
  rw [Equiv.apply_symm_apply] at w'
  rw [← w',e]
  apply congrArg SSet.yonedaEquiv
  apply uncurry_injective
  rw [uncurry_natural_left,flat,uncurry_curry,uncurry_curry]
  rfl

def both (B : SSet.{u}) : up (Mapping Δ[1] B) ⟶ up (B ⊗ B) :=
  SSet.uliftFunctor.map (ends (evalAt B 1 0) (evalAt B 1 1))

def start (B : SSet.{u}) : up (B ⊗ B) ⟶ up B := SSet.uliftFunctor.map (fst _ _)

def freeze (B : SSet.{u}) : up (B ⊗ B) ⟶ up (Mapping Δ[1] B) :=
  start B ≫ SSet.uliftFunctor.map (flat B)

def Saturated (D : Full z (up (B ⊗ B))) : Prop :=
  ∀ {a b : Index ⦋2⦌} {m} {s : Flag ⦋2⦌ m} (h : Admissible a b s) i j x,
    (D.get (ok h (m.const ⦋1⦌ 1)) i j trivial x).down.1 = (D.get h i j trivial x).down.2

lemma over (D : Full z (up (B ⊗ B))) (e : Saturated D) end₂ :
    push (both B) (liftData (push (start B) D) end₂) = D := by
  apply data_ext
  intro a b m s h i j d
  funext x
  apply ULift.ext
  apply Prod.ext
  · exact zero (push (start B) D) h i j x
  · exact (eval_value (push (start B) D) h i j x 1).trans (e h i j x)


lemma hornShort {n : SimplexCategory} (w : (Λ[2,1] : SSet.{u+1}).obj (op n))
    (a b : Index n) :
    let f := (stdSimplex.objEquiv w.val).toOrderHom
    (f b).val ≤ (f a).val + 1 := by
  have hw := w.property
  rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at hw
  obtain ⟨k,hk⟩ := hw
  let f := (stdSimplex.objEquiv w.val).toOrderHom
  exact (show ∀ a b k : Fin 3, k ≠ 1 → a ≠ k → b ≠ k → b.val ≤ a.val + 1 by decide)
    (f a) (f b) k (fun h => hk (Or.inr h)) (fun h => hk (Or.inl ⟨a,h⟩))
      (fun h => hk (Or.inl ⟨b,h⟩))

lemma horn_eq (D : Full z (up (B ⊗ B))) end₂ :
    Λ[2,1].ι ≫ SSet.yonedaEquiv.symm (show (total (up (Mapping Δ[1] B))) _⦋2⦌ from
      ⟨z,liftData (push (start B) D) end₂⟩) =
    Λ[2,1].ι ≫ SSet.yonedaEquiv.symm (show (total (up (B ⊗ B))) _⦋2⦌ from ⟨z,D⟩) ≫
      Rows.project (freeze B) := by
  ext n w
  apply decor_ext
  · rfl
  intro a b m s h i j i' j'
  apply heq_of_eq
  funext x
  apply ULift.ext
  exact shortValue (push (start B) D) (admissible_image (stdSimplex.objEquiv w.val) h)
    i j x (hornShort w a b)

def sectionAt (j : Vertex K) : Δ[2] ⟶ K ⊗ Δ[2] :=
  lift (SSet.const j) (𝟙 _)

abbrev pointAt (j : Vertex K) (q : K ⊗ Δ[2] ⟶ total (up (B ⊗ B))) :=
  SSet.yonedaEquiv (sectionAt j ≫ q)

/-- Lift relative to the two short sides and the whole triangle at the chosen vertex. -/
lemma extend [B.KanComplex] (j : Vertex K) (q : K ⊗ Δ[2] ⟶ total (up (B ⊗ B)))
    (end₂ : ∀ x, Limit.Decoration.tick (pointAt j q).1 x = 1 ↔ x = 2)
    (sat : Saturated (pointAt j q).2)
    (agree : K ◁ Λ[2,1].ι ≫ q ≫ Rows.project (freeze B) ≫ Rows.project (both B) =
      K ◁ Λ[2,1].ι ≫ q) :
    ∃ d : K ⊗ Δ[2] ⟶ total (up (Mapping Δ[1] B)), d ≫ Rows.project (both B) = q ∧
      SSet.yonedaEquiv (sectionAt j ≫ d) =
        (⟨_,liftData (push (start B) (pointAt j q).2) end₂⟩ : Decor _ _) := by
  let a := SSet.yonedaEquiv.symm (show (total (up (Mapping Δ[1] B))) _⦋2⦌ from
    ⟨_,liftData (push (start B) (pointAt j q).2) end₂⟩)
  let i : Coend.pt ⟶ K := SSet.const j
  have : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y _; cases x; cases y; rfl
  have := MotMappingCore.endsFibration B
  have : Fibration (both B) := upFib _
  have ha : a ≫ Rows.project (both B) = sectionAt j ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    unfold a
    rw [Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk _) (over _ sat end₂)
  have he : Λ[2,1].ι ≫ a = Λ[2,1].ι ≫ sectionAt j ≫ q ≫ Rows.project (freeze B) := by
    have e := horn_eq (pointAt j q).2 end₂
    change _ = Λ[2,1].ι ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (sectionAt j ≫ q)) ≫ _ at e
    rw [Equiv.symm_apply_apply,Category.assoc] at e
    exact e
  obtain ⟨d,h,_,w⟩ := relative i (both B) (snd _ _ ≫ a)
    (K ◁ Λ[2,1].ι ≫ q ≫ Rows.project (freeze B)) q
    (by rw [← Category.assoc,show Coend.pt ◁ Λ[2,1].ι ≫ snd _ _ =
          snd _ _ ≫ Λ[2,1].ι from rfl,Category.assoc,he]; rfl)
    (by rw [Category.assoc,ha]; rfl)
    (by rw [Category.assoc,Category.assoc]; exact agree)
  refine ⟨d,w,?_⟩
  have e : sectionAt j ≫ d = a := congrArg (fun g => (λ_ _).inv ≫ g) h
  rw [e]
  exact Equiv.apply_symm_apply _ _
end Mark


namespace Square
variable {n m : SimplexCategory}
abbrev I := (Δ[1] : SSet.{u+1})
abbrev J := (Δ[2] : SSet.{u+1})

/-- Collapse the upper side of the square to vertex 2. The other coordinate parametrizes side 01. -/
def merge (s t : I.obj (op n)) : J.obj (op n) :=
  stdSimplex.objMk ⟨fun i => max ((stdSimplex.asOrderHom s i).castSucc)
    (Fin.lastCases 2 (fun _ => 0) (stdSimplex.asOrderHom t i)),by
      intro a b h
      apply max_le_max (Fin.castSucc_le_castSucc_iff.mpr ((stdSimplex.asOrderHom s).monotone h))
      exact (show Monotone (Fin.lastCases (2 : Fin 3) (fun _ : Fin 1 => 0)) by
        intro a b hab; fin_cases a <;> fin_cases b <;> (first | decide | contradiction))
        ((stdSimplex.asOrderHom t).monotone h)⟩

def base (H : Leg A X) : K ⊗ I ⟶ Spaces.{u} :=
  (K ◁ (ρ_ I).inv) ≫ H.val

def left (T : K ⊗ J ⟶ Spaces.{u}) :
    MotMappingExistence.Crossing.Cell (K ⊗ I) Coend.pt ⟶ Spaces.{u} :=
  (show MotMappingExistence.Crossing.Cell (K ⊗ I) Coend.pt ⟶ K ⊗ J from
    { app _ := ↾fun z => (z.1.1,merge z.1.2 z.2.1)
      naturality := by intros; rfl }) ≫ T

abbrev firstTime (t : J.obj (op n)) := (stdSimplex.σ 1).app _ t
abbrev lastTime (t : J.obj (op n)) := (stdSimplex.σ 0).app _ t

def embed (K : SSet.{u+1}) : K ⊗ J ⟶ MotMappingExistence.Crossing.Cell (K ⊗ I) Coend.pt where
  app _ := ↾fun z => ((z.1,firstTime z.2),lastTime z.2,PUnit.unit)
  naturality := by intros; rfl

lemma merge_zero (s : I.obj (op n)) :
    merge s (stdSimplex.const 1 0 _) = (stdSimplex.δ 2).app _ s := by
  apply stdSimplex.ext
  intro a
  exact (show ∀ i : Fin 2, max i.castSucc (0 : Fin 3) =
    (SimplexCategory.δ 2).toOrderHom i by decide) _

lemma merge_one (s : I.obj (op n)) :
    merge s (stdSimplex.const 1 1 _) = (stdSimplex.δ 1).app _ (stdSimplex.const 1 1 _) := by
  apply stdSimplex.ext
  intro a
  exact max_eq_right (Fin.le_last _)

lemma merge_back (s : J.obj (op n)) : merge (firstTime s) (lastTime s) = s := by
  apply stdSimplex.ext
  intro a
  exact (show ∀ i : Fin 3, max ((SimplexCategory.σ 1).toOrderHom i).castSucc
    (Fin.lastCases (2 : Fin 3) (fun _ => 0) ((SimplexCategory.σ 0).toOrderHom i)) = i
    by decide) _

lemma join_back (s : J.obj (op n)) : joinTime (firstTime s) (lastTime s) = firstTime s := by
  apply stdSimplex.ext
  intro a
  exact (show ∀ i : Fin 3, max ((SimplexCategory.σ 1).toOrderHom i)
    ((SimplexCategory.σ 0).toOrderHom i) = (SimplexCategory.σ 1).toOrderHom i by decide) _


variable (T : K ⊗ J ⟶ Spaces.{u}) (H : Leg A X) (G : Leg A Y)
  (hH : H.val = FilteredTriangle.side T 2) (hG : G.val = FilteredTriangle.side T 1)
include hH hG in
def fromT : Leg (base H) Y := by
  refine ⟨left T,?_,?_⟩
  · ext m z
    change T.app m (z.1.1,merge z.1.2 (stdSimplex.const 1 0 _)) =
      H.val.app _ (z.1.1,z.1.2,PUnit.unit)
    rw [merge_zero,hH]
    rfl
  · ext m z
    change T.app m (z.1.1,merge z.1.2 (stdSimplex.const 1 1 _)) = _
    rw [merge_one]
    have w := atHigh (K := K) (P := Coend.pt) (n := m.unop)
      (z.1.1,stdSimplex.const 1 1 _,PUnit.unit) G (fun _ => rfl)
    rw [hG] at w
    exact w

def fromH : Leg (base H) X := by
  refine ⟨stretchMap K ≫ H.val,?_,?_⟩
  · ext m z
    change H.val.app m (z.1.1,joinTime z.1.2 (stdSimplex.const 1 0 _),z.2) = _
    rw [join_zero]; rfl
  · ext m z
    change H.val.app m (z.1.1,joinTime z.1.2 (stdSimplex.const 1 1 _),z.2) = _
    rw [join_one]
    exact atHigh (z.1.1,stdSimplex.const 1 1 _,z.2) H (fun _ => rfl)

variable {T H G}
abbrev atTri (z : (K ⊗ J).obj (op n)) : At (K ⊗ I) Coend.pt n := (embed K).app _ z

lemma fromT_app (z : (K ⊗ J).obj (op n)) :
    (fromT T H G hH hG).val.app _ (atTri z) = T.app _ z := by
  change T.app _ (z.1,merge (firstTime z.2) (lastTime z.2)) = _
  rw [merge_back]; rfl

lemma fromH_app (z : (K ⊗ J).obj (op n)) :
    (fromH H).val.app _ (atTri z) = (base H).app _ (atTri z).1 := by
  change H.val.app _ (z.1,joinTime (firstTime z.2) (lastTime z.2),PUnit.unit) = _
  rw [join_back]; rfl

def asFamily (H : Leg A X) : FamilyOver A Coend.pt (up (Obj X)) where
  send z _ _ _ _ d i j x := ⟨(MotMappingExistence.Crossing.decode H).send z d i j x⟩
  nat z _ _ _ _ d i j _ f x :=
    congrArg ULift.up ((MotMappingExistence.Crossing.decode H).nat z d i j f x)
  reindex z _ f _ _ _ _ d i j := by
    have aux {B C D : Type u} (p : B → D) (q : C → D) (e : HEq p q) (w : B = C) :
        HEq (fun x => ULift.up.{u+1} (p x)) (fun x => ULift.up.{u+1} (q x)) := by
      subst C; cases e; rfl
    exact aux _ _ ((MotMappingExistence.Crossing.decode H).reindex z f d i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull A z f _))
  before z _ _ _ _ _ _ _ d g k e i j l x :=
    congrArg ULift.up ((MotMappingExistence.Crossing.decode H).before z d g k e i j l x)
  after z _ _ _ _ _ _ _ d g k e i j l x := by
    have w := (MotMappingExistence.Crossing.decode H).after z d g k e i j l x
    have low : ∀ y, along (SSet.const X) z g y = y := by
      let v := admissible_image (_root_.SimplexCategory.const _ ⦋0⦌ 0) g
      exact X.unit _ _ _ v (singletonFlag v)
    exact congrArg ULift.up (w.trans (low _))


open MotMappingExistence.Crossing (decode)
def paired (G : Leg A Y) (H : Leg A X) (p : Obj X ⟶ Obj Y) :
    FamilyOver A Coend.pt (up (Obj Y ⊗ Obj Y)) where
  send z _ _ _ _ d i j x :=
    ⟨( (decode G).send z d i j x,p.app _ ((decode H).send z d i j x))⟩
  nat z _ _ _ _ d i j _ f x := by
    apply ULift.ext
    apply Prod.ext
    · exact (decode G).nat z d i j f x
    · exact (congrArg (p.app _) ((decode H).nat z d i j f x)).trans
        (NatTrans.naturality_apply p f.op _)
  reindex z _ f _ _ _ _ d i j := by
    have aux {B C D E : Type u} (p : B → D) (q : C → D) (r : B → E) (s : C → E)
        (g : E → D) (e : HEq p q) (v : HEq r s) (w : B = C) :
        HEq (fun x => ULift.up.{u+1} (p x,g (r x))) (fun x => ULift.up.{u+1} (q x,g (s x))) := by
      subst C; cases e; cases v; rfl
    exact aux _ _ _ _ (p.app _) ((decode G).reindex z f d i j)
      ((decode H).reindex z f d i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull A z f _))
  before z _ _ _ _ _ _ _ d g k e i j l x :=
    congrArg ULift.up (Prod.ext ((decode G).before z d g k e i j l x)
      (congrArg (p.app _) ((decode H).before z d g k e i j l x)))
  after z _ _ _ _ _ _ _ d g k e i j l x :=
    congrArg ULift.up (Prod.ext (congrArg ULift.down ((asFamily G).after z d g k e i j l x))
      (congrArg (p.app _) (congrArg ULift.down ((asFamily H).after z d g k e i j l x))))

/-- Pair the original crossing rows with those obtained by collapsing 12 and then applying p. -/
def diagram (p : Obj X ⟶ Obj Y) :=
  embed K ≫ Rows.encode (paired (fromT T H G hH hG) (fromH H) p)

lemma run_edge (e : Edge X Y) (m : SimplexCategory) :
    HEq (row e.edge (MotMappingEnriched.edgeFlag m)) (fun x => (action e).app (op m) x) := by
  let E : CoherentSimplex KanComplex false ⦋1⦌ := e.edge
  have aux {U V U' V' : SSet.{u}} (a : U = U') (b : V = V') (g : U ⟶ V) :
      HEq (fun x => g.app (op m) x)
        (fun x => (eqToHom a.symm ≫ g ≫ eqToHom b).app (op m) x) := by subst_vars; rfl
  refine HEq.trans ?_ (aux (congrArg Obj e.src_eq) (congrArg Obj e.tgt_eq)
    (lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 _) ≫
      E.act 0 1 ⦋0⦌ _ (MotMappingEnriched.edgeFlag _)))
  apply heq_of_eq
  unfold row
  exact congrArg (fun f : Family m (E.ob 0).val (E.ob 1).val => run f)
    (E.natural _ _ _ _ (MotMappingEnriched.edgeFlag ⦋0⦌) m (m.const ⦋0⦌ 0) (MotMappingEnriched.edgeFlag m))


variable (e : Edge X Y)
    (he : FilteredTriangle.side T 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)

lemma high_face (w : (Λ[2,1] : SSet.{u+1}).obj (op n)) (b : Index n)
    (hb : (stdSimplex.asOrderHom (lastTime w.val)) b = 1) :
    firstTime w.val = stdSimplex.const 1 1 _ ∧
      w.val = (stdSimplex.δ 0).app _ (lastTime w.val) := by
  let f := stdSimplex.asOrderHom w.val
  have l (a : Index n) := Mark.hornShort w a b
  constructor
  · apply stdSimplex.ext
    intro a
    exact (show ∀ a b : Fin 3, (SimplexCategory.σ 0).toOrderHom b = 1 →
      b.val ≤ a.val + 1 → (SimplexCategory.σ 1).toOrderHom a = 1 by decide) (f a) (f b) hb (l a)
  · apply stdSimplex.ext
    intro a
    exact (show ∀ a b : Fin 3, (SimplexCategory.σ 0).toOrderHom b = 1 →
      b.val ≤ a.val + 1 → a = (SimplexCategory.δ 0).toOrderHom
        ((SimplexCategory.σ 0).toOrderHom a) by decide) (f a) (f b) hb (l a)

lemma edge_read (f : n ⟶ ⦋1⦌) {a b : Index n} {s : Flag n m} (h : Admissible a b s)
    (i : f.toOrderHom a = 0) (j : f.toOrderHom b = 1) :
    HEq (row (e.edge.restrict f) h) (fun x => (action e).app (op m) x) := by
  refine HEq.trans ?_ (run_edge e m)
  apply row_congr (admissible_image f h) _ rfl i j
  have v := admissible_image f h
  rw [i,j] at v
  exact MotMappingEnriched.allFlag v

lemma const_read (X : Vertex Spaces.{u}) (x : K.obj (op n))
    {a b : Index n} {s : Flag n m} (h : Admissible a b s) :
    HEq (row ((SSet.const X).app _ x) h) (fun y : (Obj X).obj (op m) => y) := by
  apply heq_of_eq
  funext y
  let v := admissible_image (n.const ⦋0⦌ 0) h
  exact X.unit _ _ _ v (singletonFlag v) y

lemma compose_heq {C D E : Type u} (f : C → E) (g : C → D) (p : D → E)
    (hf : HEq f p) (hg : HEq g (fun x : D => x)) (eq : C = D) :
    ∀ x, f x = p (g x) := by subst D; cases hf; cases hg; exact fun _ => rfl

include he in
lemma agree_at (x : K.obj (op n)) (w : (Λ[2,1] : SSet.{u+1}).obj (op n))
    {a b : Index n} {s : Flag n m} (h : Admissible a b s)
    (i : time (atTri (x,w.val)) a = 0) (j : time (atTri (x,w.val)) b = 1) :
    ∀ y, (decode (fromT T H G hH hG)).send (atTri (x,w.val)) h i j y =
      (action e).app _ ((decode (fromH H)).send (atTri (x,w.val)) h i j y) := by
  obtain ⟨u,v⟩ := high_face w b j
  let z : (K ⊗ J).obj (op n) := (x,w.val)
  let f := stdSimplex.objEquiv (lastTime w.val)
  have L : (fromT T H G hH hG).val.app _ (atTri z) = e.edge.restrict f := by
    rw [fromT_app]
    change T.app _ (x,w.val) = _
    let r : At K Coend.pt n := (x,lastTime w.val,PUnit.unit)
    have w₀ := ConcreteCategory.congr_hom (NatTrans.congr_app he (op n)) r
    refine (congrArg (fun t => T.app _ (x,t)) v).trans ?_
    exact w₀
  have R : (base H).app _ (atTri z).1 = (SSet.const X).app _ x := by
    change H.val.app _ (x,firstTime w.val,PUnit.unit) = _
    rw [u]
    exact atHigh (x,stdSimplex.const 1 1 _,PUnit.unit) H (fun _ => rfl)
  apply compose_heq
  · exact (readCross_heq _ _ h i j).trans ((row_congr h h L rfl rfl rfl).trans
      (edge_read e f h i j))
  · exact (readCross_heq _ _ h i j).trans ((row_congr h h ((fromH_app z).trans R)
      rfl rfl rfl).trans (const_read X x h))
  · exact congrArg (fun t : Spaces.obj (op n) => (t.ob a).val.obj (op m)) R


include he in
lemma agree :
    K ◁ Λ[2,1].ι ≫ diagram hH hG (action e) ≫ Rows.project (Mark.freeze (Obj Y)) ≫
      Rows.project (Mark.both (Obj Y)) = K ◁ Λ[2,1].ι ≫ diagram hH hG (action e) := by
  ext n w
  apply decor_ext
  · rfl
  intro a b m s h i j i' j'
  apply heq_of_eq
  funext x
  let y := (decode (fromT T H G hH hG)).send (atTri (w.1,w.2.val)) h i j x
  have ev (l : Fin 2) := ConcreteCategory.congr_hom (NatTrans.congr_app (Mark.flat_eval (B := Obj Y) l) (op m)) y
  exact congrArg ULift.up (Prod.ext (ev 0) ((ev 1).trans (agree_at hH hG e he w.1 w.2 h i j x)))

def markedInput (k : Vertex K) : (K ⊗ J) _⦋2⦌ := SSet.yonedaEquiv (Mark.sectionAt k)

lemma mark_eq (k : Vertex K) :
    T.app _ (markedInput k) = marked T k := rfl

lemma same_image {a : Index ⦋2⦌} {s : Flag ⦋2⦌ m} (h : Admissible a 2 s) :
    imageFlag (SimplexCategory.σ 1) (Mark.add s (m.const ⦋1⦌ 1)) =
      imageFlag (SimplexCategory.σ 1) s := by
  funext i
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rcases (show ∀ x : Fin 3, x = 0 ∨ (SimplexCategory.σ 1).toOrderHom x =
      (SimplexCategory.σ 1).toOrderHom 2 by decide) x with hx'|hx'
    · have ha : a = x := le_antisymm (((Mark.ok h _).2 i).2.2 hx).1 (hx' ▸ Fin.zero_le _)
      exact ⟨a,(h.2 i).1,congrArg _ ha⟩
    · exact ⟨2,(h.2 i).2.1,hx'.symm⟩
  · exact Set.image_mono (fun _ hx => Or.inl hx)

lemma mark_second (H : Leg A X) (k : Vertex K)
    {a : Index ⦋2⦌} {s : Flag ⦋2⦌ m} (h : Admissible a 2 s) i j :
    (decode (fromH H)).send (atTri (markedInput k)) (Mark.ok h (m.const ⦋1⦌ 1)) i j =
      (decode (fromH H)).send (atTri (markedInput k)) h i j := by
  let z := markedInput k
  let f : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
  let w : (K ⊗ I) _⦋1⦌ := (K.σ 0 k,stdSimplex.objEquiv.symm (𝟙 _))
  have v : (fromH H).val.app _ (atTri z) = ((base H).app _ w).restrict f := by
    rw [fromH_app]
    refine Eq.trans ?_ (NatTrans.naturality_apply (base H) f.op w)
    apply congrArg ((base H).app _)
    apply Prod.ext
    · change K.map _ k = K.map f.op (K.map (SimplexCategory.σ 0).op k)
      rw [← ConcreteCategory.comp_apply,← K.map_comp]
      rw [show (SimplexCategory.σ (0 : Fin 1)).op ≫ f.op = (⦋2⦌.const ⦋0⦌ 0).op by
        rw [← op_comp]; congr 1; ext x : 3; exact Fin.eq_zero _]
    · rfl
  apply eq_of_heq
  refine (readCross_heq _ _ _ i j).trans (HEq.trans ?_ (readCross_heq _ _ h i j).symm)
  refine (row_congr (Mark.ok h (m.const ⦋1⦌ 1)) (Mark.ok h (m.const ⦋1⦌ 1)) v rfl rfl rfl).trans (HEq.trans ?_
    (row_congr h h v rfl rfl rfl).symm)
  exact row_congr (admissible_image f (Mark.ok h _)) (admissible_image f h)
    (X := (base H).app _ w) rfl rfl rfl (same_image h)


lemma intervalFlag {a b : Index ⦋2⦌} (w : a ≤ b) (m : SimplexCategory) :
    Admissible a b (m := m) (fun _ => Set.Icc a b) :=
  ⟨monotone_const,fun _ => ⟨⟨le_rfl,w⟩,⟨w,le_rfl⟩,fun _ h => h⟩⟩

lemma middle (a : Index ⦋2⦌) (ha : a ≤ 1) {s : Flag ⦋2⦌ m} (h : Admissible a 2 s) (q : Index m) :
    Mark.add s (m.const ⦋1⦌ 1) q = Set.Icc a (1 : Index ⦋2⦌) ∪ Set.Icc 1 2 := by
  ext l
  rw [Mark.mem h,Set.mem_union,Set.mem_Icc,Set.mem_Icc]
  have eq : (m.const ⦋1⦌ 1).toOrderHom q = 1 := rfl
  rw [eq]
  have p : l ∈ s q → a ≤ l ∧ l ≤ 2 := fun t => (h.2 q).2.2 t
  have v : (0 : Fin 2) < 1 := by decide
  grind [le_total]


lemma image12 (m : SimplexCategory) :
    imageFlag (SimplexCategory.δ (0 : Fin 3)) (m := m) (fun _ => Set.univ) =
      (fun _ => Set.Icc 1 2) := by
  funext q
  ext i
  change (∃ x : Fin 2, x ∈ (Set.univ : Set (Fin 2)) ∧
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom x = i) ↔ 1 ≤ i ∧ i ≤ 2
  simp only [Set.mem_univ,true_and]
  exact (show ∀ i : Fin 3, (∃ x : Fin 2, (SimplexCategory.δ (0 : Fin 3)).toOrderHom x = i) ↔
    1 ≤ i ∧ i ≤ 2 by decide) i

lemma shortEq {B : SSet.{u}} (k : Vertex K) (q : K ⊗ J ⟶ total (up (B ⊗ B)))
    (agr : K ◁ Λ[2,1].ι ≫ q ≫ Rows.project (Mark.freeze B) ≫ Rows.project (Mark.both B) =
      K ◁ Λ[2,1].ι ≫ q) (m : SimplexCategory) i j x :
    let D := (Mark.pointAt k q).2
    (D.get (intervalFlag (show (1 : Index ⦋2⦌) ≤ 2 by decide) m) i j trivial x).down.1 =
      (D.get (intervalFlag (show (1 : Index ⦋2⦌) ≤ 2 by decide) m) i j trivial x).down.2 := by
  let f := SimplexCategory.δ (0 : Fin 3)
  let r : Δ[1] ⟶ K ⊗ (Λ[2,1] : SSet) := lift (SSet.const k) (horn.ι 1 0 (by decide))
  have v : r ≫ K ◁ Λ[2,1].ι = stdSimplex.map f ≫ Mark.sectionAt k := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (SSet.comp_const (stdSimplex.map f) k).symm
    · exact horn.ι_ι 1 0 (by decide)
  have w := congrArg (fun t => r ≫ t) agr
  rw [← Category.assoc r,← Category.assoc r,v,Category.assoc,Category.assoc,
    ← Category.assoc (Mark.sectionAt k),← Category.assoc (stdSimplex.map f)] at w
  let D := (Mark.pointAt k q).2
  have E : (Rows.project (Mark.both B)).app _
      ((Rows.project (Mark.freeze B)).app _ ((total _).map f.op (Mark.pointAt k q))) =
      (total _).map f.op (Mark.pointAt k q) := by
    rw [← Category.assoc] at w
    have e₀ := congrArg SSet.yonedaEquiv w
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,← SSet.yonedaEquiv_naturality f] at e₀
    exact e₀
  let h := MotMappingEnriched.edgeFlag m
  let g := intervalFlag (show (1 : Index ⦋2⦌) ≤ 2 by decide) m
  have u := congrFun (eq_of_heq (get_eq E h h rfl rfl rfl i j i j)) x
  let b := D.get (admissible_image f h) i j trivial x
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (Mark.flat_eval (B := B) 1)
    (op m)) b.down.1
  have a : b.down.1 = b.down.2 :=
    eq.symm.trans (congrArg (fun y => y.down.2) u)
  dsimp only [b] at a
  rw [Mark.sameGet D (admissible_image f h) g (image12 m) i j] at a
  exact a

include he in
/-- On a filled flag the original row factors through 12. The second row is invariant
under filling because its triangle has collapsed 12. -/
lemma saturation (k : Vertex K) :
    Mark.Saturated (Mark.pointAt k (diagram hH hG (action e))).2 := by
  let q := diagram hH hG (action e)
  let D := (Mark.pointAt k q).2
  intro a b m s h i j x
  have ha : a ≤ 1 := (show ∀ a : Fin 3, (SimplexCategory.σ 0).toOrderHom a = 0 →
    a ≤ 1 by decide) a i
  have hb : b = 2 := (show ∀ b : Fin 3, (SimplexCategory.σ 0).toOrderHom b = 1 →
    b = 2 by decide) b j
  subst b
  let h' := Mark.ok h (m.const ⦋1⦌ 1)
  have L := D.low (intervalFlag ha m) (intervalFlag (show (1 : Index ⦋2⦌) ≤ 2 by decide) m)
    h' (middle a ha h) i rfl j trivial trivial x
  refine Eq.trans ?_ (show (D.get h' i j trivial x).down.2 = (D.get h i j trivial x).down.2 from
    congrArg ((action e).app (op m)) (congrFun (mark_second H k h i j) x))
  change (D.get h' i j trivial x).down.1 = _
  rw [L]
  exact shortEq k q (agree hH hG e he) m rfl j _


def diag (K : SSet.{u+1}) : FilteredTriangle.Cell K ⟶ K ⊗ J :=
  K ◁ (fst _ _ ≫ stdSimplex.δ 1)

lemma first_diag (s : I.obj (op n)) :
    firstTime ((stdSimplex.δ 1).app _ s) = s := by
  apply stdSimplex.ext
  intro a
  exact (show ∀ i : Fin 2, (SimplexCategory.σ 1).toOrderHom
    ((SimplexCategory.δ 1).toOrderHom i) = i by decide) _

lemma last_diag (s : I.obj (op n)) :
    lastTime ((stdSimplex.δ 1).app _ s) = s := by
  apply stdSimplex.ext
  intro a
  exact (show ∀ i : Fin 2, (SimplexCategory.σ 0).toOrderHom
    ((SimplexCategory.δ 1).toOrderHom i) = i by decide) _

lemma embed_diag (z : At K Coend.pt n) :
    atTri ((diag K).app _ z) = ((z.1,z.2.1),z.2) := by
  change ((z.1,firstTime ((stdSimplex.δ 1).app _ z.2.1)),
    lastTime ((stdSimplex.δ 1).app _ z.2.1),PUnit.unit) = _
  rw [first_diag,last_diag]; rfl


abbrev frameH (H : Leg A X) (z : At K Coend.pt n) : Limit.Decoration.Frame n :=
  (H.val.app _ z,z.2.1)

variable {Z : Space.{u}}
/-- On the diagonal the frame is H. Its low objects and low actions agree with A. -/
lemma restrictRows (H : Leg A X) (Z : Space.{u})
    (r : FilteredTriangle.Cell K ⟶ total (up Z.val))
    (wr : ∀ {n} (z : At K Coend.pt n), (r.app _ z).1 = frameH H z) :
    ∃ R : Leg A (vertex Z), ∀ {n} (z : At K Coend.pt n) {a b : Index n}
      {m} {s : Flag n m} (h : Admissible a b s) i j i' j',
      HEq ((decode R).send z h i j)
        (fun x => ((r.app _ z).2.get h i' j' trivial x).down) := by
  let D {n} (z : At K Coend.pt n) := (place (r.app _ z) (wr z)).choose
  have eq {n} (z : At K Coend.pt n) : (⟨_,D z⟩ : Decor _ _) = r.app _ z :=
    (place _ (wr z)).choose_spec
  let raw {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
      (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :
      Row ((H.val.app _ z).ob a) Z m := fun x => ((D z).get h i j trivial x).down
  let q {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
      (h : Admissible a b s) i j :=
    moveRow (lowEndpoint z H i).symm rfl (raw z h i j)
  have down {U V W : Type u} {f : U → ULift.{u+1} W} {g : V → ULift.{u+1} W}
      (e : HEq f g) (w : U = V) :
      HEq (fun x => (f x).down) (fun x => (g x).down) := by subst V; cases e; rfl
  have ex : ∃ B : Bridge A (fixed K Z) Coend.pt, ∀ {n} (z : At K Coend.pt n)
      {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j,
      HEq (B.send z h i j) (raw z h i j) := by
    refine ⟨⟨fun {_} z {_ _ _ _} h i j => (q z h i j).choose,?_,?_,?_,?_⟩,
      fun {_} z {_ _ _ _} h i j => (q z h i j).choose_spec⟩
    · intro n z a b m s h i j l f
      exact moveNat f (f' := raw z h i j) (g' := raw z (preFlag h f) i j) (lowEndpoint z H i).symm rfl (q z h i j).choose_spec
        (q z (preFlag h f) i j).choose_spec
        (fun x => congrArg ULift.down ((D z).nat h i j trivial f trivial x))
    · intro n z l f a b m s h i j
      have e : (⟨_,D (pull z f)⟩ : Decor _ _) = (total _).map f.op ⟨_,D z⟩ := by
        rw [eq,eq]; exact NatTrans.naturality_apply r f.op z
      refine (q _ h i j).choose_spec.trans (HEq.trans ?_
        (q z (admissible_image f h) i j).choose_spec.symm)
      exact down (get_eq e h h rfl rfl rfl i j i j)
        (congrArg (fun t : Decor (up Z.val) l => (t.1.1.ob a).val.obj (op m)) e)
    · intro n z a b c m s t r h k d w i j l
      exact moveComp (g' := raw z k j l) (k' := raw z d i l) (lowEndpoint z H i).symm (lowEndpoint z H j).symm rfl
        (readLow z H h j).symm (q z k j l).choose_spec (q z d i l).choose_spec
        (fun x => congrArg ULift.down ((D z).low h k d w i j l trivial trivial x))
    · intro n z a b c m s t r h k d w i j l
      exact funext_iff.mp (eq_of_heq ((q z d i l).choose_spec.trans
        ((heq_of_eq (show raw z d i l = raw z h i j from funext fun x =>
          congrArg ULift.down ((D z).high h k d w i j l trivial trivial x))).trans
            (q z h i j).choose_spec.symm)))
  obtain ⟨B,hB⟩ := ex
  refine ⟨MotMappingExistence.Crossing.encode B,?_⟩
  rw [decode_encode]
  intro n z a b m s h i j i' j'
  exact (hB z h i j).trans (down (get_eq (eq z) h h rfl rfl rfl i j i' j')
    (congrArg (fun t : Decor (up Z.val) n => (t.1.1.ob a).val.obj (op m)) (eq z)))


lemma diagData (p : Obj X ⟶ Obj Y) (z : At K Coend.pt n) :
    (diagram hH hG p).app _ ((diag K).app _ z) =
      (Rows.encode (paired (fromT T H G hH hG) (fromH H) p)).app _ ((z.1,z.2.1),z.2) := by
  exact congrArg ((Rows.encode (paired (fromT T H G hH hG) (fromH H) p)).app _) (embed_diag z)

lemma diagT (z : At K Coend.pt n) :
    (fromT T H G hH hG).val.app _ ((z.1,z.2.1),z.2) = G.val.app _ z := by
  have w := fromT_app hH hG ((diag K).app _ z)
  rw [embed_diag] at w
  exact w.trans (congrArg (fun t => t.app _ z) hG.symm)

lemma diagH (H : Leg A X) (z : At K Coend.pt n) :
    (fromH H).val.app _ ((z.1,z.2.1),z.2) = H.val.app _ z := by
  change H.val.app _ (z.1,joinTime z.2.1 z.2.1,z.2.2) = _
  rw [join_self]; rfl

lemma postHEq {U V W L : Type u} (p : W → L) {f : U → W} {g : V → W}
    (w : U = V) (e : HEq f g) : HEq (fun x => p (f x)) (fun x => p (g x)) := by
  subst V; cases e; rfl

lemma at_diag {U : Vertex Spaces.{u}} (P : Leg (base H) U) (Q : Leg A U)
    (z : At K Coend.pt n) (e : P.val.app _ ((z.1,z.2.1),z.2) = Q.val.app _ z)
    {a b : Index n} {s : Flag n m} (h : Admissible a b s) i j :
    HEq ((decode P).send ((z.1,z.2.1),z.2) h i j) ((decode Q).send z h i j) :=
  (readCross_heq _ P h i j).trans ((row_congr h h e rfl rfl rfl).trans
    (readCross_heq z Q h i j).symm)


def pathsObj (Y : Vertex Spaces.{u}) : Space.{u} :=
  ⟨Mapping Δ[1] (Obj Y),by have : (Obj Y).KanComplex := (Y.ob 0).property; infer_instance⟩

abbrev PathLeg (A : K ⟶ Spaces.{u}) (Y : Vertex Spaces.{u}) :=
  Leg A (vertex (pathsObj Y))

def Reads (R : PathLeg A Y) (d : K ⊗ J ⟶ total (up (pathsObj Y).val)) : Prop :=
  ∀ {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) i j i' j',
    HEq ((decode R).send z h i j)
      (fun x => ((d.app _ ((diag K).app _ z)).2.get h i' j' trivial x).down)

lemma diagShape (p : Obj X ⟶ Obj Y) (d : K ⊗ J ⟶ total (up (pathsObj Y).val))
    (hd : d ≫ Rows.project (Mark.both (Obj Y)) = diagram hH hG p)
    (z : At K Coend.pt n) :
    (d.app _ ((diag K).app _ z)).1 = frameH H z :=
  congrArg (fun t : Decor (up (Obj Y ⊗ Obj Y)) n => t.1)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hd _) ((diag K).app _ z)).trans
      (diagData hH hG p z))

lemma compareFunctions {U V W B C D : Type u} {L : Type (u+1)}
    (f : U → B) (g : U → C) (h : U → D) (p : D → C) (l r : B → C)
    (b : V → B) (g' : W → C) (h' : W → D)
    (pack : C → C → L) (inj : ∀ a b c d, pack a b = pack c d → a = c ∧ b = d)
    (v : V = U) (w : W = U) (ef : HEq f b) (eg : HEq g' g) (eh : HEq h' h)
    (e : HEq (fun x => pack (l (b x)) (r (b x))) (fun x => pack (g' x) (p (h' x)))) :
    ∀ x, l (f x) = g x ∧ r (f x) = p (h x) := by
  subst V W
  cases ef; cases eg; cases eh
  exact fun x => inj _ _ _ _ (congrFun (eq_of_heq e) x)

lemma ends_at (p : Obj X ⟶ Obj Y) (d : K ⊗ J ⟶ total (up (pathsObj Y).val))
    (hd : d ≫ Rows.project (Mark.both (Obj Y)) = diagram hH hG p)
    (R : PathLeg A Y) (hr : Reads R d) (z : At K Coend.pt n)
    {a b : Index n} {s : Flag n m} (h : Admissible a b s) i j x :
    (evalAt (Obj Y) 1 0).app _ ((decode R).send z h i j x) = (decode G).send z h i j x ∧
    (evalAt (Obj Y) 1 1).app _ ((decode R).send z h i j x) =
      p.app _ ((decode H).send z h i j x) := by
  let t := d.app _ ((diag K).app _ z)
  have v := diagShape hH hG p d hd z
  have ti : Limit.Decoration.tick t.1 a = 0 := (congrArg (fun u =>
    Limit.Decoration.tick u a) v).trans i
  have tj : Limit.Decoration.tick t.1 b = 1 := (congrArg (fun u =>
    Limit.Decoration.tick u b) v).trans j
  have eq := (ConcreteCategory.congr_hom (NatTrans.congr_app hd _) ((diag K).app _ z)).trans
    (diagData hH hG p z)
  have va := lowEndpoint z H i
  exact compareFunctions ((decode R).send z h i j) ((decode G).send z h i j)
    ((decode H).send z h i j) (p.app _) ((evalAt (Obj Y) 1 0).app _)
    ((evalAt (Obj Y) 1 1).app _) (fun y => (t.2.get h ti tj trivial y).down)
    _ _ (fun x y => ULift.up.{u+1} (x,y)) (by intros a b c d e; exact Prod.mk.inj (ULift.up.inj e))
    (congrArg (fun X : Space => X.val.obj (op m))
      ((congrArg (fun t : Limit.Decoration.Frame n => t.1.ob a) v).trans va))
    (congrArg (fun X : Space => X.val.obj (op m)) va)
    (hr z h i j ti tj) (at_diag _ G z (diagT hH hG z) h i j)
    (at_diag _ H z (diagH H z) h i j) (get_eq eq h h rfl rfl rfl ti tj i j) x


lemma verticalEdge (R : Leg A X) (k : Vertex K) :
    ∃ v : Edge (A.app _ k) X, v.edge = R.val.app _ (vertical k) := by
  refine ⟨Edge.mk (R.val.app _ (vertical k)) ?_ ?_,rfl⟩
  · have w := (NatTrans.naturality_apply R.val (SimplexCategory.δ (1 : Fin 2)).op (vertical k)).symm
    refine w.trans ((atLow (pull (vertical k) (SimplexCategory.δ 1)) R (fun a => by change Fin 1 at a; rw [Fin.eq_zero a]; rfl)).trans ?_)
    apply congrArg (A.app _)
    exact ConcreteCategory.congr_hom (K.δ_comp_σ_succ (i := (0 : Fin 1))) k
  · have w := (NatTrans.naturality_apply R.val (SimplexCategory.δ (0 : Fin 2)).op (vertical k)).symm
    refine w.trans ((atHigh (pull (vertical k) (SimplexCategory.δ 0)) R (fun a => by change Fin 1 at a; rw [Fin.eq_zero a]; rfl)).trans ?_)
    change Spaces.map (⦋0⦌.const ⦋0⦌ 0).op X = X
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ by ext t : 3; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm,
      op_id,Spaces.map_id]
    rfl

def extract {B : SSet.{u}} (f : Δ[1] ⊗ Δ[0] ⟶ B) : Δ[1] ⟶ B :=
  lift (𝟙 _) (SSet.const (stdSimplex.const 0 0 _)) ≫ f

lemma extract_named {B : SSet.{u}} (f : Δ[1] ⊗ Δ[0] ⟶ B) :
    SSet.yonedaEquiv (curry f) = Named (extract f) := by
  have w : curry f = toUnit _ ≫ name (extract f) := by
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,name,uncurry_curry,extract]
    have eq : (Δ[1] : SSet.{u}) ◁ toUnit Δ[0] ≫ (ρ_ _).hom ≫
        lift (𝟙 _) (SSet.const (stdSimplex.const 0 0 _)) = 𝟙 (Δ[1] ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc,← Category.assoc,Category.assoc _ _ (lift _ _),eq,Category.id_comp]
  rw [w]
  rfl

abbrev longFlag := admissible_image (SimplexCategory.δ (1 : Fin 3))
  (MotMappingEnriched.edgeFlag ⦋0⦌)
abbrev moving := Mark.ok (preFlag longFlag (⦋1⦌.const ⦋0⦌ 0)) (𝟙 ⦋1⦌)

lemma moving_eq : Mark.add ((imageFlag (SimplexCategory.δ (1 : Fin 3))
    (m := ⦋0⦌) (fun _ => Set.univ)) ∘ (⦋1⦌.const ⦋0⦌ 0).toOrderHom) (𝟙 ⦋1⦌) =
    fun t => {z | z = 0 ∨ z = 2 ∨ 0 < t} := by
  funext i
  ext x
  rw [Mark.mem (preFlag longFlag (⦋1⦌.const ⦋0⦌ 0))]
  change ((∃ y : Fin 2, y ∈ (Set.univ : Set (Fin 2)) ∧
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom y = x) ∨ 0 < i ∧ 0 ≤ x ∧ x ≤ 2) ↔
    x = 0 ∨ x = 2 ∨ 0 < i
  simp only [Set.mem_univ,true_and]
  change Fin 2 at i
  change Fin 3 at x
  fin_cases i <;> fin_cases x <;> decide

lemma track_run (P : CoherentSimplex KanComplex.{u} false ⦋2⦌) (r : Vertex (P.ob 0).val) :
    SSet.yonedaEquiv (track P r) =
    row P moving ((P.ob 0).val.map (⦋1⦌.const ⦋0⦌ 0).op r) := by
  have h : Admissible (n := ⦋2⦌) (m := ⦋1⦌) 0 2 (fun t => {z | z = 0 ∨ z = 2 ∨ 0 < t}) :=
    moving_eq ▸ moving
  exact congrFun (eq_of_heq (row_congr (X := P) h moving rfl rfl rfl moving_eq.symm)) _


lemma markedFace (k : Vertex K) :
    (diag K).app _ (vertical k) =
      (K ⊗ J).map (SimplexCategory.δ 1).op (markedInput k) := by
  apply Prod.ext
  · change K.map (SimplexCategory.σ 0).op k =
      K.map (SimplexCategory.δ (1 : Fin 3)).op (K.map (⦋2⦌.const ⦋0⦌ 0).op k)
    rw [← ConcreteCategory.comp_apply,← K.map_comp,← op_comp]
    have w : SimplexCategory.δ (1 : Fin 3) ≫ ⦋2⦌.const ⦋0⦌ 0 =
        SimplexCategory.σ (0 : Fin 1) := by
      ext x : 3
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [w]
  · rfl

include hG in
lemma sourceMark (k : Vertex K) :
    (marked T k).ob 0 = (A.app _ k).ob 0 := by
  have v : G.val.app _ (vertical k) = (marked T k).restrict (SimplexCategory.δ 1) := by
    refine Eq.trans ?_ (NatTrans.naturality_apply T (SimplexCategory.δ (1 : Fin 3)).op
      (markedInput k))
    rw [hG]
    exact congrArg (T.app _) (markedFace k)
  obtain ⟨a,ha⟩ := verticalEdge G k
  exact (congrArg (fun r : Spaces _⦋1⦌ => r.ob 0) (ha.trans v)).symm.trans
    (congrArg (fun t : Vertex Spaces => t.ob 0) a.src_eq)

abbrev markedTime (k : Vertex K) (p : Obj X ⟶ Obj Y) :
    ∀ x, Limit.Decoration.tick (Mark.pointAt k (diagram hH hG p)).1 x = 1 ↔ x = 2 :=
  (show ∀ x : Fin 3, (SimplexCategory.σ 0).toOrderHom x = 1 ↔ x = 2 by decide)

abbrev dataAt (k : Vertex K) (p : Obj X ⟶ Obj Y) :=
  push (Mark.start (Obj Y)) (Mark.pointAt k (diagram hH hG p)).2

lemma valueAt (k : Vertex K) (p : Obj X ⟶ Obj Y)
    (d : K ⊗ J ⟶ total (up (pathsObj Y).val))
    (hd : d.app _ (markedInput k) = (⟨_,Mark.liftData (dataAt hH hG k p)
      (markedTime hH hG k p)⟩ : Decor _ _))
    (R : PathLeg A Y) (hr : Reads R d)
    (v : Edge (A.app _ k) (vertex (pathsObj Y))) (hv : v.edge = R.val.app _ (vertical k)) :
    HEq (fun x => (action v).app (op ⦋0⦌) x)
      (fun y => (Mark.value (dataAt hH hG k p) longFlag rfl rfl y).down) := by
  have u : d.app _ ((diag K).app _ (vertical k)) = (total _).map
      (SimplexCategory.δ (1 : Fin 3)).op
      (⟨_,Mark.liftData (dataAt hH hG k p) (markedTime hH hG k p)⟩ : Decor _ _) := by
    rw [markedFace,NatTrans.naturality_apply,hd]; rfl
  let h := MotMappingEnriched.edgeFlag ⦋0⦌
  have i : Limit.Decoration.tick (d.app _ ((diag K).app _ (vertical k))).1 0 = 0 := by
    rw [u]; rfl
  have j : Limit.Decoration.tick (d.app _ ((diag K).app _ (vertical k))).1 1 = 1 := by
    rw [u]; rfl
  refine (run_edge v ⦋0⦌).symm.trans ((row_congr h h hv rfl rfl rfl).trans
    ((readCross_heq (vertical k) R h rfl rfl).symm.trans
      ((hr (vertical k) h rfl rfl i j).trans ?_)))
  have aux {U V W : Type u} {f : U → ULift.{u+1} W} {g : V → ULift.{u+1} W}
      (e : HEq f g) (w : U = V) :
      HEq (fun x => (f x).down) (fun x => (g x).down) := by subst V; cases e; rfl
  exact aux (get_eq u h h rfl rfl rfl i j rfl rfl)
    (congrArg (fun t : Decor (up (pathsObj Y).val) ⦋1⦌ => (t.1.1.ob 0).val.obj (op ⦋0⦌)) u)


lemma path_eq {B C : SSet.{u}} (e : B = C) (p : Δ[1] ⟶ B) (q : Δ[1] ⟶ C)
    (h : HEq (SSet.yonedaEquiv p) (SSet.yonedaEquiv q)) : HEq p q := by
  subst C
  exact heq_of_eq (SSet.yonedaEquiv.injective (eq_of_heq h))

lemma send_eq {U V W Z : Space.{u}} (a : U = W) (b : V = Z)
    (f : Row U V ⦋1⦌) (g : Row W Z ⦋1⦌) (e : HEq f g)
    (x : Vertex U.val) (y : Vertex W.val) (h : HEq x y) :
    HEq (f (U.val.map (⦋1⦌.const ⦋0⦌ 0).op x)) (g (W.val.map (⦋1⦌.const ⦋0⦌ 0).op y)) := by
  subst W Z; cases e; cases h; rfl

lemma transport {U V : Type u} (e : U = V) (x : U) : ∃ y : V, HEq y x := by
  subst V; exact ⟨x,HEq.rfl⟩

lemma pointEq {U V W : Type u} (e : U = V) (f : U → W) (g : V → W)
    (h : HEq f g) (x : U) (y : V) (w : HEq y x) : f x = g y := by
  subst V; cases h; cases w; rfl

lemma atMark (k : Vertex K) (p : Obj X ⟶ Obj Y)
    (v : Edge (A.app _ k) (vertex (pathsObj Y)))
    (hv : HEq (fun x => (action v).app (op ⦋0⦌) x)
      (fun y => (Mark.value (dataAt hH hG k p) longFlag rfl rfl y).down))
    (x : Vertex (Obj (A.app _ k))) :
    ∃ (r : Vertex ((marked T k).ob 0).val) (l : Δ[1] ⟶ Obj Y),
      HEq r x ∧ HEq l (track (marked T k) r) ∧ (action v).app _ x = Named l := by
  let S := fromT T H G hH hG
  let z := atTri (markedInput k)
  have w : S.val.app _ z = marked T k := fromT_app hH hG (markedInput k)
  have a : obj (base H) z 0 = (marked T k).ob 0 :=
    (lowEndpoint z S (a := 0) rfl).symm.trans
      (congrArg (fun t : Spaces _⦋2⦌ => t.ob 0) w)
  have b : Y.ob 0 = (marked T k).ob 2 :=
    (highEndpoint z S (a := 2) rfl).symm.trans
      (congrArg (fun t : Spaces _⦋2⦌ => t.ob 2) w)
  have c := sourceMark hG k
  obtain ⟨r,hr⟩ := transport (congrArg (fun t : Space => Vertex t.val) c.symm) x
  obtain ⟨y,hy⟩ := transport (congrArg (fun t : Space => Vertex t.val) a.symm) r
  let D := dataAt hH hG k p
  let l := extract (Mark.path D longFlag rfl rfl y)
  refine ⟨r,l,hr,path_eq (congrArg Subtype.val b) _ _ ?_,?_⟩
  · refine HEq.trans ?_ (heq_of_eq (track_run (marked T k) r).symm)
    exact send_eq a b ((decode S).send z moving rfl rfl) (row (marked T k) moving)
      ((readCross_heq z S moving rfl rfl).trans (row_congr moving moving w rfl rfl rfl)) y r hy
  · exact (pointEq (congrArg (fun t : Space => Vertex t.val) (a.trans c).symm)
      _ _ hv x y (hy.trans hr)).trans (extract_named _)

end Square

open Square in
theorem triangle : FilteredTriangle.Expected.triangle.{u} := by
  intro K _ A X Y T h H G hH hG he k x
  have : (Obj Y).KanComplex := (Y.ob 0).property
  obtain ⟨d,hd,hk⟩ := Mark.extend k (diagram hH hG (FilteredTriangle.action h))
    (markedTime hH hG k _) (saturation hH hG h he k) (agree hH hG h he)
  obtain ⟨R,hr⟩ := restrictRows H (pathsObj Y) (diag K ≫ d)
    (fun z => diagShape hH hG _ d hd z)
  have read : Reads R d := hr
  obtain ⟨v,hv⟩ := verticalEdge R k
  obtain ⟨r,p,er,ep,w⟩ := atMark hH hG k (FilteredTriangle.action h) v
    (valueAt hH hG k _ d hk R read v hv) x
  refine ⟨vertex (pathsObj Y),rfl,R,?_,?_,v,r,p,hv,er,ep,w⟩
  · apply (decode_same _ _ _ _).mpr
    intro n z a b m s t i j y
    exact (ends_at hH hG _ d hd R read z t i j y).1
  · apply (decode_same _ _ _ _).mpr
    intro n z a b m s t i j y
    exact (ends_at hH hG _ d hd R read z t i j y).2

end GeoVolumeTwo.MotFilteredTriangle

