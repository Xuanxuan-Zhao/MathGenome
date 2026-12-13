import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberSeed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberFrames

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification.Frames.Seed
open Mot MotDay.Core Cone Initial MotDayPowerTransport MotDay.Operations MotMappingCore.LongHom
variable {n m l : SimplexCategory} {C : SSet.{v}} [C.Quasicategory]
  {D : SymmetricMonoidal.{v}} {c : Coordinates D C} {x : Chain.{v} n}
  {P : Partial c x} {z : Piece.{v} m} {α : m ⟶ n}
  {a b j : Mot.Index m} {s : Mot.Flag m l}

lemma subdomain (d : Domain z α s) {t : Mot.Flag m l} (w : ∀ r, t r ⊆ s r) :
    Domain z α t := by
  obtain ⟨p,f,k⟩ := d
  exact ⟨p,fun r i h => f r i (w r h),k⟩

lemma preDomain (d : Domain z α s) {q} (f : q ⟶ l) :
    Domain z α (s ∘ f.toOrderHom) := by
  obtain ⟨p,g,k⟩ := d
  exact ⟨p,fun r => g _,k⟩

structure Split (z : Piece.{v} m) (α : m ⟶ n) (a b : Mot.Index m) (s : Mot.Flag m l) where
  j : Mot.Index m
  mem : ∀ t, j ∈ s t
  left : Domain z α (part s a j)
  right : Domain z α (part s j b)

namespace Split
variable (d : Split z α a b s)
def pre {q} (f : q ⟶ l) : Split z α a b (s ∘ f.toOrderHom) :=
  ⟨d.j,fun _ => d.mem _,preDomain d.left f,preDomain d.right f⟩

lemma lhs (h : Admissible a b s) : Admissible a d.j (part s a d.j) :=
  part_ok h.1 (fun t => (h.2 t).1) d.mem ((h.2 0).2.2 (d.mem 0)).1
lemma rhs (h : Admissible a b s) : Admissible d.j b (part s d.j b) :=
  part_ok h.1 d.mem (fun t => (h.2 t).2.1) ((h.2 0).2.2 (d.mem 0)).2

def start (h : Admissible a b s) (w : Domain z α s) : Split z α a b s :=
  ⟨a,fun t => (h.2 t).1,subdomain w (fun _ _ e => e.1),subdomain w (fun _ _ e => e.1)⟩

variable (F : Faces P) (e : Fits x z α) (h : Admissible a b s)

def action : Family l (power C (z.1.obj a).size) (power C (z.1.obj b).size) :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _) (F.act e (d.lhs h) d.left) ≫
    F.act e (d.rhs h) d.right

lemma eval (y) : run (d.action F e h) y =
    run (F.act e (d.rhs h) d.right) (run (F.act e (d.lhs h) d.left) y) := rfl

lemma ordered (u : Split z α a b s) (le : d.j ≤ u.j) (y) :
    run (d.action F e h) y = run (u.action F e h) y := by
  have ad := part_ok h.1 d.mem u.mem le
  have dom : Domain z α (part s d.j u.j) :=
    subdomain u.left (fun t i hi =>
      ⟨hi.1,((h.2 t).2.2 hi.1).1,hi.2.2⟩)
  rw [eval,eval,F.comp e ad (u.rhs h) (d.rhs h) dom u.right d.right
    (part_join s le ((h.2 0).2.2 (u.mem 0)).2),
    F.comp e (d.lhs h) ad (u.lhs h) d.left dom u.left
    (part_join s ((h.2 0).2.2 (d.mem 0)).1 le)]

lemma same (u : Split z α a b s) (y) :
    run (d.action F e h) y = run (u.action F e h) y :=
  (le_total d.j u.j).elim (fun w => d.ordered F e h u w y)
    (fun w => (u.ordered F e h d w y).symm)

lemma agrees (w : Domain z α s) (y) :
    run (d.action F e h) y = run (F.act e h w) y := by
  rw [eval]
  symm
  apply F.comp
  intro t
  rw [← part_join s ((h.2 0).2.2 (d.mem 0)).1 ((h.2 0).2.2 (d.mem 0)).2]
  exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm

lemma nat {q} (f : q ⟶ l) (g : Admissible a b (s ∘ f.toOrderHom)) :
    (d.pre f).action F e g = (stdSimplex.map f ▷ _) ≫ d.action F e h := by
  unfold action
  erw [F.natural e (d.lhs h) d.left f ((d.pre f).lhs g) (d.pre f).left,
      F.natural e (d.rhs h) d.right f ((d.pre f).rhs g) (d.pre f).right]
  rfl

lemma core : CoreFamily (d.action F e h) := by
  intro f y
  have g : Admissible a b (s ∘ f.toOrderHom) :=
    ⟨h.1.comp f.toOrderHom.monotone,fun t => h.2 _⟩
  have eq : (stdSimplex.map f).app (op ⦋1⦌) (stdSimplex.objEquiv.{v}.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm f := by
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ f) = _
    rw [Category.id_comp]
  rw [← eq]
  change MotMappingCore.Pointwise.Good (run ((stdSimplex.map f ▷ _) ≫ d.action F e h)
    ((power C (z.1.obj a).size).σ 0 y))
  rw [← d.nat F e h f g,eval]
  exact MotCategoriesQuasi.runGood _ (F.inv e _ _) _ (F.inv e _ _ (𝟙 _) y)

lemma unique (u : Split z α a b s) :
    d.action F e h = u.action F e h := by
  ext i w
  obtain ⟨t,y⟩ := w
  obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  have g : Admissible a b (s ∘ f.toOrderHom) :=
    ⟨h.1.comp f.toOrderHom.monotone,fun t => h.2 _⟩
  have r := (d.pre f).same F e g (u.pre f) y
  rw [d.nat F e h f g,u.nat F e h f g] at r
  have eq : (stdSimplex.map f).app i (stdSimplex.objEquiv.{v}.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm f := by
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ f) = _
    rw [Category.id_comp]
  rw [← eq]
  exact r
end Split

lemma omitLabel (h : Admissible a b s) (i : Mot.Index n)
    (w : ∀ t, ∀ j ∈ s t, OnRight z j → α.toOrderHom j ≠ i) : Domain z α s := by
  obtain ⟨r,hr,hs⟩ := retractFlag h
  refine ⟨r,hr,?_⟩
  by_contra u
  obtain ⟨j,hj,ej⟩ := Matching.unknown_covers u i
  obtain ⟨t,ht⟩ := hs j
  exact w t _ ht hj ej

variable (x) (o : Fin (x.obj (last n)).size)
local notation "N" => ⦋n.len+1⦌
local notation "I" => Fin.succ (0 : Mot.Index n)
local notation "B" => Fin.succ (last n)

lemma testOmit {a b : Mot.Index N} {s : Mot.Flag N l} (h : Admissible a b s)
    {j : Mot.Index N} (hj : 0 < j) (w : ∀ t, j ∉ s t) :
    Domain (test x o) (lower n) s := by
  apply omitLabel h ((lower n).toOrderHom j)
  intro t i hi ri eq
  have ne : i ≠ 0 := by
    rintro rfl
    exact (show (0 : Fin 2) ≠ 1 by decide) ri
  have ij : i = j := by
    apply Fin.ext
    have v := congrArg Fin.val eq
    change i.val - 1 = j.val - 1 at v
    have ii : i.val ≠ 0 := fun h => ne (Fin.ext h)
    have jj : j.val ≠ 0 := fun h => hj.ne (Fin.ext h.symm)
    omega
  exact w t (ij ▸ hi)

lemma cutSplit {a : Mot.Index N} {s : Mot.Flag N l} (h : Admissible a B s)
    {j : Mot.Index N} (hj : I < j) (jb : j < B) (w : ∀ t, j ∈ s t) :
    Nonempty (Split (test x o) (lower n) a B s) := by
  have aj := ((h.2 0).2.2 (w 0)).1
  refine ⟨⟨j,w,?_,?_⟩⟩
  · exact testOmit x o (part_ok h.1 (fun t => (h.2 t).1) w aj)
      (show 0 < B from Fin.succ_pos _) (fun _ h => jb.not_ge h.2.2)
  · exact testOmit x o (part_ok h.1 w (fun t => (h.2 t).2.1) jb.le)
      (show 0 < I from Fin.succ_pos _) (fun _ h => hj.not_ge h.2.1)

lemma outerSplit {s : Mot.Flag N l} (h : Admissible 0 B s)
    (w : KnownExceptCut 0 B I s) :
    Nonempty (Split (test x o) (lower n) 0 B s) := by
  obtain ⟨j,hj,jb,v|⟨ne,v⟩⟩ := w
  · exact ⟨Split.start h (testOmit x o h hj v)⟩
  · exact cutSplit x o h (lt_of_le_of_ne (by exact hj) ne.symm) jb v

lemma rightSplit {s : Mot.Flag N l} (h : Admissible I B s)
    (w : ∃ j, I < j ∧ j < B ∧ ((∀ t, j ∉ s t) ∨ ∀ t, j ∈ s t)) :
    Nonempty (Split (test x o) (lower n) I B s) := by
  obtain ⟨j,hj,jb,v|v⟩ := w
  · exact ⟨Split.start h (testOmit x o h ((Fin.succ_pos _).trans hj) v)⟩
  · exact cutSplit x o h hj jb v

variable {x}
open Mot.SmallCategories MotMappingCore.Pointwise


lemma compInvariant {p q r : ℕ} {T : SSet.{v}} (v₀ : Vertex C)
    (φ : Fin p → Option (Fin q)) (ψ : Fin q → Option (Fin r)) (i : Fin r)
    (f : T ⊗ power C p ⟶ power C q) (g : T ⊗ power C q ⟶ C)
    (hf : ∀ j, Bridge.Invariant φ j (f ≫ entry C q j))
    (hg : Bridge.Invariant ψ i g) :
    Bridge.Invariant (fun x => (φ x).bind ψ) i
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _) f ≫ g) := by
  intro k u v huv
  obtain ⟨d,hd⟩ := Bridge.invariant_factor ψ i v₀ hg
  have eq : (T ◁ reindex C u.pick) ≫ f ≫ select C ψ i =
      (T ◁ reindex C v.pick) ≫ f ≫ select C ψ i := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro y
    funext j
    exact ConcreteCategory.congr_hom (congr_app
      (hf (Bridge.position ψ i j) k u v
        (Bridge.cut ψ i φ _ (Bridge.position_mem ψ i j) huv)) l) y
  rw [hd]
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro y
  exact congrArg (fun t => d.app l (y.1,t)) (ConcreteCategory.congr_hom (congr_app eq l) y)

lemma Split.invariant (d : Split z α a b s) (F : Faces P) (e : Fits x z α)
    (h : Admissible a b s) (ha : OnRight z a) (ab : a ≤ b) (i : Fin (z.1.obj b).size) :
    Bridge.Invariant (z.1.map (homOfLE ab)) i (d.action F e h ≫ entry C _ i) := by
  have aj := ((h.2 0).2.2 (d.mem 0)).1
  have jb := ((h.2 0).2.2 (d.mem 0)).2
  have hj : OnRight z d.j :=
    le_antisymm (Fin.le_last _) (ha ▸ (stdSimplex.asOrderHom z.2).monotone aj)
  erw [show homOfLE ab = homOfLE aj ≫ homOfLE jb from Subsingleton.elim _ _,Functor.map_comp]
  exact compInvariant (baseVertex c) (z.1.map (homOfLE aj)) (z.1.map (homOfLE jb)) i
    (F.act e (d.lhs h) d.left) (F.act e (d.rhs h) d.right ≫ entry C _ i)
    (F.invariant e _ _ ha aj) (F.invariant e _ _ hj jb i)

lemma encodeCore {A : SSet.{v}} (f : Family l A C) (h : CoreFamily f) :
    encode f ∈ (Mot.SmallCategories.core (Mapping A C)).obj (op l) := by
  intro e
  apply detect
  intro y
  let q := MonoidalClosed.curry ((β_ _ _).hom ≫ f)
  have eq : (Mapping A C).map e.op (encode f) =
      q.app _ (stdSimplex.objEquiv.symm e) := by
    have w := NatTrans.naturality_apply q e.op (stdSimplex.objEquiv.symm (𝟙 l))
    change q.app _ (stdSimplex.objEquiv.symm (e ≫ 𝟙 l)) = _ at w
    rw [Category.comp_id] at w
    exact w.symm
  rw [eq,MotCategoriesQuasi.evalParam]
  unfold q
  rw [MonoidalClosed.uncurry_curry]
  exact h e y
def panel (F : Faces P) (e : Fits x z α) (K : (cube.{v} a b).Subcomplex)
    (d : ∀ l (w : K.toSSet.obj (op l)), Nonempty (Split z α a b w.val.down.val))
    (i : Fin (z.1.obj b).size) : K.toSSet ⟶ Bridge.Ops (power C (z.1.obj a).size) C where
  app l := ↾fun w => ⟨encode (((d _ w).some.action F e w.val.down.property) ≫ entry C _ i), by
    apply encodeCore
    intro f y
    exact good_map (entry C _ i) ((d _ w).some.core F e w.val.down.property f y)⟩
  naturality := by
    intro l q f
    apply ConcreteCategory.hom_ext
    intro w
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family (power C (z.1.obj a).size) C q.unop)
    change family (encode _) = family ((Mapping _ _).map f (encode _))
    rw [family_encode]
    let u := (d l.unop w).some
    let g := (K.toSSet.map f w).val.down.property
    refine Eq.trans ?_ (family_natural
      (encode (u.action F e w.val.down.property ≫ entry C _ i)) f.unop).symm
    rw [family_encode,← Category.assoc,← u.nat F e w.val.down.property f.unop g]
    exact congrArg (fun p => p ≫ entry C _ i)
      ((d _ (K.toSSet.map f w)).some.unique F e g (u.pre f.unop))

lemma Split.union (d : Split z α a b s) (F : Faces P) (e : Fits x z α)
    (h : Admissible a b s) {t u : Mot.Flag m l}
    (g : Admissible a j t) (k : Admissible j b u)
    (dt : Domain z α t) (du : Domain z α u)
    (w : ∀ r, s r = t r ∪ u r) (y) :
    run (d.action F e h) y = run (F.act e k du) (run (F.act e g dt) y) := by
  obtain ⟨rfl,rfl⟩ := parts_of_union g k w
  have mem : ∀ r, j ∈ s r := fun r => (k.2 r).1.1
  exact d.same F e h ⟨j,mem,dt,du⟩ y

open Tests
variable (F : Faces P) (o : Fin (x.obj (last n)).size)

abbrev te := fits_prepend x (Bridge.inclusion (composite x) o)

lemma fixedEdge {A A' T T' : SSet.{v}} (a : A = A') (b : T = T')
    {f : A ⟶ T} {g : A' ⟶ T'} (w : HEq f g) :
    HEq (CartesianMonoidalCategory.snd (stdSimplex.obj l) _ ≫ f)
      (CartesianMonoidalCategory.snd (stdSimplex.obj l) _ ≫ g) := by
  subst A' T'
  cases w
  rfl

lemma initialEdge (d : Domain (test x o) (lower n) (firstFlag n l)) :
    F.act (te o) (first_ok n l) d = CartesianMonoidalCategory.snd _ _ ≫
      Bridge.sectionMap (composite x) o c := by
  let p := Tests.first n
  let q := Prism.map p.op (test x o)
  let h := (te o).pre p
  have k : Matching.Known q (p ≫ lower n) := by
    left
    intro i j u hi
    have w : i = 1 := by
      fin_cases i
      · exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) hi)
      · rfl
    have wj : j = i := le_antisymm (by rw [w]; exact Fin.le_last _) u
    subst j
    exact ⟨rfl,q.1.map_id i⟩
  let W := P.get _ q _ h k
  have edge : HEq (edgeFunctor W) (Bridge.sectionMap (composite x) o c) :=
    P.mixed _ _ _ _ rfl rfl
  have g : Admissible 0 1 (full ∘ (toZero l).toOrderHom) :=
    ⟨monotone_const,fun _ => full_adm.2 0⟩
  have b : Domain q (p ≫ lower n) (full ∘ (toZero l).toOrderHom) :=
    ⟨𝟙 _,fun _ _ _ => rfl,k.pre _⟩
  refine Eq.trans (F.restrict (te o) p g b d).symm ?_
  apply eq_of_heq
  refine (F.prescribed h g b (𝟙 _) (fun _ _ _ => rfl) (k.pre _)).trans ?_
  have eq : P.get _ _ _ (h.pre (𝟙 _)) (k.pre _) = W.restrict (𝟙 _) :=
    P.nat _ _ _ _ _ _ _
  rw [eq]
  have val : W.act 0 1 _ _ g = CartesianMonoidalCategory.snd _ _ ≫ edgeFunctor W := by
    refine (W.natural _ _ _ _ full_adm _ (toZero l) g).trans ?_
    unfold edgeFunctor
    rw [← Category.assoc]
    congr 1
  have idflag : imageFlag (𝟙 ⦋1⦌) (full ∘ (toZero l).toOrderHom) =
      full ∘ (toZero l).toOrderHom := fix_image (fun _ _ _ => rfl)
  change HEq (W.act 0 1 _ _ (admissible_image (𝟙 _) g)) _
  refine (heq_of_eq (congrArg (fun w : {s : Mot.Flag ⦋1⦌ l // Admissible 0 1 s} => W.act 0 1 l w.val w.property)
    (show (⟨_,admissible_image (𝟙 ⦋1⦌) g⟩ : {s : Mot.Flag ⦋1⦌ l // Admissible 0 1 s}) = ⟨_,g⟩ from Subtype.ext idflag))).trans ?_
  exact (heq_of_eq val).trans (fixedEdge (P.objects _ _ _ _ _ 0) (P.objects _ _ _ _ _ 1) edge)

lemma edgeBound {i : Mot.Index N} {t : Mot.Index l} (w : i ∈ firstFlag n l t) :
    i = 0 ∨ i = I := by
  obtain ⟨k,_,rfl⟩ := w
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma insert_eq {j : Mot.Index N} {s : Mot.Flag N l} (h : Admissible I j s) (t) :
    insert 0 (s t) = firstFlag n l t ∪ s t := by
  ext i
  refine ⟨?_,?_⟩
  · rintro (rfl|v)
    · exact Or.inl (((first_ok n l).2 t).1)
    · exact Or.inr v
  · rintro (v|v)
    · rcases edgeBound v with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (h.2 t).1
    · exact Or.inr v

lemma prefixEval (ib : I < B) {s u : Mot.Flag N l} (h : Admissible I B s)
    (g : Admissible 0 B u) (eq : ∀ t, u t = insert 0 (s t))
    (w : ∃ j, I < j ∧ j < B ∧ ((∀ t, j ∉ s t) ∨ ∀ t, j ∈ s t))
    (d : Split (test x o) (lower n) I B s)
    (p : Split (test x o) (lower n) 0 B u) (y) :
    run (p.action F (te o) g) y =
    run (d.action F (te o) h) ((Bridge.sectionMap (composite x) o c).app _ y) := by
  have b := testOmit x o (first_ok n l) (Fin.succ_pos (last n)) (by
    intro t ht
    rcases edgeBound ht with e|e
    · exact (Fin.succ_pos _).ne e.symm
    · exact ib.ne e.symm)
  obtain ⟨j,hj,jb,v|v⟩ := w
  · have ds := testOmit x o h ((Fin.succ_pos _).trans hj) v
    erw [p.union F (te o) g (first_ok n l) h b ds (fun t => (eq t).trans (insert_eq h t)),
      initialEdge,d.agrees F (te o) h ds]
    rfl
  · have a := part_ok h.1 (fun t => (h.2 t).1) v hj.le
    have r := part_ok h.1 v (fun t => (h.2 t).2.1) jb.le
    have da := testOmit x o a (Fin.succ_pos (last n)) (fun _ h => jb.not_ge h.2.2)
    have dr := testOmit x o r (Fin.succ_pos (0 : Mot.Index n)) (fun _ h => hj.not_ge h.2.1)
    have m := merge_ok (first_ok n l) a
    have dm := testOmit x o m (Fin.succ_pos (last n))
      (fun t ht => jb.not_ge ((m.2 t).2.2 ht).2)
    have join (t) : s t = part s I j t ∪ part s j B t := by
      rw [← part_join s hj.le jb.le]
      exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm
    have join' (t) : u t = merge (firstFlag n l) (part s I j) t ∪ part s j B t := by
      rw [eq,insert_eq h,join]
      exact (Set.union_assoc _ _ _).symm
    erw [p.union F (te o) g m r dm dr join',d.union F (te o) h a r da dr join,
      F.comp (te o) (first_ok n l) a m b da dm (fun _ => rfl),initialEdge]
    rfl

def outerPanel : (outerBox 0 B I : SSet) ⟶
    Bridge.Ops (power C (arity (composite x) o)) C :=
  panel F (te o) (outerBox 0 B I) (fun _ w => outerSplit x o w.val.down.property w.property) o

def rightPanel : (boundary I B : SSet) ⟶ Bridge.Ops (power C (x.obj 0).size) C :=
  panel F (te o) (boundary I B) (fun _ w => rightSplit x o w.val.down.property w.property) o

lemma rightLocal : Bridge.Local (composite x) o (rightPanel F o) := by
  intro l w
  let d := (rightSplit x o w.val.down.property w.property).some
  change Bridge.Invariant _ _ (family (encode (d.action F (te o) w.val.down.property ≫ entry C _ o)))
  rw [family_encode]
  exact d.invariant F (te o) _ rfl (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)) o

lemma prefixAgree (ib : I < B) :
    prefixBoundary (Fin.succ_pos (0 : Mot.Index n)) ≫ outerPanel F o =
      rightPanel F o ≫ Bridge.pre (Bridge.sectionMap (composite x) o c) C := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro w
  apply Subtype.ext
  apply Function.LeftInverse.injective (@encode_family (power C (arity (composite x) o)) C l.unop)
  let v := (prefixBoundary (Fin.succ_pos (0 : Mot.Index n)) (b := B)).app l w
  let d := (rightSplit x o w.val.down.property w.property).some
  let p := (outerSplit x o v.val.down.property v.property).some
  refine Eq.trans (family_encode (p.action F (te o) v.val.down.property ≫ entry C _ o)) ?_
  refine Eq.trans ?_ (Bridge.family_pre (Bridge.sectionMap (composite x) o c)
    ((rightPanel F o).app l w)).symm
  change _ = (_ ◁ _) ≫ family (encode (d.action F (te o) w.val.down.property ≫ entry C _ o))
  rw [family_encode]
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  rintro ⟨t,y⟩
  obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  let w' := (boundary I B).toSSet.map f.op w
  let v' := (outerBox 0 B I).toSSet.map f.op v
  have r := prefixEval F o ib w'.val.down.property v'.val.down.property (fun _ => rfl)
    w'.property (d.pre f) (p.pre f) y
  erw [p.nat F (te o) v.val.down.property f v'.val.down.property,
      d.nat F (te o) w.val.down.property f w'.val.down.property] at r
  have eq : (stdSimplex.map f).app q (stdSimplex.objEquiv.{v}.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm f := by
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ f) = _
    rw [Category.id_comp]
  rw [← eq]
  exact congrArg ((entry C _ o).app q) r

structure Slot (F : Faces P) (o : Fin (x.obj (last n)).size) where
  W : cube 0 B ⟶ Bridge.Ops (power C (arity (composite x) o)) C
  G : cube I B ⟶ Bridge.Ops (power C (x.obj 0).size) C
  outer : (outerBox 0 B I).ι ≫ W = outerPanel F o
  bd : (boundary I B).ι ≫ G = rightPanel F o
  sectionEq : addLeft (Fin.succ_pos (0 : Mot.Index n)) ≫ W =
    G ≫ Bridge.pre (Bridge.sectionMap (composite x) o c) C
  loc : Bridge.Local (composite x) o G

theorem fill (hc : Strict c) (ib : I < B) : Nonempty (Slot F o) := by
  obtain ⟨w,g,a,b,d,e⟩ := Bridge.fillOperation (composite x) o c hc
    (Fin.succ_pos _) ib (outerPanel F o) (rightPanel F o) (rightLocal F o) (prefixAgree F o ib)
  exact ⟨⟨w,g,a,b,d,e⟩⟩

lemma readCore {A : SSet.{v}} (w : (Bridge.Ops A C).obj (op l)) : CoreFamily (family w.val) := by
  intro e y
  let q := SSet.yonedaEquiv.symm w.val
  have eq : (Mapping A C).map e.op w.val =
      q.app _ (stdSimplex.objEquiv.symm e) := by
    have r := NatTrans.naturality_apply q e.op (stdSimplex.objEquiv.symm (𝟙 l))
    change q.app _ (stdSimplex.objEquiv.symm (e ≫ 𝟙 l)) =
      (Mapping A C).map e.op (SSet.yonedaEquiv q) at r
    rw [Category.comp_id,show SSet.yonedaEquiv q = w.val from Equiv.apply_symm_apply _ _] at r
    exact r.symm
  have r := good_map (MappingCore.evaluate C y) (show Good _ from w.property e)
  rw [eq,MotCategoriesQuasi.evalParam] at r
  exact r

def readCube {A : SSet.{v}} (w : cube a b ⟶ Bridge.Ops A C)
    (h : Admissible a b s) : Family l A C :=
  family (w.app _ ⟨⟨s,h⟩⟩).val

lemma readNat {A : SSet.{v}} (w : cube a b ⟶ Bridge.Ops A C)
    (h : Admissible a b s) {q} (f : q ⟶ l) (g : Admissible a b (s ∘ f.toOrderHom)) :
    readCube w g = (stdSimplex.map f ▷ _) ≫ readCube w h := by
  let z : (cube.{v} a b).obj (op l) := ⟨⟨s,h⟩⟩
  have r := NatTrans.naturality_apply w f.op z
  change family (w.app _ ((cube a b).map f.op z)).val = _
  rw [r]
  exact family_natural (w.app _ z).val f

lemma readPanel {K : (cube.{v} a b).Subcomplex} (e : Fits x z α)
    {d : ∀ l (w : K.toSSet.obj (op l)), Nonempty (Split z α a b w.val.down.val)}
    {i : Fin (z.1.obj b).size} {w : cube a b ⟶ Bridge.Ops (power C (z.1.obj a).size) C}
    (eq : K.ι ≫ w = panel F e K d i) (h : Admissible a b s)
    (k : ULift.up (⟨s,h⟩ : {t : Mot.Flag m l // Admissible a b t}) ∈ K.obj (op l)) :
    readCube w h = (d l ⟨_,k⟩).some.action F e h ≫ entry C _ i := by
  have r := ConcreteCategory.congr_hom (congr_app eq (op l)) ⟨_,k⟩
  let v : K.toSSet.obj (op l) := ⟨_,k⟩
  change family (((K.ι ≫ w).app (op l)) v).val = _
  rw [eq]
  exact family_encode _

variable (hx : ∀ Q, x ≠ Constant.chain Q n)
include hx in
lemma missingLabel (e : Fits x z α) (d : Domain z α s) (p : n ⟶ m)
    (r : ∀ i, OnRight z (p.toOrderHom i)) (q : p ≫ α = 𝟙 _) :
    ∃ i, ∀ t, p.toOrderHom i ∉ s t := by
  by_contra! w
  obtain ⟨u,f,k⟩ := d
  have eq : p ≫ u = p := by
    ext i
    obtain ⟨t,ht⟩ := w i
    exact congrArg Fin.val (f t _ ht)
  have kk := k.pre p
  change Matching.Known (Prism.map (p ≫ u).op z) ((p ≫ u) ≫ α) at kk
  rw [eq,q] at kk
  rcases kk with flat|⟨β,a,b⟩
  · have px : pull z.1 p = x := by
      rw [e _ p r,q]
      rfl
    have flat' : ∀ i j (l : i ≤ j), ∃ d : x.obj i = x.obj j, x.map (homOfLE l) = eqToHom d := by
      rw [← px]
      exact fun i j l => flat i j l (r i)
    apply hx (x.obj 0)
    refine CategoryTheory.Functor.ext (fun i => (flat' 0 i (Fin.zero_le _)).choose.symm) ?_
    intro i j f
    obtain ⟨d,h⟩ := flat' i j (leOfHom f)
    rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _,h]
    simp [Constant.chain]
    erw [eqToHom_trans]
  · exact b fun i => ⟨i,(a i (r i)).symm⟩

variable {i j k : Mot.Index n} {t u : Mot.Flag n l}
lemma shortDomain (h : Admissible i j t) (w : ¬(i = 0 ∧ j = last n)) :
    Domain (right x) (𝟙 _) t := by
  by_cases hi : i = 0
  · apply omitLabel h (last n)
    intro b a ha _ eq
    change a = last n at eq
    exact w ⟨hi,le_antisymm (Fin.le_last _) (eq ▸ ((h.2 b).2.2 ha).2)⟩
  · apply omitLabel h 0
    intro b a ha _ eq
    change a = 0 at eq
    exact hi (le_antisymm (eq ▸ ((h.2 b).2.2 ha).1) (Fin.zero_le _))

lemma shiftDomain (d : Domain (right x) (𝟙 _) t) (h : Admissible i j t)
    (hx : ∀ Q, x ≠ Constant.chain Q n) :
    Domain (test x o) (lower n) (imageFlag (shift n) t) := by
  obtain ⟨k,hk⟩ := missingLabel hx (fits x) d (𝟙 _) (fun _ => rfl) rfl
  apply testOmit x o (admissible_image (shift n) h) (Fin.succ_pos k)
  rintro b ⟨a,ha,e⟩
  exact hk b (Fin.succ_injective _ e ▸ ha)

variable (S : ∀ o, Slot F o)
def total (h : Admissible 0 (last n) t) : Family l (power C (x.obj 0).size)
    (power C (x.obj (last n)).size) :=
  collect fun o => readCube (S o).G (admissible_image (shift n) h)

def row (h : Admissible i j t) : Family l (power C (x.obj i).size) (power C (x.obj j).size) :=
  if w : i = 0 ∧ j = last n then by
    obtain ⟨rfl,rfl⟩ := w
    exact total F S h
  else F.act (fits x) h (shortDomain h w)

lemma rowTotal (h : Admissible 0 (last n) t) : row F S h = total F S h := by
  unfold row
  erw [dite_eq_left ⟨rfl,rfl⟩]

lemma Split.prescribed (d : Split z α a b s) (e : Fits x z α) (h : Admissible a b s)
    (v : Domain z α s) : d.action F e h = F.act e h v := by
  ext i w
  obtain ⟨t,y⟩ := w
  obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  have g : Admissible a b (s ∘ f.toOrderHom) :=
    ⟨h.1.comp f.toOrderHom.monotone,fun t => h.2 _⟩
  have r := (d.pre f).agrees F e g (preDomain v f) y
  rw [d.nat F e h f g,F.natural e h v f g (preDomain v f)] at r
  have eq : (stdSimplex.map f).app i (stdSimplex.objEquiv.{v}.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm f := by
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ f) = _
    rw [Category.id_comp]
  rw [← eq]
  exact r

include hx in
lemma rowKnown (h : Admissible i j t) (d : Domain (right x) (𝟙 _) t) :
    row F S h = F.act (fits x) h d := by
  by_cases w : i = 0 ∧ j = last n
  · obtain ⟨rfl,rfl⟩ := w
    rw [rowTotal]
    have aux (o) : readCube (S o).G (admissible_image (shift n) h) =
        F.act (fits x) h d ≫ entry C _ o := by
      obtain ⟨k,hk⟩ := missingLabel hx (fits x) d (𝟙 _) (fun _ => rfl) rfl
      have lo : 0 < k := lt_of_le_of_ne (Fin.zero_le _) (fun e => hk 0 (e ▸ (h.2 0).1))
      have hi : k < last n := lt_of_le_of_ne (Fin.le_last _) (fun e => hk 0 (e.symm ▸ (h.2 0).2.1))
      have om : ∀ r, k.succ ∉ imageFlag (shift n) t r := by
        rintro r ⟨a,ha,e⟩
        exact hk r (Fin.succ_injective _ e ▸ ha)
      have b := shiftDomain o d h hx
      have q := readPanel F (te o) (K := boundary I B)
        (d := fun _ w => rightSplit x o w.val.down.property w.property) (i := o)
        (S o).bd (admissible_image (shift n) h)
        ⟨k.succ,Fin.succ_lt_succ_iff.mpr lo,Fin.succ_lt_succ_iff.mpr hi,Or.inl om⟩
      refine q.trans ?_
      have e := F.restrict (te o) (shift n) h d b
      erw [Split.prescribed F _ _ _ b,← e]
      rfl
    exact congrArg collect (funext aux)
  · unfold row
    erw [dite_eq_right w]

lemma rowNat (h : Admissible i j t) {q} (f : q ⟶ l) (g : Admissible i j (t ∘ f.toOrderHom)) :
    row F S g = (stdSimplex.map f ▷ _) ≫ row F S h := by
  by_cases w : i = 0 ∧ j = last n
  · obtain ⟨rfl,rfl⟩ := w
    rw [rowTotal,rowTotal]
    exact congrArg collect (funext fun o => readNat (S o).G (admissible_image (shift n) h)
      f (admissible_image (shift n) g))
  · unfold row
    erw [dite_eq_right w,dite_eq_right w]
    exact F.natural _ _ _ _ _ _

lemma rowCore (h : Admissible i j t) : CoreFamily (row F S h) := by
  by_cases w : i = 0 ∧ j = last n
  · obtain ⟨rfl,rfl⟩ := w
    rw [rowTotal]
    intro f y
    apply good_power
    intro o
    exact readCore ((S o).G.app _ ⟨⟨_,admissible_image (shift n) h⟩⟩) f y
  · unfold row
    erw [dite_eq_right w]
    exact F.inv _ _ _

lemma rowInv (h : Admissible i j t) (v : i ≤ j) (p : Fin (x.obj j).size) :
    Bridge.Invariant (x.map (homOfLE v)) p (row F S h ≫ entry C _ p) := by
  by_cases w : i = 0 ∧ j = last n
  · obtain ⟨rfl,rfl⟩ := w
    rw [rowTotal]
    exact (S p).loc _ ⟨⟨_,admissible_image (shift n) h⟩⟩
  · unfold row
    erw [dite_eq_right w]
    exact F.invariant (fits x) h _ rfl v p

variable (pos : 0 < last n)
include pos in
lemma rowUnit (h : Admissible i i t) (y) : run (row F S h) y = y := by
  unfold row
  erw [dite_eq_right (show ¬ (i = 0 ∧ i = last n) from fun w => pos.ne (w.1.symm.trans w.2))]
  exact F.unit (fits x) h (shortDomain h (fun w => pos.ne (w.1.symm.trans w.2))) (fun b => Set.ext fun j =>
    ⟨fun hj => le_antisymm ((h.2 b).2.2 hj).2 ((h.2 b).2.2 hj).1,
      fun hj => (show j = i from hj).symm ▸ (h.2 b).1⟩) y

include hx pos in
lemma rowComp {r : Mot.Flag n l} (h : Admissible i j t) (g : Admissible j k u)
    (w : Admissible i k r) (e : ∀ b, r b = t b ∪ u b) (y) :
    run (row F S w) y = run (row F S g) (run (row F S h) y) := by
  by_cases a : i = j
  · subst i
    have eq : r = u := funext fun b => (e b).trans (Set.union_eq_right.mpr (by
      intro z hz
      rw [le_antisymm ((h.2 b).2.2 hz).2 ((h.2 b).2.2 hz).1]
      exact (g.2 b).1))
    subst r
    rw [rowUnit F S pos h]
  by_cases b : j = k
  · subst k
    have eq : r = t := funext fun b => (e b).trans (Set.union_eq_left.mpr (by
      intro z hz
      rw [le_antisymm ((g.2 b).2.2 hz).2 ((g.2 b).2.2 hz).1]
      exact (h.2 b).2.1))
    subst r
    rw [rowUnit F S pos g]
  have ij := lt_of_le_of_ne (ordered h) a
  have jk := lt_of_le_of_ne (ordered g) b
  have dt := shortDomain (x := x) h (fun q => jk.ne (le_antisymm jk.le (q.2.symm ▸ Fin.le_last k)))
  have du := shortDomain (x := x) g (fun q => ij.ne (le_antisymm ij.le (q.1.symm ▸ Fin.zero_le i)))
  rw [rowKnown F hx S h dt,rowKnown F hx S g du]
  by_cases v : i = 0 ∧ k = last n
  · obtain ⟨rfl,rfl⟩ := v
    rw [rowTotal]
    funext o
    have join (a) : imageFlag (shift n) r a = imageFlag (shift n) t a ∪ imageFlag (shift n) u a :=
      by simp only [imageFlag,e,Set.image_union]
    have mem (a) : j.succ ∈ imageFlag (shift n) r a :=
      ⟨j,by rw [e]; exact Or.inl (h.2 a).2.1,rfl⟩
    have q := readPanel F (te o) (K := boundary I B)
      (d := fun _ w => rightSplit x o w.val.down.property w.property) (i := o)
      (S o).bd (admissible_image (shift n) w)
      ⟨j.succ,Fin.succ_lt_succ_iff.mpr ij,Fin.succ_lt_succ_iff.mpr jk,Or.inr mem⟩
    have d1 := shiftDomain o dt h hx
    have d2 := shiftDomain o du g hx
    change run (readCube (S o).G (admissible_image (shift n) w)) y = _
    erw [q]
    have aux (d : Split (test x o) (lower n) I B (imageFlag (shift n) r)) :
        run (d.action F (te o) (admissible_image (shift n) w)) y =
        run (F.act (fits x) g du) (run (F.act (fits x) h dt) y) := by
      erw [d.union F (te o) _ (admissible_image (shift n) h) (admissible_image (shift n) g)
        d1 d2 join,← F.restrict (te o) (shift n) h dt d1,← F.restrict (te o) (shift n) g du d2]
      rfl
    exact congrArg (fun p => p o) (aux _)
  · rw [rowKnown F hx S w (shortDomain w v)]
    exact F.comp (fits x) h g w dt du (shortDomain w v) e y

def simplex (hx : ∀ Q, x ≠ Constant.chain Q n) (pos : 0 < last n) : Cone.Simplex.{v} n where
  ob i := ⟨power C (x.obj i).size,powerQuasi C _⟩
  act _ _ _ _ h := row F S h
  inv _ _ _ _ h _ := rowCore F S h
  natural _ _ _ _ h _ f g := rowNat F S h f g
  unit _ _ _ h _ := rowUnit F S pos h
  comp _ _ _ _ _ _ _ := rowComp F hx S pos

include hx in
lemma prescribedLong {s : Mot.Flag N l} (h : Admissible 0 B s)
    (d : Domain (test x o) (lower n) s) :
    readCube (S o).W h = F.act (te o) h d ≫ entry C _ o := by
  obtain ⟨k,hk⟩ := missingLabel hx (te o) d (shift n) (fun _ => rfl) rfl
  have hi : k < last n :=
    lt_of_le_of_ne (Fin.le_last _) (fun e => hk 0 (by subst k; exact (h.2 0).2.1))
  have q := readPanel F (te o) (K := outerBox 0 B I)
    (d := fun _ w => outerSplit x o w.val.down.property w.property) (i := o)
    (S o).outer h ⟨k.succ,Fin.succ_pos _,Fin.succ_lt_succ_iff.mpr hi,Or.inl hk⟩
  refine q.trans ?_
  erw [Split.prescribed F _ _ _ d]

lemma firstUnique {s : Mot.Flag N l} (h : Admissible 0 I s) : s = firstFlag n l := by
  funext r
  ext a
  constructor
  · intro ha
    have b : a.val ≤ 1 := ((h.2 r).2.2 ha).2
    rcases (show a = 0 ∨ a = I by
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with w|w
      · exact Or.inl (Fin.ext w)
      · exact Or.inr (Fin.ext w)) with rfl|rfl
    · exact ((first_ok n l).2 r).1
    · exact ((first_ok n l).2 r).2.1
  · intro ha
    rcases edgeBound ha with rfl|rfl
    · exact (h.2 r).1
    · exact (h.2 r).2.1

lemma firstLong {s u : Mot.Flag N l} (h : Admissible 0 I s)
    (g : Admissible 0 (last n) t) (w : Admissible 0 B u)
    (e : ∀ r, u r = s r ∪ imageFlag (shift n) t r) (y) :
    run (readCube (S o).W w) y = run (row F S g ≫ entry C _ o)
      ((Bridge.sectionMap (composite x) o c).app _ y) := by
  rw [rowTotal]
  have eq : u = fun r => insert 0 (imageFlag (shift n) t r) := by
    rw [firstUnique h] at e
    exact funext fun r => (e r).trans (insert_eq (admissible_image (shift n) g) r).symm
  subst u
  let z : (cube.{v} I B).obj (op l) := ⟨⟨_,admissible_image (shift n) g⟩⟩
  change run (family (((addLeft (Fin.succ_pos (0 : Mot.Index n)) ≫ (S o).W).app _ z).val)) y = _
  rw [(S o).sectionEq]
  exact congrArg (fun f => run f y) (Bridge.family_pre (Bridge.sectionMap (composite x) o c)
    ((S o).G.app _ z))

include hx pos in
lemma cutLong {s u : Mot.Flag N l} (h : Admissible 0 j.succ s)
    (g : Admissible j (last n) t) (w : Admissible 0 B u)
    (d : Domain (test x o) (lower n) s)
    (e : ∀ r, u r = s r ∪ imageFlag (shift n) t r) (y) :
    run (readCube (S o).W w) y = run (row F S g ≫ entry C _ o)
      (run (F.act (te o) h d) y) := by
  by_cases a : j = 0
  · subst j
    have eq := firstUnique h
    subst s
    rw [firstLong F o S h g w e]
    erw [initialEdge F o d]
    rfl
  have dt := shortDomain (x := x) g (fun v => a v.1)
  by_cases b : j = last n
  · subst j
    have eq : u = s := by
      funext r
      rw [e]
      apply Set.union_eq_left.mpr
      rintro i ⟨j,hj,rfl⟩
      rw [le_antisymm ((g.2 r).2.2 hj).2 ((g.2 r).2.2 hj).1]
      exact (h.2 r).2.1
    subst u
    rw [prescribedLong F o hx S h d]
    exact congrArg (fun p => p o) (rowUnit F S pos g (run (F.act (te o) h d) y)).symm
  have mem (r) : j.succ ∈ u r := by rw [e]; exact Or.inl (h.2 r).2.1
  have q := readPanel F (te o) (K := outerBox 0 B I)
    (d := fun _ w => outerSplit x o w.val.down.property w.property) (i := o)
    (S o).outer w ⟨j.succ,Fin.succ_pos _,Fin.succ_lt_succ_iff.mpr
      (lt_of_le_of_ne (Fin.le_last _) b),Or.inr ⟨fun eq => a (Fin.succ_injective _ eq),mem⟩⟩
  have du := shiftDomain o dt g hx
  have aux (p : Split (test x o) (lower n) 0 B u) :
      run (p.action F (te o) w) y = run (row F S g) (run (F.act (te o) h d) y) := by
    erw [p.union F (te o) w h (admissible_image (shift n) g) d du e,
      ← F.restrict (te o) (shift n) g dt du,rowKnown F hx S g dt]
    rfl
  erw [q]
  exact congrArg (fun p => p o) (aux _)

open CartesianMonoidalCategory
def fixedMap {A T : SSet.{v}} (f : A ⟶ C) : T ⟶ Bridge.Ops A C where
  app m := ↾fun _ => ⟨encode (snd (stdSimplex.obj m.unop) _ ≫ f), by
    apply encodeCore
    intro e y
    exact good_map f (goodConstant A y)⟩
  naturality := by
    intro l q e
    apply ConcreteCategory.hom_ext
    intro w
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family A C q.unop)
    change family (encode _) = family ((Mapping _ _).map e (encode _))
    rw [family_encode]
    refine Eq.trans ?_ (family_natural (encode (snd (stdSimplex.obj l.unop) _ ≫ f)) e.unop).symm
    rw [family_encode]
    rfl

lemma fixedRead {A T : SSet.{v}} (f : A ⟶ C) (t : T.obj (op l)) :
    family (((fixedMap f).app (op l) t).val) = snd _ _ ≫ f := family_encode _

lemma mixedOne {z : Piece.{v} ⦋1⦌} {α : ⦋1⦌ ⟶ n} (e : Fits x z α)
    (a : stdSimplex.asOrderHom z.2 0 = 0) (b : OnRight z 1)
    (k : Matching.Known z α) (d : Domain z α (full ∘ (toZero l).toOrderHom))
    (h : Admissible 0 1 (full ∘ (toZero l).toOrderHom)) :
    F.act e h d = snd _ _ ≫ Bridge.mixedEdge c
      (p := (z.1.obj 1).size) (r := (z.1.obj 0).size)
      (z.1.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
  let W := P.get _ _ _ e k
  apply eq_of_heq
  refine (F.prescribed e h d (𝟙 _) (fun _ _ _ => rfl) (k.pre _)).trans ?_
  rw [P.nat,CoherentSimplex.restrict_id]
  have val : W.act 0 1 _ _ h = snd _ _ ≫ edgeFunctor W := by
    refine (W.natural _ _ _ _ full_adm _ (toZero l) h).trans ?_
    unfold edgeFunctor
    rw [← Category.assoc]
    congr 1
  exact (heq_of_eq val).trans (fixedEdge (P.objects _ _ _ e k 0) (P.objects _ _ _ e k 1)
    (P.mixed _ _ e k a b))

abbrev projChain {p : ℕ} (i : Fin p) : Chain.{v} ⦋1⦌ :=
  (nerve.edgeMk (inert.{v+1} p i)).edge

section
variable {p : ℕ} (i : Fin p) {P' : Partial c (projChain i)} (H : Faces P')
abbrev direct : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe 0 2 (by decide)
lemma directRead :
    (outerBox (n := ⦋2⦌) 0 2 1).ι ≫
      fixedMap (Bridge.sectionMap (inert.{v+1} p i) 0 c ≫ entry C p i) = outerPanel H (0 : Fin 1) := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  let s := z.val.down.val
  have h : Admissible 0 (2 : Mot.Index ⦋2⦌) s := z.val.down.property
  have om : ∀ t, (1 : Mot.Index ⦋2⦌) ∉ s t := by
    obtain ⟨j,hj,jb,v⟩ := z.property
    have eq : j = 1 := by revert hj jb; fin_cases j <;> decide
    subst j
    exact v.resolve_right (fun a => a.1 rfl)
  let e := te (x := projChain i) (0 : Fin 1)
  let a := e.pre direct
  have k : Matching.Known (Prism.map direct.op (test (projChain i) (0 : Fin 1))) (direct ≫ lower ⦋1⦌) := by
    left
    intro j b le hj
    have w : j = 1 := by
      fin_cases j
      · exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) hj)
      · rfl
    have wb : b = j := le_antisymm (by rw [w]; exact Fin.le_last _) le
    subst b
    exact ⟨rfl,(Prism.map direct.op (test (projChain i) (0 : Fin 1))).1.map_id _⟩
  have g : Admissible 0 1 (full ∘ (toZero l.unop).toOrderHom) :=
    ⟨monotone_const,fun _ => full_adm.2 0⟩
  have eq : s = imageFlag direct (full ∘ (toZero l.unop).toOrderHom) := by
    funext t
    ext j
    constructor
    · intro hj
      fin_cases j
      · exact ⟨0,Set.mem_univ _,rfl⟩
      · exact (om t hj).elim
      · exact ⟨1,Set.mem_univ _,rfl⟩
    · rintro ⟨j,_,rfl⟩
      fin_cases j
      · exact (h.2 t).1
      · exact (h.2 t).2.1
  have d := testOmit (projChain i) (0 : Fin 1) h (show 0 < (1 : Mot.Index ⦋2⦌) by decide) om
  have b : Domain _ _ (full ∘ (toZero l.unop).toOrderHom) :=
    ⟨𝟙 _,fun _ _ _ => rfl,k.pre _⟩
  let u := (outerSplit (projChain i) (0 : Fin 1) h z.property).some
  apply Subtype.ext
  change encode _ = encode (u.action H e h ≫ entry C _ (0 : Fin 1))
  rw [u.prescribed H e h d]
  suffices r : H.act e h d = H.act a g b by
    rw [r,mixedOne H a rfl rfl k b g]
    erw [← Bridge.inert_slot c i]
    rfl
  clear u
  revert h d
  rw [eq]
  intro h d
  exact (H.restrict e direct g b d).symm

def projSlot : Slot H (0 : Fin 1) where
  W := fixedMap (Bridge.sectionMap (inert.{v+1} p i) 0 c ≫ entry C p i)
  G := fixedMap (entry C p i)
  outer := directRead i H
  bd := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro w
    obtain ⟨j,a,b,_⟩ := w.property
    exfalso
    revert a b
    fin_cases j <;> decide
  sectionEq := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro w
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family (power C (arity (inert.{v+1} p i) 0)) C l.unop)
    let f := Bridge.sectionMap (inert.{v+1} p i) 0 c
    let g : cube (n := ⦋2⦌) 1 2 ⟶ Bridge.Ops (power C p) C := fixedMap (entry C p i)
    refine (family_encode (snd (stdSimplex.obj l.unop) _ ≫ f ≫ entry C p i)).trans ?_
    refine Eq.trans ?_ (Bridge.family_pre f (g.app l w)).symm
    rw [show family (g.app l w).val = snd _ _ ≫ entry C p i from family_encode _]
    rfl
  loc := by
    intro l z
    change Bridge.Invariant (inert.{v+1} p i) 0
      (family (encode (snd (stdSimplex.obj l) _ ≫ entry C p i)))
    rw [family_encode]
    intro r u v e
    have eq : u.pick i = v.pick i :=
      (v.exactFiber _ _).mp (((Bridge.same_iff _ _ _ _).mp e (u.pick i) i (by simp [inert])).mp
        ((u.exactFiber _ _).mpr rfl))
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro w
    exact congrArg w.2 eq

def projSlots (o : Fin ((projChain i).obj (last ⦋1⦌)).size) : Slot H o := by
  have eq : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst o
  exact projSlot i H

lemma projRead (hx' : ∀ Q, projChain.{v} i ≠ Constant.chain Q ⦋1⦌) :
    edgeFunctor (simplex H (projSlots i H) hx' (by decide)) =
      collect fun _ : Fin 1 => entry C p i := by
  change (lift _ (𝟙 _) ≫ row H (projSlots i H) full_adm) = _
  erw [rowTotal]
  have eq (o : Fin 1) :
      readCube (projSlots i H o).G (admissible_image (shift ⦋1⦌) full_adm) =
        snd _ _ ≫ entry C p i := by
    have he : o = 0 := Subsingleton.elim _ _
    subst o
    exact family_encode _
  unfold total
  erw [funext eq]
  rfl

lemma projUnique {q : ℕ} (j : Fin q) (e : projChain.{v} i = projChain j) :
    HEq (collect fun _ : Fin 1 => entry C p i) (collect fun _ : Fin 1 => entry C q j) := by
  have pq : p = q := congrArg (fun x : Chain.{v} ⦋1⦌ => (x.obj 0).size) e
  subst q
  have eq : inert.{v+1} p i = inert.{v+1} p j := by
    have w : HEq (composite (projChain.{v} i)) (composite (projChain.{v} j)) := by rw [e]
    exact eq_of_heq w
  have ij : i = j := by
    have w := congrFun eq i
    simp [inert] at w
    exact w
  subst j
  rfl
end

def Projects (hx : ∀ Q, x ≠ Constant.chain Q n) (pos : 0 < last n) : Prop :=
  n.len = 1 → ∀ p (i : Fin p) (a : ⦋1⦌ ⟶ n), Function.Surjective a.toOrderHom →
    pull x a = projChain i →
    HEq (edgeFunctor ((simplex F S hx pos).restrict a)) (collect fun _ : Fin 1 => entry C p i)

lemma autoOne (a : ⦋1⦌ ⟶ ⦋1⦌) (ha : Function.Surjective a.toOrderHom) : a = 𝟙 _ := by
  obtain ⟨i,hi⟩ := ha 0
  obtain ⟨j,hj⟩ := ha 1
  ext k
  fin_cases k
  · exact congrArg Fin.val (le_antisymm ((a.toOrderHom.monotone (Fin.zero_le i)).trans hi.le)
      (Fin.zero_le _))
  · exact congrArg Fin.val (le_antisymm (Fin.le_last _) (hj.ge.trans
      (a.toOrderHom.monotone (show j ≤ 1 from Fin.le_last j))))

include hx pos in
lemma slots (hc : Strict c) :
    ∃ S : ∀ o, Slot F o, Projects F S hx pos := by
  have normal := fun o => (fill F o hc (Fin.succ_lt_succ_iff.mpr pos)).some
  by_cases h : n.len = 1
  · have eq : n = ⦋1⦌ := by cases n; exact congrArg SimplexCategory.mk h
    subst n
    by_cases w : ∃ (p : ℕ) (i : Fin p), x = projChain i
    · obtain ⟨p,i,rfl⟩ := w
      refine ⟨projSlots i F,?_⟩
      intro _ q j a ha e
      rw [autoOne a ha] at e ⊢
      rw [CoherentSimplex.restrict_id,projRead]
      exact projUnique i j e
    · refine ⟨normal,?_⟩
      intro _ p i a ha e
      rw [autoOne a ha] at e
      exact (w ⟨p,i,e⟩).elim
  · exact ⟨normal,fun g => (h g).elim⟩

def assemble (hx : ∀ Q, x ≠ Constant.chain Q n) (pos : 0 < last n)
    (pr : Projects F S hx pos) : Seed P F where
  Y := simplex F S hx pos
  objects _ := rfl
  act h := row F S h
  read _ := HEq.rfl
  known := fun h d => rowKnown F hx S h d
  invariant := fun h v p => rowInv F S h v p
  projections := pr
  long o _ _ h := readCube (S o).W h
  core o _ _ h := readCore ((S o).W.app _ ⟨⟨_,h⟩⟩)
  natural o _ _ h _ f g := readNat (S o).W h f g
  prescribed o _ _ _ h d := prescribedLong F o hx S h d
  cut o _ _ _ _ _ _ h g w d e y := cutLong F o hx S pos h g w d e y
  first o _ _ _ _ h g w e y := firstLong F o S h g w e y

end GeoVolumeTwo.MotDayFiberRectification.Frames.Seed

namespace GeoVolumeTwo.MotDayFiberRectification.Frames

theorem seed_conditional : Expected.seed.{v} := by
  intro C inst D c hc k x hx P F
  have pos : 0 < Seed.last ⦋k⦌ := by
    cases k with
    | zero => exact (hx _ (Constant.chain_zero x)).elim
    | succ k => exact Nat.succ_pos k
  obtain ⟨S,pr⟩ := Seed.slots F hx pos hc
  exact ⟨Seed.assemble F S hx pos pr⟩

end GeoVolumeTwo.MotDayFiberRectification.Frames

theorem _root_.«GeoVolumeTwo».«MotDayFiberRectification».«Frames».«seed» : _root_.«GeoVolumeTwo».«MotDayFiberRectification».«Frames».«Expected».«seed» :=
  @_root_.«GeoVolumeTwo».«MotDayFiberRectification».«Frames».«seed_conditional»
