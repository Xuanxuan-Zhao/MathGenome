import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberMixed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberFrames
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberFaces

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification.Frames.Mixed
open Mot Cone Initial Matching MotDayPowerTransport MotDay.Operations MotMappingCore.LongHom
variable {n m l q : SimplexCategory} {C : SSet.{v}} [C.Quasicategory]
  {D : SymmetricMonoidal.{v}} {c : Coordinates D C} {x : Chain.{v} n}
  {P : Partial c x} {F : Faces P} {z w : Piece.{v} m} {α β : m ⟶ n}
  {i j : Mot.Index m} {s : Mot.Flag m l}

def Covers (z : Piece.{v} m) (α : m ⟶ n) (s : Mot.Flag m l) : Prop :=
  ∀ b, ∃ t, ∃ a ∈ s t, OnRight z a ∧ α.toOrderHom a = b

variable (hx : ∀ Q, x ≠ Constant.chain Q n)
include hx in
lemma not_known (e : Fits x z α)
    (u : ∀ b, ∃ a, OnRight z a ∧ α.toOrderHom a = b) : ¬ Known z α := by
  choose f hf ef using u
  rintro (d|⟨β,g,k⟩)
  · have mono : Monotone f := by
      intro a b h
      rcases h.eq_or_lt with rfl|h
      · exact le_rfl
      by_contra! t
      exact h.not_ge ((ef b).symm.trans_le ((α.toOrderHom.monotone t.le).trans_eq (ef a)))
    let r : n ⟶ m := SimplexCategory.mkHom ⟨f,mono⟩
    have eq : r ≫ α = 𝟙 n := by ext : 2; funext b; exact ef b
    have E := e n r hf
    rw [eq] at E
    have H : Flat x ((stdSimplex.asOrderHom z.2).comp r.toOrderHom) := by
      change pull z.1 r = x at E
      exact E ▸ flat_pull _ _ d r
    apply hx (x.obj 0)
    refine CategoryTheory.Functor.ext (fun b => (H 0 b (Fin.zero_le _) (hf 0)).choose.symm) ?_
    intro a b g
    obtain ⟨u,v⟩ := H a b (leOfHom g) (hf a)
    change x.map (homOfLE (leOfHom g)) = _ ≫ 𝟙 _ ≫ _
    erw [v,Category.id_comp,eqToHom_trans]
  · exact k (fun b => ⟨f b,(g _ (hf b)).symm.trans (ef b)⟩)

include hx in
lemma domain_iff (e : Fits x z α) (h : Admissible i j s) :
    Domain z α s ↔ ¬ Covers z α s := by
  constructor
  · rintro ⟨r,g,k⟩ u
    apply not_known hx (e.pre r) _ k
    intro b
    obtain ⟨t,a,ha,hr,eq⟩ := u b
    refine ⟨a,?_⟩
    change OnRight z (r.toOrderHom a) ∧ α.toOrderHom (r.toOrderHom a) = b
    rwa [g t _ ha, and_iff_right hr]
  · intro d
    obtain ⟨r,g,k⟩ := retractFlag h
    refine ⟨r,g,?_⟩
    by_contra N
    apply d
    intro b
    obtain ⟨a,hr,eq⟩ := Matching.unknown_covers N b
    obtain ⟨t,ha⟩ := k a
    exact ⟨t,_,ha,hr,eq⟩

lemma covers_image (a : q ⟶ m) (t : Mot.Flag q l) :
    Covers (Prism.map a.op z) (a ≫ α) t ↔ Covers z α (imageFlag a t) := by
  constructor
  · intro h b
    obtain ⟨r,y,hy,u,v⟩ := h b
    exact ⟨r,_,Set.mem_image_of_mem _ hy,u,v⟩
  · intro h b
    obtain ⟨r,_,⟨y,hy,rfl⟩,u,v⟩ := h b
    exact ⟨r,y,hy,u,v⟩

include hx in
lemma domain_image (e : Fits x z α) (a : q ⟶ m) {i j : Mot.Index q}
    {t : Mot.Flag q l} (h : Admissible i j t) :
    Domain (Prism.map a.op z) (a ≫ α) t ↔ Domain z α (imageFlag a t) := by
  rw [domain_iff hx (e.pre a) h,domain_iff hx e (admissible_image a h),covers_image]

lemma right_mono (hi : OnRight z i) (h : i ≤ j) : OnRight z j :=
  le_antisymm (Fin.le_last _) (hi.symm.trans_le ((stdSimplex.asOrderHom z.2).monotone h))

lemma right_piece (e : Fits x z α) (hr : ∀ i, OnRight z i) :
    z = Prism.map α.op (Seed.right x) := by
  refine Prod.ext (e m (𝟙 _) hr) ?_
  cases m
  exact stdSimplex.ext _ _ hr

lemma known_domain (k : Known z α) (s : Mot.Flag m l) : Domain z α s :=
  ⟨𝟙 _,fun _ _ _ => rfl,k⟩

omit [C.Quasicategory] in
lemma read_known (e : Fits x z α) (k : Known z α) (h : Admissible i j s) :
    HEq (F.act e h (known_domain k s)) ((P.get _ _ _ e k).act _ _ _ _ h) :=
  by
    have H := F.prescribed e h (known_domain k s) (𝟙 _) (fun _ _ _ => rfl) (k.pre (𝟙 _))
    rw [P.nat, CoherentSimplex.restrict_id] at H
    exact H

variable (S : Seed P F)
omit [C.Quasicategory] in
include hx S in
lemma known_right (e : Fits x z α) (hr : ∀ i, OnRight z i) (k : Known z α) :
    P.get _ _ _ e k = S.Y.restrict α := by
  have E := right_piece e hr
  subst z
  apply Cone.ext
  · intro i
    exact (P.objects _ _ _ e k i).trans (S.objects _).symm
  intro i j l s h
  have d := known_domain k s
  have b := (domain_image hx (Seed.fits x) α h).mp d
  refine (read_known (F := F) e k h).symm.trans ?_
  have w := F.restrict (Seed.fits x) α h d b
  rw [← S.known _ b] at w
  exact (heq_of_eq ((F.labels e ((Seed.fits x).pre α) (fun _ _ => rfl) h d d).trans w)).trans (S.read _).symm

omit [C.Quasicategory] in
include hx S in
lemma prescribed_right (e : Fits x z α) (hi : OnRight z i)
    (h : Admissible i j s) (d : Domain z α s) :
    HEq (F.act e h d) ((S.Y.restrict α).act _ _ _ _ h) := by
  obtain ⟨r,g,u⟩ := retractFlag h
  have k := Faces.canonical d u
  have hr : ∀ a, OnRight (Prism.map r.op z) a := by
    intro a
    obtain ⟨t,ht⟩ := u a
    exact right_mono (z := z) (j := r.toOrderHom a) hi ((h.2 t).2.2 ht).1
  have H := F.prescribed e h d r g k
  rw [known_right hx S (e.pre r) hr k, CoherentSimplex.restrict_comp] at H
  exact H.trans (Faces.act_eq (S.Y.restrict α) (admissible_image r h) h (g 0 _ (h.2 0).1)
    (g 0 _ (h.2 0).2.1) (fix_image g))

def Fresh (z : Piece.{v} m) (α : m ⟶ n) (i : Mot.Index m) (s : Mot.Flag m l) :=
  ¬ OnRight z i ∧ Covers z α s

abbrev Values (C : SSet.{v}) (x : Chain.{v} n) :=
  ∀ {m} {z : Piece.{v} m} {α : m ⟶ n}, Fits x z α →
    ∀ {i j : Mot.Index m} {l} {s : Mot.Flag m l}, Admissible i j s → Fresh z α i s →
      Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size)

include S in
omit [C.Quasicategory] in
lemma right_ob (e : Fits x z α) (hi : OnRight z i) :
    power C (z.1.obj i).size = ((S.Y.restrict α).ob i).val := by
  have eq := e ⦋0⦌ (SimplexCategory.const _ _ i) (fun _ => hi)
  exact (congrArg (fun y : Chain.{v} ⦋0⦌ => power C (y.obj 0).size) eq).trans
    (S.objects (α.toOrderHom i)).symm

variable (V : Values C x)
def act (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)
    (e : Fits x z α) (h : Admissible i j s) :
    Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size) := by
  classical
  exact if hi : OnRight z i then
    (Cone.asFamily (right_ob S e hi) (right_ob S e (right_mono hi (Cone.ordered h)))
      ((S.Y.restrict α).act i j _ s h)).choose
  else if d : Covers z α s then V e h ⟨hi,d⟩
  else F.act e h ((domain_iff hx e h).mpr d)
omit [C.Quasicategory] in

lemma act_right (e : Fits x z α) (h : Admissible i j s) (hi : OnRight z i) :
    HEq (act hx S V e h) ((S.Y.restrict α).act i j _ s h) := by
  rw [act,dite_eq_left hi]
  exact (Cone.asFamily (right_ob S e hi) (right_ob S e (right_mono hi (Cone.ordered h)))
    ((S.Y.restrict α).act i j _ s h)).choose_spec

omit [C.Quasicategory] in
lemma act_domain (e : Fits x z α) (h : Admissible i j s) (d : Domain z α s) :
    act hx S V e h = F.act e h d := by
  by_cases hi : OnRight z i
  · exact eq_of_heq ((act_right hx S V e h hi).trans (prescribed_right hx S e hi h d).symm)
  rw [act,dite_eq_right hi,dite_eq_right ((domain_iff hx e h).mp d)]
omit [C.Quasicategory] in

lemma act_fresh (e : Fits x z α) (h : Admissible i j s) (d : Fresh z α i s) :
    act hx S V e h = V e h d := by
  rw [act,dite_eq_right d.1,dite_eq_left d.2]

lemma covers_agree (u : Agree z α β) (d : Covers z α s) : Covers z β s := by
  intro b
  obtain ⟨t,a,g,r,e⟩ := d b
  exact ⟨t,a,g,r,(u _ r).symm.trans e⟩

lemma covers_cut {a : Mot.Index m} (hz : Cut (stdSimplex.asOrderHom z.2) a)
    (hw : Cut (stdSimplex.asOrderHom w.2) a) (d : Covers z α s) : Covers w α s := by
  intro b
  obtain ⟨t,y,g,r,e⟩ := d b
  refine ⟨t,y,g,Live.is_right hw (lt_of_not_ge ?_),e⟩
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (r.symm.trans ((hz _).mpr h))

structure Laws (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x) : Prop where
  inv : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d, CoreFamily (V e h d)
  natural : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d {q} (a : q ⟶ l)
    (g : Admissible i j (s ∘ a.toOrderHom)),
    act hx S V e g = (stdSimplex.map a ▷ _) ≫ V e h d
  comp : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j k l s t u} (h : Admissible i j (s : Mot.Flag m l)) (g : Admissible j k t)
    (w : Admissible i k u) d, (∀ r, u r = s r ∪ t r) →
    ∀ y, run (V e w d) y = run (act hx S V e g) (run (act hx S V e h) y)
  labels : ∀ {m} {z : Piece.{v} m} {α β : m ⟶ n} (e : Fits x z α) (f : Fits x z β),
    Agree z α β → ∀ {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d b,
    V e h d = V f h b
  restrict : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {q} (a : q ⟶ m) {i j l s} (h : Admissible i j (s : Mot.Flag q l)) d b,
    V (e.pre a) h d = V e (admissible_image a h) b
  compare : ∀ {m} {z w : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α) (f : Fits x w α)
    {a}, Cut (stdSimplex.asOrderHom z.2) a → Cut (stdSimplex.asOrderHom w.2) a →
    ∀ {i j}, i ≤ a → a < j → ∀ {o p}, Live.Linked z w a j o p →
    ∀ {l s} (h : Admissible i j (s : Mot.Flag m l)) d b,
    HEq (V e h d ≫ entry C _ o) (V f h b ≫ entry C _ p)


variable {hx S V} (L : Laws hx S V)
namespace Horn
open MotCategoriesQuasi
variable {B : Mot.Index m → InfinityCategory.{v}} {d : Mot.Index m}

abbrev System (B : Mot.Index m → InfinityCategory.{v}) :=
  ∀ (a b : Mot.Index m) l (s : Mot.Flag m l), Admissible a b s →
    Family l (B a).val (B b).val

structure CoherentOn (U : ∀ {l}, Mot.Flag m l → Prop) (p : System B) : Prop where
  inv : ∀ a b l s h, U s → CoreFamily (p a b l s h)
  natural : ∀ a b l s h, U s → ∀ (q : SimplexCategory) (r : q ⟶ l)
    (g : Admissible a b (s ∘ r.toOrderHom)),
    p a b q _ g = (stdSimplex.map r ▷ _) ≫ p a b l s h
  unit : ∀ a l s h, U s → ∀ y, run (p a a l s h) y = y
  comp : ∀ a b c l s t u h g w, U s → U t → U u → (∀ r, u r = s r ∪ t r) →
    ∀ y, run (p a c l u w) y = run (p b c l t g) (run (p a b l s h) y)

variable {p : System B}

lemma run_map {A T : SSet.{v}} (f : Family l A T) (r : q ⟶ l) (y : A.obj (op q)) :
    run ((stdSimplex.map r ▷ A) ≫ f) y =
      f.app _ (stdSimplex.objEquiv.symm r,y) := by
  change f.app _ (stdSimplex.objEquiv.symm ((𝟙 q) ≫ r),y) = _
  rw [Category.id_comp]

def panel (H : CoherentOn (Visible d) p) : Panel.{v} d where
  ob := B
  act a b l s h _ := run (p a b l s h)
  nat := by
    intro a b l s h k q r g _ y
    rw [H.natural a b l s h k q r g]
    rw [run_map]
    have E := NatTrans.naturality_apply (p a b l s h) r.op
      (show (stdSimplex.obj l ⊗ (B a).val).obj (op l) from (stdSimplex.objEquiv.symm (𝟙 l),y))
    change (p a b l s h).app _ (stdSimplex.objEquiv.symm (r ≫ 𝟙 l),
      (B a).val.map r.op y) = _ at E
    rw [Category.comp_id] at E
    exact E
  unit a l s h k := H.unit a l s h k
  comp a b c l s t u h g w := H.comp a b c l s t u h g w
  good a b s h k y := runGood _ (H.inv a b _ s h k) y

lemma coherent_of_simplex (X : Cone.Simplex.{v} m) (e : X.ob = B) (w : HEq X.act p) :
    CoherentOn (fun _ => True) p := by
  subst B
  cases w
  exact ⟨fun _ _ _ _ _ _ => X.inv _ _ _ _ _ rfl,
    fun _ _ _ _ _ _ => X.natural _ _ _ _ _,
    fun _ _ _ h _ => X.unit _ _ _ h (singletonFlag h),
    fun _ _ _ _ _ _ _ h g w _ _ _ => X.comp _ _ _ _ _ _ _ h g w⟩

/-- Solve all intersections of cut faces at once using the quasicategory panel.
Only laws on flags omitting some vertex other than the insertion are needed. -/
lemma extend (hd : 0 < d) (hl : d < Fin.last m.len)
    (H : CoherentOn (Visible d) p) :
    ∃ q : System B, CoherentOn (fun _ => True) q ∧
      ∀ a b l s h, Visible d s → q a b l s h = p a b l s h := by
  obtain ⟨q,hq,X,ex,wx⟩ := realizePanel hd hl (closePanel hd hl (panel H))
  have N : CoherentOn (fun _ => True) (B := B) q := coherent_of_simplex X ex wx
  refine ⟨q,N,?_⟩
  intro a b l s h k
  have row (r : SimplexCategory) (f : r ⟶ l) (g : Admissible a b (s ∘ f.toOrderHom))
      (y : (B a).val.obj (op r)) : run (q a b _ _ g) y = run (p a b _ _ g) y := by
    have u : Visible d (s ∘ f.toOrderHom) := by
      obtain ⟨j,e,w⟩ := k
      exact ⟨j,e,fun _ => w _⟩
    exact (hq a b _ _ g (supplied_visible g u) y).trans (via_visible (panel H) g u _ y)
  apply NatTrans.ext
  funext r
  apply ConcreteCategory.hom_ext
  rintro ⟨t,y⟩
  let f := stdSimplex.objEquiv t
  have g : Admissible a b (s ∘ f.toOrderHom) :=
    ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
  have E := row _ f g y
  rw [N.natural _ _ _ _ h trivial _ f g,H.natural _ _ _ _ h k _ f g] at E
  erw [run_map (q a b l s h) f y,run_map (p a b l s h) f y] at E
  unfold f at E
  rw [Equiv.symm_apply_apply] at E
  exact E
end Horn

abbrev objects (C : SSet.{v}) [C.Quasicategory] (z : Piece.{v} m) : Mot.Index m → InfinityCategory.{v} :=
  MotDay.Core.powers C (fun i => (z.1.obj i).size)

def system (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)
    (e : Fits x z α) : Horn.System (objects C z) :=
  fun _ _ _ _ h => act hx S V e h

structure LocalLaws (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)
    (e : Fits x z α) (U : ∀ {l}, Mot.Flag m l → Prop) : Prop where
  inv : ∀ {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d, U s → CoreFamily (V e h d)
  natural : ∀ {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d, U s → ∀ {q} (a : q ⟶ l)
    (g : Admissible i j (s ∘ a.toOrderHom)),
    act hx S V e g = (stdSimplex.map a ▷ _) ≫ V e h d
  comp : ∀ {i j k l s t u} (h : Admissible i j (s : Mot.Flag m l)) (g : Admissible j k t)
    (w : Admissible i k u) d, U u → (∀ r, u r = s r ∪ t r) →
    ∀ y, run (V e w d) y = run (act hx S V e g) (run (act hx S V e h) y)

theorem coherent {U : ∀ {l}, Mot.Flag m l → Prop} {e : Fits x z α}
    (H : LocalLaws hx S V e U) : Horn.CoherentOn U (system hx S V e) where
  inv := by
    intro i j l s h vis
    unfold system
    by_cases hi : OnRight z i
    · exact Cone.move_core (right_ob S e hi) (right_ob S e (right_mono hi (Cone.ordered h)))
        (act_right hx S V e h hi) ((S.Y.restrict α).inv _ _ _ _ h rfl)
    by_cases u : Covers z α s
    · rw [act_fresh hx S V e h ⟨hi,u⟩]
      exact H.inv _ _ vis
    rw [act_domain hx S V e h ((domain_iff hx e h).mpr u)]
    exact F.inv _ _ _
  natural := by
    intro i j l s h vis q a g
    unfold system
    by_cases hi : OnRight z i
    · exact Cone.move_natural (right_ob S e hi) (right_ob S e (right_mono hi (Cone.ordered h)))
        (act_right hx S V e h hi) (act_right hx S V e g hi) a
        ((S.Y.restrict α).natural _ _ _ _ h _ a g)
    by_cases u : Covers z α s
    · rw [act_fresh hx S V e h ⟨hi,u⟩]
      exact H.natural _ _ vis _ _
    obtain d := (domain_iff hx e h).mpr u
    have b : Domain z α (s ∘ a.toOrderHom) := by
      obtain ⟨r,f,k⟩ := id d
      exact ⟨r,fun t => f (a.toOrderHom t),k⟩
    rw [act_domain hx S V e h d, act_domain hx S V e g b]
    exact F.natural _ _ _ _ _ _
  unit := by
    intro i l s h _
    have u := singletonFlag h
    unfold system
    by_cases hi : OnRight z i
    · exact Cone.move_unit (right_ob S e hi) (act_right hx S V e h hi)
        ((S.Y.restrict α).unit _ _ _ h u)
    have d : Domain z α s := by
      apply (domain_iff hx e h).mpr
      intro b
      obtain ⟨t,y,g,r,_⟩ := b 0
      rw [u t, Set.mem_singleton_iff] at g
      exact hi (g ▸ r)
    rw [act_domain hx S V e h d]
    exact F.unit _ _ _ u
  comp := by
    intro i j k l s t u h g w _ _ vis eq
    unfold system
    by_cases hi : OnRight z i
    · have hj := right_mono hi (Cone.ordered h)
      exact Cone.move_comp (right_ob S e hi) (right_ob S e hj)
        (right_ob S e (right_mono hi (Cone.ordered w)))
        (act_right hx S V e h hi) (act_right hx S V e g hj) (act_right hx S V e w hi)
        ((S.Y.restrict α).comp _ _ _ _ _ _ _ h g w eq)
    by_cases b : Covers z α u
    · rw [act_fresh hx S V e w ⟨hi,b⟩]
      exact H.comp _ _ _ _ vis eq
    have d := (domain_iff hx e w).mpr b
    obtain ⟨r,f,y⟩ := id d
    have ds : Domain z α s := ⟨r,fun q a ha => f q a (by rw [eq]; exact Or.inl ha),y⟩
    have dt : Domain z α t := ⟨r,fun q a ha => f q a (by rw [eq]; exact Or.inr ha),y⟩
    rw [act_domain hx S V e h ds,act_domain hx S V e g dt,act_domain hx S V e w d]
    exact F.comp _ _ _ _ _ _ _ eq


omit [C.Quasicategory] in
theorem globalLaws (L : Laws hx S V) (e : Fits x z α) :
    LocalLaws hx S V e (fun _ => True) where
  inv h d _ := L.inv e h d
  natural h d _ := L.natural e h d
  comp h g w d _ := L.comp e h g w d

def simplex (L : Laws hx S V) (e : Fits x z α) : Cone.Simplex.{v} m where
  ob := MotDay.Core.powers C (fun i => (z.1.obj i).size)
  act _ _ _ _ h := act hx S V e h
  inv _ _ _ _ h _ := (coherent (globalLaws L e)).inv _ _ _ _ h trivial
  natural _ _ _ _ h := (coherent (globalLaws L e)).natural _ _ _ _ h trivial
  unit _ _ _ h _ := (coherent (globalLaws L e)).unit _ _ _ h trivial
  comp _ _ _ _ _ _ _ h g w := (coherent (globalLaws L e)).comp _ _ _ _ _ _ _ h g w
    trivial trivial trivial

def frame (L : Laws hx S V) : Frame x where
  get _ _ _ e := simplex L e
  labels := by
    intro m z α β e f u
    refine Cone.ext (fun _ => rfl) ?_
    intro i j l s h
    by_cases hi : OnRight z i
    · refine (act_right hx S V e h hi).trans (HEq.trans ?_ (act_right hx S V f h hi).symm)
      refine Faces.act_eq S.Y (admissible_image α h) (admissible_image β h)
        (u _ hi) (u _ (right_mono hi (Cone.ordered h))) ?_
      funext t
      exact Set.image_congr (fun _ hy => u _ (right_mono hi ((h.2 t).2.2 hy).1))
    apply heq_of_eq
    change act hx S V e h = act hx S V f h
    by_cases b : Covers z α s
    · rw [act_fresh hx S V e h ⟨hi,b⟩,act_fresh hx S V f h ⟨hi,covers_agree u b⟩]
      exact L.labels _ _ u _ _ _
    have d := (domain_iff hx e h).mpr b
    have g := (domain_iff hx f h).mpr (mt (covers_agree (fun a r => (u a r).symm)) b)
    rw [act_domain hx S V e h d,act_domain hx S V f h g]
    exact F.labels _ _ u _ _ _
  nat := by
    intro m z α e q a
    refine Cone.ext (fun _ => rfl) ?_
    intro i j l s h
    by_cases hi : OnRight (Prism.map a.op z) i
    · have w := act_right hx S V (e.pre a) h hi
      rw [CoherentSimplex.restrict_comp] at w
      exact w.trans (act_right hx S V e (admissible_image a h) hi).symm
    change HEq (act hx S V (e.pre a) h) (act hx S V e (admissible_image a h))
    apply heq_of_eq
    by_cases b : Covers (Prism.map a.op z) (a ≫ α) s
    · rw [act_fresh hx S V (e.pre a) h ⟨hi,b⟩,
        act_fresh hx S V e (admissible_image a h) ⟨hi,(covers_image a s).mp b⟩]
      exact L.restrict _ _ _ _ _
    have d := (domain_iff hx (e.pre a) h).mpr b
    rw [act_domain hx S V (e.pre a) h d,
      act_domain hx S V e (admissible_image a h) ((domain_image hx e a h).mp d)]
    exact F.restrict _ _ _ _ _


lemma compatible : Live.Compatible C x (frame L) := by
  intro m z w α e f a hz hw i j hi hj o p u l s h
  refine ⟨act hx S V e h,act hx S V f h,HEq.rfl,HEq.rfl,?_⟩
  by_cases b : Covers z α s
  · have nz : ¬ OnRight z i := fun r =>
      (by decide : (1 : Fin 2) ≠ 0) (r.symm.trans ((hz _).mpr hi))
    have nw : ¬ OnRight w i := fun r =>
      (by decide : (1 : Fin 2) ≠ 0) (r.symm.trans ((hw _).mpr hi))
    rw [act_fresh hx S V e h ⟨nz,b⟩,act_fresh hx S V f h ⟨nw,covers_cut hz hw b⟩]
    exact L.compare e f hz hw hi hj u h _ _
  have d := (domain_iff hx e h).mpr b
  have k := (domain_iff hx f h).mpr (mt (covers_cut hw hz) b)
  rw [act_domain hx S V e h d,act_domain hx S V f h k]
  exact F.compare e f hz hw hi hj u h d k

lemma all_right (e : Fits x z α) (hr : ∀ i, OnRight z i) :
    (frame L).get _ _ _ e = S.Y.restrict α :=
  Cone.ext (fun i => right_ob S e (hr i)) fun i _ _ _ h => act_right hx S V e h (hr i)

lemma projections : Live.NewProjections C x (frame L) := by
  intro hn p i α sur e
  rw [all_right L e (fun _ => rfl)]
  exact S.projections hn p i α sur (e _ (𝟙 _) (fun _ => rfl)).symm

include L in
theorem finish : Finished P := by
  refine ⟨frame L,compatible L,projections L,?_⟩
  intro m z α e k
  refine Cone.ext (fun i => (P.objects _ _ _ e k i).symm) ?_
  intro i j l s h
  exact (heq_of_eq (act_domain hx S V e h (known_domain k s))).trans (read_known e k h)


namespace Filling
open MotDay.Core Mot.SmallCategories MotMappingCore.Pointwise
variable {A : SSet.{v}} {a b d : Mot.Index m}

lemma to_core (f : Family l A C) (h : CoreFamily f) :
    encode f ∈ (core (Mapping A C)).obj (op l) := by
  intro e
  apply detect
  intro y
  have eq : (MappingCore.evaluate C y).app _ ((Mapping A C).map e.op (encode f)) =
      (family (encode f)).app _ (stdSimplex.objEquiv.symm e,A.σ 0 y) :=
    MotCategoriesQuasi.evalParam (SSet.yonedaEquiv.symm (encode f)) (stdSimplex.objEquiv.symm e) y
  rw [eq,family_encode]
  exact h e y

omit [C.Quasicategory] in
lemma from_core (z : (Bridge.Ops A C).obj (op l)) : CoreFamily (family z.val) := by
  intro e y
  have eq : (MappingCore.evaluate C y).app _ ((Mapping A C).map e.op z.val) =
      (family z.val).app _ (stdSimplex.objEquiv.symm e,A.σ 0 y) :=
    MotCategoriesQuasi.evalParam (SSet.yonedaEquiv.symm z.val) (stdSimplex.objEquiv.symm e) y
  rw [← eq]
  exact good_map (MappingCore.evaluate C y) (z.property e)

abbrev Boundary (A C : SSet.{v}) (a b d : Mot.Index m) :=
  ∀ {l} {s : Mot.Flag m l}, Admissible a b s → MotMappingCore.LongHom.Known a b d s →
    Family l A C

structure Regular (p : Boundary A C a b d) : Prop where
  inv : ∀ {l s} (h : Admissible a b (s : Mot.Flag m l)) k, CoreFamily (p h k)
  natural : ∀ {l s} (h : Admissible a b (s : Mot.Flag m l)) k
    {q} (r : q ⟶ l) (g : Admissible a b (s ∘ r.toOrderHom)) u,
    p g u = (stdSimplex.map r ▷ _) ≫ p h k

variable {p : Boundary A C a b d}

def boundaryMap (hp : Regular p) : (box a b d : SSet) ⟶ Bridge.Ops A C where
  app _ := ↾fun z => ⟨encode (p z.val.down.property z.property),to_core _ (hp.inv _ _)⟩
  naturality := by
    intro l q r
    ext z
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family A C q.unop)
    change family (encode _) = family ((Mapping _ _).map r (encode _))
    rw [family_encode]
    refine Eq.trans ?_ (family_natural (encode (p z.val.down.property z.property)) r.unop).symm
    rw [family_encode]
    exact hp.natural _ _ r.unop _ _

structure Extension (p : Boundary A C a b d) where
  act : ∀ {l} {s : Mot.Flag m l}, Admissible a b s → Family l A C
  inv : ∀ {l s} (h : Admissible a b (s : Mot.Flag m l)), CoreFamily (act h)
  natural : ∀ {l s} (h : Admissible a b (s : Mot.Flag m l))
    {q} (r : q ⟶ l) (g : Admissible a b (s ∘ r.toOrderHom)),
    act g = (stdSimplex.map r ▷ _) ≫ act h
  agrees : ∀ {l s} (h : Admissible a b (s : Mot.Flag m l)) k, act h = p h k

theorem extend (ha : a < d) (hb : d < b) (hp : Regular p) : Nonempty (Extension p) := by
  obtain ⟨w,_,hw,_,_⟩ := fillMixed ha hb (boundaryMap hp)
    (otherInclusion a b d ≫ boundaryMap hp) rfl
  refine ⟨⟨fun {l s} h => family (w.app _ (ULift.up (⟨s,h⟩ : {s // Admissible a b s}))).val,
    fun _ => from_core _,?_,?_⟩⟩
  · intro l s h q r g
    let z : (cube.{v} a b).obj (op l) := ⟨⟨s,h⟩⟩
    change family (w.app _ ((cube a b).map r.op z)).val = _
    rw [NatTrans.naturality_apply]
    exact family_natural (w.app _ z).val r
  · intro l s h k
    let z : (box.{v} a b d : SSet).obj (op l) := ⟨⟨⟨s,h⟩⟩,k⟩
    change family ((((box a b d).ι ≫ w).app _ z).val) = _
    rw [hw]
    exact family_encode _

end Filling

section Prefix
open Seed MotDay.Core Tests
variable {r : ℕ} (u v : Fin r → Option (Fin (x.obj 0).size))

lemma covers_prepend (s : Mot.Flag ⦋n.len+1⦌ l) :
    Covers (prepend x u) (lower n) s ↔ ∀ b : Mot.Index n, ∃ t, b.succ ∈ s t := by
  constructor
  · intro H b
    obtain ⟨t,a,ha,hr,eq⟩ := H b
    have e := agree_prepend x u a hr
    change a = ((lower n).toOrderHom a).succ at e
    rw [eq] at e
    exact ⟨t,e ▸ ha⟩
  · intro H b
    obtain ⟨t,ht⟩ := H b
    refine ⟨t,b.succ,ht,Live.is_right (Live.prepend_cut x u) (Fin.succ_pos _),?_⟩
    exact Fin.ext (Nat.add_sub_cancel _ _)

include hx in
lemma prefix_domain {j : Mot.Index n} {s : Mot.Flag ⦋n.len+1⦌ l}
    (h : Admissible 0 j.succ s) (hj : j < last n) :
    Domain (prepend x u) (lower n) s := by
  rw [domain_iff hx (fits_prepend x u) h,covers_prepend]
  intro b
  obtain ⟨t,ht⟩ := b (last n)
  exact hj.not_ge (Fin.succ_le_succ_iff.mp ((h.2 t).2.2 ht).2)

include hx in
lemma prefix_omit {s : Mot.Flag ⦋n.len+1⦌ l} (h : Admissible 0 (last n).succ s)
    (j : Mot.Index n) (hj : ∀ t, j.succ ∉ s t) :
    Domain (prepend x u) (lower n) s := by
  rw [domain_iff hx (fits_prepend x u) h,covers_prepend]
  exact fun b => (b j).elim (fun t ht => hj t ht)

omit [C.Quasicategory] in
lemma run_invariant {p q : ℕ} (c : Coordinates D C)
    {φ : Fin p → Option (Fin q)} {o : Fin q}
    {f : Family l (power C p) C} (hf : Bridge.Invariant φ o f)
    (a b : (power C p).obj (op l)) (h : ∀ y, φ y = some o → a y = b y) :
    run f a = run f b := by
  obtain ⟨g,eq⟩ := Bridge.invariant_factor φ o (baseVertex c) hf
  have same : (select C φ o).app _ a = (select C φ o).app _ b :=
    funext fun t => h _ (Bridge.position_mem φ o t)
  rw [eq]
  change run g ((select C φ o).app _ a) = run g ((select C φ o).app _ b)
  rw [same]

omit [C.Quasicategory] in
include S in
lemma prefix_cut {j : Mot.Index n} {s : Mot.Flag ⦋n.len+1⦌ l} {t : Mot.Flag n l}
    (h : Admissible 0 j.succ s) (g : Admissible j (last n) t)
    (d : Domain (prepend x u) (lower n) s) (b : Domain (prepend x v) (lower n) s)
    (o : Fin (x.obj (last n)).size) (e : Bridge.Same (composite x) o u v)
    (y : (power C r).obj (op l)) :
    run (S.act g ≫ entry C _ o) (run (F.act (fits_prepend x u) h d) y) =
      run (S.act g ≫ entry C _ o) (run (F.act (fits_prepend x v) h b) y) := by
  apply run_invariant c (S.invariant g (Cone.ordered g) o)
  intro a ha
  have E : composite x = x.map (homOfLE (Fin.zero_le j)) ≫
      x.map (homOfLE (Cone.ordered g)) := by rw [← x.map_comp]; rfl
  rw [E] at e
  have ea := Bridge.cut (x.map (homOfLE (Cone.ordered g))) o
    (x.map (homOfLE (Fin.zero_le j))) a ha e
  have eq := F.compare (fits_prepend x u) (fits_prepend x v) (Live.prepend_cut x u)
    (Live.prepend_cut x v) le_rfl (Fin.succ_pos j) (Live.prepend_linked x u v ea) h d b
  exact congrArg (fun f : Family l (power C r) C => run f y) (eq_of_heq eq)
end Prefix

lemma repeat_right (e : Fits x z α) (hi : OnRight z i) (h : i ≤ j)
    (u : α.toOrderHom i = α.toOrderHom j) :
    ∃ d : z.1.obj i = z.1.obj j, z.1.map (homOfLE h) = eqToHom d := by
  let f := SimplexCategory.mkOfLe i j h
  have hr : ∀ p, OnRight z (f.toOrderHom p) := by
    intro p
    fin_cases p
    · exact hi
    · exact right_mono hi h
  have eq : f ≫ α = SimplexCategory.const _ _ (α.toOrderHom i) := by
    ext : 2
    funext p
    fin_cases p
    · rfl
    · exact u.symm
  have w := e _ f hr
  rw [eq] at w
  have aux (y : Chain.{v} ⦋1⦌) (d : y = pull x (SimplexCategory.const _ _ (α.toOrderHom i))) :
      ∃ b : y.obj 0 = y.obj 1, y.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = eqToHom b := by
    subst y
    exact ⟨rfl,x.map_id _⟩
  exact aux _ w

lemma fixed_chain (y : Chain.{v} m) (r : m ⟶ m)
    (h : ∀ i, r.toOrderHom i ≤ i)
    (u : ∀ i, ∃ d : y.obj (r.toOrderHom i) = y.obj i,
      y.map (homOfLE (h i)) = eqToHom d) : pull y r = y := by
  choose d g using u
  refine CategoryTheory.Functor.ext d ?_
  intro i j f
  change y.map (homOfLE (r.toOrderHom.monotone (leOfHom f))) =
    eqToHom (d i) ≫ y.map f ≫ eqToHom (d j).symm
  apply (cancel_mono (eqToHom (d j))).mp
  rw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,
    ← g i,← g j,← y.map_comp,← y.map_comp]
  rfl

/-- Collapse each right label to its first occurrence. This fixes every left vertex
and the entire prism simplex, even when the bridge is not inert. -/
lemma compress (e : Fits x z α) :
    ∃ r : m ⟶ m, Prism.map r.op z = z ∧ r ≫ α = α ∧
      (∀ i, ¬ OnRight z i → r.toOrderHom i = i) ∧
      (∀ i j, OnRight z i → OnRight z j → α.toOrderHom i = α.toOrderHom j →
        r.toOrderHom i = r.toOrderHom j) := by
  classical
  let T (i : Mot.Index m) := Finset.univ.filter (fun j =>
    stdSimplex.asOrderHom z.2 j = stdSimplex.asOrderHom z.2 i ∧ α.toOrderHom j = α.toOrderHom i ∧
      (¬ OnRight z i → j = i))
  have mem (i) : i ∈ T i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl,fun _ => rfl⟩
  let f (i) := (T i).min' ⟨i,mem i⟩
  have prop (i) := (Finset.mem_filter.mp ((T i).min'_mem ⟨i,mem i⟩)).2
  have low (i) : f i ≤ i := Finset.min'_le _ _ (mem i)
  have same (i j) (hi : OnRight z i) (hj : OnRight z j)
      (h : α.toOrderHom i = α.toOrderHom j) : f i = f j := by
    have eq : T i = T j := by
      unfold T
      simp only [hi,hj,h,not_true_eq_false,false_implies, and_true]
      rw [show stdSimplex.asOrderHom z.2 i = stdSimplex.asOrderHom z.2 j from hi.trans hj.symm]
    exact le_antisymm (Finset.min'_le _ _ (eq.symm ▸ show f j ∈ T j from Finset.min'_mem _ _))
      (Finset.min'_le _ _ (eq ▸ show f i ∈ T i from Finset.min'_mem _ _))
  have mono : Monotone f := by
    intro i j h
    by_cases hj : OnRight z j
    · by_cases k : i ≤ f j
      · exact (low i).trans k
      have g := le_of_not_ge k
      have hi := right_mono (z := z) (i := f j) ((prop j).1.trans hj) g
      exact (same i j hi hj (le_antisymm (α.toOrderHom.monotone h)
        ((prop j).2.1.symm.trans_le (α.toOrderHom.monotone g)))).le
    · exact ((low i).trans h).trans_eq ((prop j).2.2 hj).symm
  let r : m ⟶ m := SimplexCategory.mkHom ⟨f,mono⟩
  refine ⟨r,Prod.ext ?_ ?_,?_,fun i => (prop i).2.2,same⟩
  · apply fixed_chain z.1 r low
    intro i
    by_cases hi : OnRight z i
    · exact repeat_right e ((prop i).1.trans hi) (low i) (prop i).2.1
    have aux (a : Mot.Index m) (h : a ≤ i) (ha : a = i) :
        ∃ d : z.1.obj a = z.1.obj i, z.1.map (homOfLE h) = eqToHom d := by
      subst a
      exact ⟨rfl,z.1.map_id _⟩
    exact aux _ _ ((prop i).2.2 hi)
  · cases m
    exact stdSimplex.ext _ _ fun i => (prop i).1
  · ext : 2
    funext i
    exact (prop i).2.1



def OmittedLeft (d : Mot.Index m) (s : Mot.Flag m l) : Prop :=
  ∃ j, j < d ∧ ∀ t, j ∉ s t

lemma visible_left {d : Mot.Index m} (cut : Initial.Cut (stdSimplex.asOrderHom z.2) d)
    (inj : ∀ a b, OnRight z a → OnRight z b → α.toOrderHom a = α.toOrderHom b → a = b)
    (cov : Covers z α s) (vis : Visible d s) : OmittedLeft d s := by
  obtain ⟨j,ne,absent⟩ := vis
  rcases ne.lt_or_gt with h|h
  · exact ⟨j,h,absent⟩
  obtain ⟨t,a,ha,r,e⟩ := cov (α.toOrderHom j)
  exact (absent t ((inj a j r (Live.is_right cut h) e) ▸ ha)).elim

/-- In an expanded chain with distinct right labels, only the flags missing an earlier
left vertex require inductive assumptions. The new tuple simultaneously supplies the
face omitting the inserted vertex and the entire expanded cube. -/
theorem paired {d : Mot.Index m} (hd : 0 < d) (hl : d < Fin.last m.len)
    (cut : Initial.Cut (stdSimplex.asOrderHom z.2) d)
    (inj : ∀ a b, OnRight z a → OnRight z b → α.toOrderHom a = α.toOrderHom b → a = b)
    {e : Fits x z α} (H : LocalLaws hx S V e (OmittedLeft d)) :
    ∃ q : Horn.System (objects C z), Horn.CoherentOn (fun _ => True) q ∧
      ∀ a b l s h, Visible d s → q a b l s h = act hx S V e h := by
  have G : LocalLaws hx S V e (Visible d) := {
    inv := fun h u w => H.inv h u (visible_left cut inj u.2 w)
    natural := fun h u w => H.natural h u (visible_left cut inj u.2 w)
    comp := fun h g w u r => H.comp h g w u (visible_left cut inj u.2 r) }
  exact Horn.extend hd hl (coherent G)


namespace Output
open Seed
variable {d : Mot.Index m} {e : Fits x z α} (o : Fin (z.1.obj (last m)).size)

abbrev post (z : Piece.{v} m) (o : Fin (z.1.obj (last m)).size)
    (j : Mot.Index m) : power C (z.1.obj j).size ⟶ power C (z.1.obj j).size :=
  if h : j = last m then
    collect fun _ => entry C _ (Fin.cast (congrArg (fun a => (z.1.obj a).size) h.symm) o)
  else 𝟙 _

def projected (p : Horn.System (objects C z)) : Horn.System (objects C z) :=
  fun i j l s h => if i = j then p i j l s h else p i j l s h ≫ post z o j

-- The only new obligations involve the one designated output.
structure LawsAt (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)
    (e : Fits x z α) (d : Mot.Index m) (o : Fin (z.1.obj (last m)).size) : Prop where
  inv : ∀ {i l s} (h : Admissible i (last m) (s : Mot.Flag m l)),
    Fresh z α i s → OmittedLeft d s → CoreFamily (act hx S V e h ≫ entry C _ o)
  natural : ∀ {i l s} (h : Admissible i (last m) (s : Mot.Flag m l)),
    Fresh z α i s → OmittedLeft d s → ∀ {q} (a : q ⟶ l)
    (g : Admissible i (last m) (s ∘ a.toOrderHom)),
    act hx S V e g ≫ entry C _ o = (stdSimplex.map a ▷ _) ≫ act hx S V e h ≫ entry C _ o
  comp : ∀ {i j l s t u} (h : Admissible i j (s : Mot.Flag m l))
    (g : Admissible j (last m) t) (w : Admissible i (last m) u),
    Fresh z α i u → OmittedLeft d u → j < last m → (∀ r, u r = s r ∪ t r) →
    ∀ y, run (act hx S V e w ≫ entry C _ o) y =
      run (act hx S V e g ≫ entry C _ o) (run (act hx S V e h) y)

def Old (z : Piece.{v} m) (α : m ⟶ n) (s : Mot.Flag m l) :=
  ¬ Covers z α s ∨ ∀ t, ∀ b ∈ s t, OnRight z b

lemma old_of (h : Admissible i j s) (f : ¬ Fresh z α i s) : Old z α s := by
  by_cases u : Covers z α s
  · have hi : OnRight z i := by_contra fun e => f ⟨e,u⟩
    exact Or.inr fun t _ hb => right_mono hi ((h.2 t).2.2 hb).1
  exact Or.inl u

lemma old_sub {t : Mot.Flag m l} (h : Old z α s) (g : ∀ a, t a ⊆ s a) : Old z α t := by
  rcases h with h|h
  · left
    intro u
    apply h
    intro b
    obtain ⟨a,j,hj,r,e⟩ := u b
    exact ⟨a,j,g _ hj,r,e⟩
  exact Or.inr fun a _ h' => h a _ (g a h')

lemma old_system (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)
    (e : Fits x z α) : Horn.CoherentOn (Old z α) (system hx S V e) := by
  have no {i j : Mot.Index m} {l} {s : Mot.Flag m l} (h : Admissible i j s)
      (u : Fresh z α i s) (w : Old z α s) : False :=
    w.elim (fun k => k u.2) (fun k => u.1 (k 0 _ (h.2 0).1))
  exact coherent ⟨fun h u w => (no h u w).elim,fun h u w => (no h u w).elim,
    fun _ _ h u w => (no h u w).elim⟩

lemma ends (inj : ∀ a b, OnRight z a → OnRight z b → α.toOrderHom a = α.toOrderHom b → a = b)
    (h : Admissible i j s) (f : Fresh z α i s) : j = last m ∧ i < j := by
  obtain ⟨t,a,ha,r,b⟩ := f.2 (α.toOrderHom (last m))
  have eq := inj a (last m) r (right_mono r (Fin.le_last _)) b
  subst a
  exact ⟨le_antisymm (Fin.le_last _) ((h.2 t).2.2 ha).2,
    lt_of_le_of_ne (Cone.ordered h) (fun u => f.1
      (right_mono r (((h.2 t).2.2 ha).2.trans_eq u.symm)))⟩

lemma prior {p : Horn.System (objects C z)} (h : Admissible i j s) (hj : j < last m) :
    projected o p i j l s h = p i j l s h := by
  simp [projected,post,hj.ne]
  intro; rfl

lemma diag {p : Horn.System (objects C z)} (h : Admissible i (last m) s) (hi : i < last m) :
    projected o p i (last m) l s h =
      collect (fun _ => p i (last m) l s h ≫ entry C _ o) := by
  rw [projected,ite_eq_right hi.ne,post,dite_eq_left rfl]
  rfl

lemma old_projected {p : Horn.System (objects C z)} (H : Horn.CoherentOn (Old z α) p) :
    Horn.CoherentOn (Old z α) (projected o p) where
  inv := by
    intro i j l s h u
    unfold projected
    split
    · exact H.inv _ _ _ _ h u
    intro a y
    exact MotMappingCore.Pointwise.good_map (post (C := C) z o j) (H.inv _ _ _ _ h u a y)
  natural := by
    intro i j l s h u q r g
    unfold projected
    rw [H.natural _ _ _ _ h u _ r g]
    split <;> rfl
  unit := by
    intro a l s h u
    rw [projected,ite_eq_left rfl]
    exact H.unit _ _ _ h u
  comp := by
    intro a b c l s t u h g w ds dt du eq y
    have k := H.comp _ _ _ _ _ _ _ h g w ds dt du eq y
    by_cases bc : b = c
    · subst c
      have E : u = s := by
        funext r
        rw [eq,singletonFlag g,Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr (h.2 r).2.1)]
      subst u
      rw [show projected o p b b l t g = p b b l t g by simp [projected],H.unit _ _ _ g dt]
    have lt := lt_of_le_of_ne (Cone.ordered g) bc
    have ac := (Cone.ordered h).trans_lt lt
    rw [prior o h (lt.trans_le (Fin.le_last _))]
    simp only [projected,ite_eq_right bc,ite_eq_right ac.ne]
    exact congrArg ((post (C := C) z o c).app (op l)) k

variable (cut : Initial.Cut (stdSimplex.asOrderHom z.2) d)
    (inj : ∀ a b, OnRight z a → OnRight z b → α.toOrderHom a = α.toOrderHom b → a = b)
include cut inj in
lemma on_horn (H : LawsAt hx S V e d o) :
    Horn.CoherentOn (Visible d) (projected o (system hx S V e)) := by
  have R := old_projected o (old_system hx S V e)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j l s h v
    by_cases f : Fresh z α i s
    · obtain ⟨rfl,hi⟩ := ends inj h f
      rw [diag o h hi]
      intro a y
      apply Cone.good_power
      exact fun _ => H.inv h f (visible_left cut inj f.2 v) a y
    exact R.inv _ _ _ _ h (old_of h f)
  · intro i j l s h v q a g
    by_cases f : Fresh z α i s
    · obtain ⟨rfl,hi⟩ := ends inj h f
      rw [diag o h hi,diag o g hi]
      exact congrArg (fun f : Family q (power C (z.1.obj i).size) C =>
        collect (fun _ : Fin (z.1.obj (last m)).size => f))
        (H.natural h f (visible_left cut inj f.2 v) a g)
    exact R.natural _ _ _ _ h (old_of h f) q a g
  · intro i l s h _
    exact R.unit _ _ _ h (old_of h fun f => (ends inj h f).2.false)
  · intro i j k l s t u h g w _ _ v eq y
    by_cases f : Fresh z α i u
    · obtain ⟨rfl,hi⟩ := ends inj w f
      rcases (Fin.le_last j).eq_or_lt with rfl|hj
      · have E : u = s := by
          funext r
          rw [eq,singletonFlag g,Set.union_eq_self_of_subset_right
            (Set.singleton_subset_iff.mpr (h.2 r).2.1)]
        subst u
        rw [R.unit _ _ _ g (old_of g fun a => (ends inj g a).2.false)]
      rw [diag o w hi,diag o g hj,prior o h hj]
      funext b
      exact H.comp h g w f (visible_left cut inj f.2 v) hj eq y
    have r := old_of w f
    exact R.comp _ _ _ _ _ _ _ h g w (old_sub r (fun a => by rw [eq]; exact Set.subset_union_left))
      (old_sub r (fun a => by rw [eq]; exact Set.subset_union_right)) r eq y


structure Filled (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)
    (e : Fits x z α) (d : Mot.Index m) (o : Fin (z.1.obj (last m)).size) where
  long : ∀ {l} {s : Mot.Flag m l}, Admissible 0 (last m) s →
    Family l (power C (z.1.obj 0).size) C
  inv : ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)), CoreFamily (long h)
  natural : ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l))
    {q} (a : q ⟶ l) (g : Admissible 0 (last m) (s ∘ a.toOrderHom)),
    long g = (stdSimplex.map a ▷ _) ≫ long h
  known : ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)),
    Visible d s → long h = act hx S V e h ≫ entry C _ o
  comp : ∀ {j l s t u} (h : Admissible 0 j (s : Mot.Flag m l))
    (g : Admissible j (last m) t) (w : Admissible 0 (last m) u),
    0 < j → j < last m → (∀ r, u r = s r ∪ t r) →
    ∀ y, run (long w) y = run (act hx S V e g ≫ entry C _ o) (run (act hx S V e h) y)

include cut inj in
theorem fill (hd : 0 < d) (hl : d < last m) (H : LawsAt hx S V e d o) :
    Nonempty (Filled hx S V e d o) := by
  obtain ⟨p,N,E⟩ := Horn.extend hd hl (on_horn o cut inj H)
  refine ⟨⟨fun {l s} h => p _ _ _ _ h ≫ entry C _ o,?_,?_,?_,?_⟩⟩
  · intro l s h a y
    exact MotMappingCore.Pointwise.good_map (entry C _ o) (N.inv _ _ _ _ h trivial a y)
  · intro l s h q a g
    rw [N.natural _ _ _ _ h trivial q a g]
    rfl
  · intro l s h v
    rw [E _ _ _ _ h v,diag o h (hd.trans hl)]
    rfl
  · intro j l s t u h g w hj hk eq y
    have k := N.comp _ _ _ _ _ _ _ h g w trivial trivial trivial eq y
    rw [E _ _ _ _ h (shortVisible hd hl h (.inr hk.ne)),
        E _ _ _ _ g (shortVisible hd hl g (.inl hj.ne')),prior o h hk,diag o g hk] at k
    exact congrFun k o

lemma shift_lower {j : Mot.Index n} {s : Mot.Flag ⦋n.len+1⦌ l}
    (g : Admissible j.succ (last n).succ s) :
    imageFlag (shiftOp n) (imageFlag (lower n) s) = s := by
  funext t
  have fix (a : Mot.Index ⦋n.len+1⦌) (ha : a ∈ s t) :
      (shiftOp n).toOrderHom ((lower n).toOrderHom a) = a := by
    have w : j.succ ≤ a := ((g.2 t).2.2 ha).1
    apply Fin.ext
    change a.val - 1 + 1 = a.val
    exact Nat.sub_add_cancel (le_trans (Nat.succ_le_succ (Nat.zero_le j.val)) w)
  ext b
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    rwa [fix a ha]
  · intro hb
    exact ⟨_,⟨b,hb,rfl⟩,fix b hb⟩

variable (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x)

def seed_fill (o : Fin (x.obj (last n)).size) :
    Filled hx S V (fits_prepend x (Bridge.inclusion (composite x) o)) 0 o where
  long h := S.long o h
  inv h := S.core o h
  natural h := S.natural o h
  known := by
    intro l s h v
    obtain ⟨a,ne,w⟩ := v
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
    have d := prefix_omit (hx := hx) (Bridge.inclusion (composite x) o) h j w
    rw [act_domain hx S V _ h d]
    exact S.prescribed o _ h d
  comp := by
    intro a l s t u h g w ha hb eq y
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha.ne'
    let v := Bridge.inclusion (composite x) o
    have d := prefix_domain (hx := hx) v h (Fin.succ_lt_succ_iff.mp hb)
    have r : OnRight (test x o) j.succ := Live.is_right (Live.prepend_cut x v) (Fin.succ_pos j)
    have Y := act_right hx S V (fits_prepend x v) g r
    have G : Admissible j (last n) (imageFlag (lower n) t) := admissible_image (lower n) g
    have E : act hx S V (fits_prepend x v) g = S.act G :=
      eq_of_heq (Y.trans (S.read G))
    rw [act_domain hx S V _ h d,E]
    exact S.cut o (fits_prepend x v) j h G w d
      (fun b => by rw [shift_lower g]; exact eq b) y

structure AtFlag (e : Fits x z α) (h : Admissible i j s) (o : Fin (z.1.obj j).size) : Prop where
  inv : CoreFamily (act hx S V e h ≫ entry C _ o)
  natural : ∀ {q} (a : q ⟶ l) (g : Admissible i j (s ∘ a.toOrderHom)),
    act hx S V e g ≫ entry C _ o = (stdSimplex.map a ▷ _) ≫ act hx S V e h ≫ entry C _ o
  comp : ∀ {b t u} (g : Admissible i b (t : Mot.Flag m l)) (w : Admissible b j u),
    i < b → b < j → (∀ r, s r = t r ∪ u r) →
    ∀ y, run (act hx S V e h ≫ entry C _ o) y =
      run (act hx S V e w ≫ entry C _ o) (run (act hx S V e g) y)

structure Consistent (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (V : Values C x) : Prop where
  point : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)), Fresh z α i s →
    ∀ o, AtFlag hx S V e h o
  labels : ∀ {m} {z : Piece.{v} m} {α β : m ⟶ n} (e : Fits x z α) (f : Fits x z β),
    Agree z α β → ∀ {i j l s} (h : Admissible i j (s : Mot.Flag m l)) d b,
    V e h d = V f h b
  restrict : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {q} (a : q ⟶ m) {i j l s} (h : Admissible i j (s : Mot.Flag q l)) d b,
    V (e.pre a) h d = V e (admissible_image a h) b
  compare : ∀ {m} {z w : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α) (f : Fits x w α)
    {a}, Cut (stdSimplex.asOrderHom z.2) a → Cut (stdSimplex.asOrderHom w.2) a →
    ∀ {i j}, i ≤ a → a < j → ∀ {o p}, Live.Linked z w a j o p →
    ∀ {l s} (h : Admissible i j (s : Mot.Flag m l)) d b,
    HEq (V e h d ≫ entry C _ o) (V f h b ≫ entry C _ p)



lemma unit_act (e : Fits x z α) (h : Admissible i i s) :
    ∀ y, run (act hx S V e h) y = y := by
  have d : Old z α s := by
    by_cases r : OnRight z i
    · exact Or.inr fun a _ w => right_mono r ((h.2 a).2.2 w).1
    left
    intro b
    obtain ⟨t,p,hp,u,_⟩ := b 0
    rw [singletonFlag h t,Set.mem_singleton_iff] at hp
    exact r (hp ▸ u)
  exact (old_system hx S V e).unit i l s h d

omit [C.Quasicategory] in
lemma entries_ext {A : SSet.{v}} {k : ℕ} {f g : A ⟶ power C k}
    (h : ∀ o, f ≫ entry C _ o = g ≫ entry C _ o) : f = g :=
  congrArg collect (funext h)

theorem assemble (T : Consistent hx S V) : Laws hx S V where
  inv := by
    intro m z α e i j l s h f a y
    rw [← act_fresh hx S V e h f]
    apply Cone.good_power
    intro o
    exact (T.point e h f o).inv a y
  natural := by
    intro m z α e i j l s h f q a g
    rw [← act_fresh hx S V e h f]
    apply entries_ext
    intro o
    exact (T.point e h f o).natural a g
  comp := by
    intro m z α e i j k l s t u h g w f eq y
    rw [← act_fresh hx S V e w f]
    rcases (Cone.ordered h).eq_or_lt with rfl|hi
    · have E : u = t := by
        funext r
        rw [eq,singletonFlag h,Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (g.2 r).1)]
      subst u
      rw [unit_act hx S V e h]
    rcases (Cone.ordered g).eq_or_lt with rfl|hj
    · have E : u = s := by
        funext r
        rw [eq,singletonFlag g,Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr (h.2 r).2.1)]
      subst u
      rw [unit_act hx S V e g]
    funext o
    exact (T.point e w f o).comp h g hi hj eq y
  labels := T.labels
  restrict := T.restrict
  compare := T.compare

theorem finish_of_outputs (T : Consistent hx S V) : Finished P :=
  finish (assemble hx S V T)

omit [C.Quasicategory] in
lemma filled_at {e : Fits x z α} (B : Filled hx S V e d o)
    (read : ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)),
      act hx S V e h ≫ entry C _ o = B.long h)
    (h : Admissible 0 (last m) s) : AtFlag hx S V e h o where
  inv := by rw [read h]; exact B.inv h
  natural := by
    intro q a g
    rw [read g,read h]
    exact B.natural h a g
  comp := by
    intro j t u g w hi hj eq y
    rw [read h]
    exact B.comp g w h hi hj eq y


omit [C.Quasicategory] in
lemma lawsAt_of {e : Fits x z α}
    (prev : ∀ {i l s} (h : Admissible i (last m) (s : Mot.Flag m l)),
      Fresh z α i s → OmittedLeft d s → AtFlag hx S V e h o)
    (unit : ∀ {i l s} (h : Admissible i i (s : Mot.Flag m l)),
      ∀ y, run (act hx S V e h) y = y) :
    LawsAt hx S V e d o where
  inv h f k := (prev h f k).inv
  natural h f k := (prev h f k).natural
  comp := by
    intro i j l s t u h g w f k hj eq y
    rcases (Cone.ordered h).eq_or_lt with rfl|hi
    · have E : u = t := by
        funext r
        rw [eq,singletonFlag h,Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (g.2 r).1)]
      subst u
      rw [unit h]
    exact (prev w f k).comp h g hi hj eq y

/- The inductive step at a normalized bridge needs coherence for earlier omissions
only at the designated output. -/
include cut inj in
theorem step {e : Fits x z α} (hd : 0 < d) (hl : d < last m)
    (prev : ∀ {i l s} (h : Admissible i (last m) (s : Mot.Flag m l)),
      Fresh z α i s → OmittedLeft d s → AtFlag hx S V e h o) :
    Nonempty (Filled hx S V e d o) :=
  fill o cut inj hd hl (lawsAt_of o hx S V prev (fun h => unit_act hx S V e h))

omit [C.Quasicategory] in
lemma read_filled {e : Fits x z α} (B : Filled hx S V e d o)
    (cut : Initial.Cut (stdSimplex.asOrderHom z.2) d)
    (sur : ∀ b, ∃ a, OnRight z a ∧ α.toOrderHom a = b)
    (read : ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)),
      Fresh z α 0 s → ¬ Visible d s → act hx S V e h ≫ entry C _ o = B.long h)
    (h : Admissible 0 (last m) s) :
    act hx S V e h ≫ entry C _ o = B.long h := by
  by_cases k : Visible d s
  · exact (B.known h k).symm
  refine read h ⟨?_,?_⟩ k
  · intro hr
    exact (by decide : (1 : Fin 2) ≠ 0) (hr.symm.trans ((cut _).mpr (Fin.zero_le _)))
  intro b
  obtain ⟨a,r,u⟩ := sur b
  have ne : a ≠ d := by
    rintro rfl
    exact (by decide : (1 : Fin 2) ≠ 0) (r.symm.trans ((cut _).mpr le_rfl))
  by_contra N
  exact k ⟨a,ne,fun t ht => N ⟨t,a,ht,r,u⟩⟩

end Output

/- For each output, end the left chain at its input fiber and replace all right
vertices by that endpoint. Reduce this chain on the support of the flag. The
right labels are recorded separately, so even a degenerate right simplex
retains its prescribed boundary. -/
namespace Normal
open Seed
variable {X : SSet.{v+1}}

/-- A nondegenerate simplex recording just the vertices visited by a flag.
The map to its ordinal is determined only on the support of the flag. -/
structure Reduction (y : X.obj (op m)) (s : Mot.Flag m l) where
  dim : ℕ
  cell : X.nonDegenerate dim
  index : m ⟶ ⦋dim⦌
  onto : ∀ b, ∃ t, ∃ a ∈ s t, index.toOrderHom a = b
  read : ∀ {q} (r : q ⟶ m), (∀ a, ∃ t, r.toOrderHom a ∈ s t) →
    X.map r.op y = X.map (r ≫ index).op cell.val

variable {y : X.obj (op m)}

lemma reduce (y : X.obj (op m)) (h : Admissible i j s) :
    Nonempty (Reduction y s) := by
  cases m
  obtain ⟨r,fix,mem⟩ := retractFlag h
  obtain ⟨d,f,hf,u,E⟩ := X.exists_nonDegenerate (X.map r.op y)
  have rr : r ≫ r = r := by
    ext : 2
    funext a
    obtain ⟨t,ht⟩ := mem a
    exact fix t _ ht
  have hrf : Epi (r ≫ f) := by
    -- A nondegenerate simplex can have no redundant vertices.
    have e' : X.map (r ≫ f).op u.val = X.map f.op u.val := by
      rw [op_comp,X.map_comp,types_comp_apply,← E,← types_comp_apply,← X.map_comp,← op_comp,rr]
    obtain ⟨⟨g⟩⟩ := isSplitEpi_of_epi f
    have w : X.map (g.section_ ≫ r ≫ f).op u.val = u.val := by
      rw [op_comp,X.map_comp,types_comp_apply,e',← types_comp_apply,← X.map_comp,← op_comp,
        g.id,op_id,X.map_id]
      rfl
    have hm := X.mono_of_nonDegenerate u _ _ w
    have hin := SimplexCategory.mono_iff_injective.mp hm
    apply SimplexCategory.epi_iff_surjective.mpr
    exact Function.Surjective.of_comp (Finite.surjective_of_injective hin)
  refine ⟨⟨d,u,r ≫ f,?_,?_⟩⟩
  · intro b
    obtain ⟨a,ha⟩ := SimplexCategory.epi_iff_surjective.mp hrf b
    obtain ⟨t,ht⟩ := mem a
    exact ⟨t,_,ht,by
      change f.toOrderHom (r.toOrderHom (r.toOrderHom a)) = b
      rw [fix t _ ht]; exact ha⟩
  · intro q a ha
    have ar : a ≫ r = a := by
      ext : 2
      funext b
      obtain ⟨t,ht⟩ := ha b
      exact fix t _ ht
    rw [← Category.assoc,ar,op_comp,X.map_comp,types_comp_apply,← E,
      ← types_comp_apply,← X.map_comp,← op_comp,ar]

def Reduction.pre {a : q ⟶ m} {t : Mot.Flag q l} (R : Reduction y (imageFlag (a : q ⟶ m) t)) :
    Reduction (X.map a.op y) t where
  dim := R.dim
  cell := R.cell
  index := a ≫ R.index
  onto b := by
    obtain ⟨u,_,⟨v,hv,rfl⟩,e⟩ := R.onto b
    exact ⟨u,v,hv,e⟩
  read r hr := by
    rw [← types_comp_apply,← X.map_comp,← op_comp,← Category.assoc]
    apply R.read
    intro b
    obtain ⟨u,hu⟩ := hr b
    exact ⟨u,_,hu,rfl⟩


def Reduction.data (R : Reduction y s) (u : m ⟶ m) :
    Σ d, X.nonDegenerate d × (m ⟶ ⦋d⦌) := ⟨R.dim,R.cell,u ≫ R.index⟩

lemma Reduction.unique (A B : Reduction y s) (r : m ⟶ m) (fix : Fixes r s)
    (mem : ∀ a, ∃ t, r.toOrderHom a ∈ s t) : A.data r = B.data r := by
  cases m
  have epi (R : Reduction y s) : Epi (r ≫ R.index) := by
    apply SimplexCategory.epi_iff_surjective.mpr
    intro b
    obtain ⟨t,a,ha,eq⟩ := R.onto b
    refine ⟨a,?_⟩
    change R.index.toOrderHom (r.toOrderHom a) = b
    rwa [fix t _ ha]
  have ua := A.read r mem
  have ub := B.read r mem
  have ea := epi A
  have eb := epi B
  cases A with | mk d a f ha ra =>
    cases B with | mk k b g hb rb =>
      dsimp only at ua ub ea eb
      have eq := X.unique_nonDegenerate_dim _ _ a ua _ b ub
      subst k
      have e := X.unique_nonDegenerate_simplex _ _ a ua _ b ub
      have u := X.unique_nonDegenerate_map _ _ a ua _ b ub
      simp only [data,e,u]

/-- Any construction which reads the index map only on visible vertices
descends to the unique reduced cell. -/
lemma Reduction.independent {T : Sort*}
    (G : ∀ d, X.nonDegenerate d → (m ⟶ ⦋d⦌) → T)
    (locality : ∀ d u f g, (∀ t, ∀ a ∈ s t, f.toOrderHom a = g.toOrderHom a) →
      G d u f = G d u g)
    (h : Admissible i j s) (A B : Reduction y s) :
    G A.dim A.cell A.index = G B.dim B.cell B.index := by
  obtain ⟨r,fix,mem⟩ := retractFlag h
  have aux (R : Reduction y s) :
      G R.dim R.cell R.index = G (R.data r).1 (R.data r).2.1 (R.data r).2.2 := by
    apply locality
    intro t a ha
    exact congrArg R.index.toOrderHom (fix t _ ha).symm
  rw [aux A,aux B,A.unique B r fix mem]


lemma Reduction.first (R : Reduction y s) (h : Admissible i j s) :
    R.index.toOrderHom i = 0 := by
  obtain ⟨t,a,ha,e⟩ := R.onto 0
  exact le_antisymm ((R.index.toOrderHom.monotone ((h.2 t).2.2 ha).1).trans_eq e) (Fin.zero_le _)

lemma Reduction.last_eq (R : Reduction y s) (h : Admissible i j s) :
    R.index.toOrderHom j = Fin.last R.dim := by
  obtain ⟨t,a,ha,e⟩ := R.onto (Fin.last _)
  exact le_antisymm (Fin.le_last _) (e.symm.trans_le
    (R.index.toOrderHom.monotone ((h.2 t).2.2 ha).2))

lemma Reduction.small (R : Reduction y s) {k : ℕ} (f : m ⟶ ⦋k⦌) (u : X.obj (op ⦋k⦌))
    (h : Admissible i j s)
    (e : ∀ r : m ⟶ m, (∀ a, ∃ t, r.toOrderHom a ∈ s t) →
      X.map r.op y = X.map (r ≫ f).op u) :
    R.dim ≤ k ∧ (R.dim = k → ∀ b, ∃ t, ∃ a ∈ s t, f.toOrderHom a = b) := by
  obtain ⟨r,fix,mem⟩ := retractFlag h
  have ep : Epi (r ≫ R.index) := by
    apply SimplexCategory.epi_iff_surjective.mpr
    intro b
    obtain ⟨t,a,ha,eq⟩ := R.onto b
    refine ⟨a,?_⟩
    change R.index.toOrderHom (r.toOrderHom a) = b
    rwa [fix t _ ha]
  obtain ⟨⟨g⟩⟩ := isSplitEpi_of_epi (r ≫ R.index)
  have w : X.map (g.section_ ≫ r ≫ f).op u = R.cell.val := by
    rw [op_comp,X.map_comp,types_comp_apply,← e r mem,R.read r mem,
      ← types_comp_apply,← X.map_comp,← op_comp,g.id,op_id,X.map_id]
    rfl
  have hm := X.mono_of_nonDegenerate R.cell _ _ w
  have hin := SimplexCategory.mono_iff_injective.mp hm
  refine ⟨?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ hin
  · intro eq b
    subst k
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective hin b
    obtain ⟨t,ht⟩ := mem (g.section_.toOrderHom a)
    exact ⟨t,_,ht,ha⟩

lemma Reduction.sub {t : Mot.Flag m q} (R : Reduction y s) (B : Reduction y t)
    (g : Admissible i j t) (sub : ∀ b, ∃ a, t b ⊆ s a) :
    B.dim ≤ R.dim ∧ (B.dim = R.dim → ∀ u, ∃ b, ∃ a ∈ t b, R.index.toOrderHom a = u) := by
  apply B.small R.index R.cell.val g
  intro r mem
  apply R.read
  intro a
  obtain ⟨b,hb⟩ := mem a
  obtain ⟨c,hc⟩ := sub b
  exact ⟨c,hc hb⟩


open MotDay.Core
section Words
variable {a b : Mot.Index m} {U T : PointedArity.{v+1}} {Y Z : Chain.{v} m}

lemma trunc_obj {u : Y.obj a ⟶ U} {v : Z.obj a ⟶ U}
    (h : extend Y a u = extend Z a v) (hi : i ≤ a) : Y.obj i = Z.obj i :=
  (left Y a hi (Q := U)).symm.trans
    ((congrArg (fun A : Chain.{v} m => A.obj i) h).trans (left Z a hi))

lemma trunc_map {u : Y.obj a ⟶ U} {v : Z.obj a ⟶ U}
    (h : extend Y a u = extend Z a v) (hj : a < j) :
    u = eqToHom (trunc_obj h le_rfl) ≫ v := by
  let read (A : Chain.{v} m) {P Q : PointedArity.{v+1}}
      (e : P = A.obj a) (f : A.obj j = Q) :=
    eqToHom e ≫ A.map (homOfLE hj.le) ≫ eqToHom f
  have eval (A : Chain.{v} m) (t : A.obj a ⟶ U) {P : PointedArity.{v+1}} (e : P = A.obj a) :
      read (extend A a t) (e.trans (left A a le_rfl).symm) (right A a hj.not_ge) =
        eqToHom e ≫ t := by
    simp only [read,extend,Cone.arrow,dite_eq_right hj.not_ge,dite_eq_left le_rfl,
      show homOfLE (show a ≤ a from le_rfl) = 𝟙 a from rfl,A.map_id,Category.id_comp,
      Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
    erw [eqToHom_trans_assoc]
  have same (A B : Chain.{v} m) (e : A = B) {P : PointedArity.{v+1}}
      (f : P = A.obj a) (g : A.obj j = U) (p : P = B.obj a) (q : B.obj j = U) :
      read A f g = read B p q := by subst B; rfl
  have E := same _ _ h (rfl.trans (left Y a le_rfl).symm) (right Y a hj.not_ge)
    ((trunc_obj h le_rfl).trans (left Z a le_rfl).symm) (right Z a hj.not_ge)
  rw [eval Y u rfl,eval Z v (trunc_obj h le_rfl),eqToHom_refl,Category.id_comp] at E
  exact E

lemma replace_end (Y : Chain.{v} m) (u : Y.obj a ⟶ U) (v : Y.obj a ⟶ T) :
    extend (extend Y a u) a (eqToHom (left Y a le_rfl) ≫ v) = extend Y a v := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    by_cases hi : i ≤ a
    · exact (left _ _ hi).trans ((left Y a hi).trans (left Y a hi).symm)
    exact (right _ _ hi).trans (right Y a hi).symm
  · intro i j f
    by_cases hj : j ≤ a
    · simp only [extend,Cone.arrow,dite_eq_left hj,Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_trans]
    by_cases hi : i ≤ a
    · simp only [extend,Cone.arrow,dite_eq_right hj,dite_eq_left hi,dite_eq_left le_rfl,
        Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans_assoc,eqToHom_trans_assoc,eqToHom_refl,
        Category.id_comp,eqToHom_trans]
    · simp [extend,Cone.arrow,hj,hi]
      erw [eqToHom_trans,eqToHom_trans]

lemma change_end {u : Y.obj a ⟶ U} {v : Z.obj a ⟶ U}
    (h : extend Y a u = extend Z a v) (t : Z.obj a ⟶ T) :
    extend Y a (eqToHom (trunc_obj h le_rfl) ≫ t) = extend Z a t := by
  rw [← replace_end Y u,← replace_end Z v]
  have aux (A B : Chain.{v} m) (e : A = B) (f : A.obj a = Z.obj a) (g : B.obj a = Z.obj a) :
      extend A a (eqToHom f ≫ t) = extend B a (eqToHom g ≫ t) := by subst B; rfl
  erw [eqToHom_trans_assoc]
  apply aux _ _ h


def word (Y : Chain.{v} m) (l : a < b) (h : b ≤ j) (o : Fin (Y.obj j).size) : Chain.{v} m :=
  extend Y a (Q := ⟨arity (Y.map (homOfLE h)) o⟩)
    (Bridge.restrictTo (Y.map (homOfLE h)) o (Y.map (homOfLE l.le)))

lemma restrict_eq {A B R T : PointedArity.{v+1}} (e : A = B)
    (u : A ⟶ R) (v : B ⟶ R) (φ : R ⟶ T) (o : Fin T.size)
    (test : ∀ p, φ p = some o →
      (show A ⟶ (⟨1⟩ : PointedArity.{v+1}) from Bridge.output u p) =
      eqToHom e ≫ (show B ⟶ (⟨1⟩ : PointedArity.{v+1}) from Bridge.output v p)) :
    (show A ⟶ (⟨arity φ o⟩ : PointedArity.{v+1}) from Bridge.restrictTo φ o u) =
      eqToHom e ≫ (show B ⟶ (⟨arity φ o⟩ : PointedArity.{v+1}) from Bridge.restrictTo φ o v) := by
  subst B
  rw [eqToHom_refl,Category.id_comp]
  apply funext
  apply (Bridge.same_iff φ o u v).mpr
  intro x p hp
  have w := test p hp
  rw [eqToHom_refl,Category.id_comp] at w
  have E := congrFun (show Bridge.output u p = Bridge.output v p from w) x
  unfold Bridge.output at E
  split_ifs at E <;> simp_all

lemma common_word {R R' T T' : PointedArity.{v+1}} (e : R = R') (f : T = T')
    (u : Y.obj a ⟶ R) (v : Z.obj a ⟶ R') (φ : R ⟶ T) (ψ : R' ⟶ T')
    (o : Fin T.size) (p : Fin T'.size) (eq : HEq φ ψ) (op : o.val = p.val)
    (init : ∃ g : Y.obj a ⟶ (⟨1⟩ : PointedArity.{v+1}),
      ∃ k : Z.obj a ⟶ (⟨1⟩ : PointedArity.{v+1}), extend Y a g = extend Z a k)
    (l : a < b)
    (test : ∀ r s, r.val = s.val → φ r = some o → ψ s = some p →
      extend Y a (Q := ⟨1⟩) (Bridge.output u r) = extend Z a (Q := ⟨1⟩) (Bridge.output v s)) :
    extend Y a (Q := ⟨arity φ o⟩) (Bridge.restrictTo φ o u) =
      extend Z a (Q := ⟨arity ψ p⟩) (Bridge.restrictTo ψ p v) := by
  subst R' T'
  cases eq_of_heq eq
  cases Fin.ext op
  obtain ⟨g,k,h⟩ := init
  have E := restrict_eq (trunc_obj h le_rfl) u v φ o
    (fun r hr => trunc_map (test r r rfl hr hr) l)
  exact (congrArg (extend Y a (Q := ⟨arity φ o⟩)) E).trans (change_end h _)

lemma linked_word (e : Fits x z α) (f : Fits x w α)
    (hz : Cut (stdSimplex.asOrderHom z.2) a) (hw : Cut (stdSimplex.asOrderHom w.2) a)
    (l : a < b) (h : b ≤ j) {o p} (u : Live.Linked z w a j o p) :
    word z.1 l h o = word w.1 l h p := by
  let r := SimplexCategory.mkOfLe b j h
  have E : pull z.1 r = pull w.1 r := by
    apply (e _ r ?_).trans (f _ r ?_).symm
    · intro i
      exact Live.is_right hz (l.trans_le (r.toOrderHom.monotone (Fin.zero_le i)))
    · intro i
      exact Live.is_right hw (l.trans_le (r.toOrderHom.monotone (Fin.zero_le i)))
  have A : z.1.obj b = w.1.obj b := congrArg (fun y : Chain.{v} ⦋1⦌ => y.obj 0) E
  have B : z.1.obj j = w.1.obj j := congrArg (fun y : Chain.{v} ⦋1⦌ => y.obj 1) E
  have M : HEq (z.1.map (homOfLE h)) (w.1.map (homOfLE h)) := by
    change HEq ((pull z.1 r).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      ((pull w.1 r).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    rw [E]
  exact common_word (Y := z.1) (Z := w.1) A B (z.1.map (homOfLE l.le))
    (w.1.map (homOfLE l.le)) _ _ o p M u.1 ⟨_,_,u.last (l.trans_le h)⟩ l (u.2 b l h)


lemma word_pull (Y : Chain.{v} m) (r : q ⟶ m) {d k p : Mot.Index q}
    (hf : ∀ t, r.toOrderHom t ≤ a ↔ t ≤ d)
    (l : d < k) (h : k ≤ p) (o : Fin (Y.obj (r.toOrderHom p)).size) :
    word (pull Y r) l h o = pull (word Y (lt_of_not_ge (mt (hf k).mp l.not_ge))
      (r.toOrderHom.monotone h) o) r := by
  unfold word
  rw [extend_pull _ _ _ r d hf]
  apply congrArg (extend (pull Y r) d (Q := ⟨arity (Y.map (homOfLE (r.toOrderHom.monotone h))) o⟩))
  have E : (pull Y r).map (homOfLE l.le) = Y.map (homOfLE ((hf d).mpr le_rfl)) ≫
      Y.map (homOfLE (lt_of_not_ge (mt (hf k).mp l.not_ge)).le) := by
    rw [← Y.map_comp]; rfl
  rw [E]
  exact Category.assoc (Y.map (homOfLE ((hf d).mpr le_rfl)))
    (Y.map (homOfLE (lt_of_not_ge (mt (hf k).mp l.not_ge)).le))
    (show Y.obj (r.toOrderHom k) ⟶
      (⟨arity (Y.map (homOfLE (r.toOrderHom.monotone h))) o⟩ : PointedArity.{v+1}) from
      Bridge.project (Y.map (homOfLE (r.toOrderHom.monotone h))) o)

lemma word_repeat (e : Fits x z α) {b' : Mot.Index m}
    (l : a < b) (h : b ≤ j) (l' : a < b') (h' : b' ≤ j)
    (r : OnRight z b) (le : b ≤ b') (eq : α.toOrderHom b = α.toOrderHom b')
    (o : Fin (z.1.obj j).size) :
    word z.1 l h o = word z.1 l' h' o := by
  obtain ⟨d,g⟩ := repeat_right e r le eq
  have aux {R R' : PointedArity.{v+1}} (u : z.1.obj a ⟶ R) (v : R' ⟶ z.1.obj j)
      (E : R = R') :
      extend z.1 a (Q := ⟨arity (eqToHom E ≫ v) o⟩)
        (Bridge.restrictTo (eqToHom E ≫ v) o u) =
      extend z.1 a (Q := ⟨arity v o⟩) (Bridge.restrictTo v o (u ≫ eqToHom E)) := by
    subst R'
    rw [eqToHom_refl,Category.id_comp,Category.comp_id]
  have e₁ : z.1.map (homOfLE h) = eqToHom d ≫ z.1.map (homOfLE h') := by
    rw [← g,← z.1.map_comp]; rfl
  have e₂ : z.1.map (homOfLE l'.le) = z.1.map (homOfLE l.le) ≫ eqToHom d := by
    rw [← g,← z.1.map_comp]; rfl
  unfold word
  rw [e₁,e₂]
  exact aux _ _ d

end Words

section Codes
variable {a b : Mot.Index m}

lemma choices (h : Admissible i j s) (d : Fresh z α i s) :
    ∃ a b : Mot.Index m, Cut (stdSimplex.asOrderHom z.2) a ∧
      a < b ∧ b ≤ j ∧ α.toOrderHom b = 0 := by
  obtain ⟨a,H⟩ := find_cut (stdSimplex.asOrderHom z.2)
    ⟨i,(show ∀ t : Fin 2, t ≠ 1 → t = 0 by intro t ht; omega) _ d.1⟩
  obtain ⟨t,b,hb,u,v⟩ := d.2 0
  exact ⟨a,b,H,after _ H u,((h.2 t).2.2 hb).2,v⟩

def leftChain (h : Admissible i j s) (d : Fresh z α i s)
    (o : Fin (z.1.obj j).size) : Chain.{v} m :=
  let H := (choices h d).choose_spec.choose_spec
  word z.1 H.2.1 H.2.2.1 o

lemma chain_eq (e : Fits x z α) (h : Admissible i j s) (d : Fresh z α i s)
    (o : Fin (z.1.obj j).size) (ha : Cut (stdSimplex.asOrderHom z.2) a)
    (l : a < b) (u : b ≤ j) (v : α.toOrderHom b = 0) :
    leftChain h d o = word z.1 l u o := by
  have aux {c k : Mot.Index m} (hc : Cut (stdSimplex.asOrderHom z.2) c)
      (hk : c < k) (hj : k ≤ j) (h0 : α.toOrderHom k = 0) :
      word z.1 hk hj o = word z.1 l u o := by
    cases cut_unique _ ha hc
    rcases le_total k b with w|w
    · exact word_repeat e hk hj l u (Live.is_right ha hk) w (h0.trans v.symm) o
    · exact (word_repeat e l u hk hj (Live.is_right ha l) w (v.trans h0.symm) o).symm
  have H := (choices h d).choose_spec.choose_spec
  exact aux H.1 H.2.1 H.2.2.1 H.2.2.2

/-- The two flags record separately when left vertices and right labels occur.
The final reduced vertex can be absent from the left flag. In that case the
value comes from the face omitting the inserted vertex. -/
structure Code (n l : SimplexCategory) where
  dim : ℕ
  cell : Comparison.Base.{v}.nonDegenerate dim
  lhs : Mot.Flag ⦋dim⦌ l
  rhs : Mot.Flag n l
  out : ℕ

def code (z : Piece.{v} m) (α : m ⟶ n) (s : Mot.Flag m l) (o : ℕ)
    (k : ℕ) (u : Comparison.Base.{v}.nonDegenerate k) (f : m ⟶ ⦋k⦌) : Code.{v} n l :=
  ⟨k,u,fun t => f.toOrderHom '' {i | i ∈ s t ∧ ¬ OnRight z i},
   fun t => α.toOrderHom '' {i | i ∈ s t ∧ OnRight z i},o⟩

abbrev Red (Y : Chain.{v} m) (s : Mot.Flag m l) :=
  Reduction (X := Comparison.Base.{v}) (m := m) Y s

def key (h : Admissible i j s) (d : Fresh z α i s)
    (o : Fin (z.1.obj j).size) : Code.{v} n l :=
  let R : Red (leftChain h d o) s := (reduce (X := Comparison.Base) _ h).some
  code z α s o.val R.dim R.cell R.index

lemma key_eq (h : Admissible i j s) (d : Fresh z α i s) (o : Fin (z.1.obj j).size)
    (Y : Chain.{v} m) (E : leftChain h d o = Y) (R : Red Y s) :
    key h d o = code z α s o.val R.dim R.cell R.index := by
  subst Y
  apply Reduction.independent (code z α s o.val) _ h _ R
  intro k u f g he
  unfold code
  congr 1
  funext t
  exact Set.image_congr (fun a ha => he t a ha.1)

lemma key_pre (e : Fits x z α) (r : q ⟶ m) {i j : Mot.Index q} {s : Mot.Flag q l}
    (h : Admissible i j s) (d : Fresh (Prism.map r.op z) (r ≫ α) i s)
    (g : Fresh z α (r.toOrderHom i) (imageFlag r s))
    (o : Fin (z.1.obj (r.toOrderHom j)).size) :
    key h d o = key (admissible_image r h) g o := by
  obtain ⟨c,k,hc,hk,hj,h0⟩ := choices h d
  obtain ⟨a,_,ha,_⟩ := choices (admissible_image r h) g
  have hf : ∀ t, r.toOrderHom t ≤ a ↔ t ≤ c := fun t => (ha _).symm.trans (hc t)
  let Y := leftChain (admissible_image r h) g o
  have E : leftChain h d o = pull Y r := by
    unfold Y
    rw [chain_eq (e.pre r) h d o hc hk hj h0,
      chain_eq e _ g o ha (lt_of_not_ge (mt (hf k).mp hk.not_ge)) (r.toOrderHom.monotone hj) h0]
    exact word_pull z.1 r hf hk hj o
  let R : Red Y (imageFlag r s) := (reduce (X := Comparison.Base) Y (admissible_image r h)).some
  rw [key_eq h d o _ E (Reduction.pre (a := r) (t := s) R),key_eq _ g o Y rfl R]
  unfold code
  congr 1
  · funext t
    ext b
    constructor
    · rintro ⟨v,⟨hv,w⟩,rfl⟩
      exact ⟨_,⟨⟨v,hv,rfl⟩,w⟩,rfl⟩
    · rintro ⟨_,⟨⟨v,hv,rfl⟩,w⟩,rfl⟩
      exact ⟨v,⟨hv,w⟩,rfl⟩
  · funext t
    ext b
    constructor
    · rintro ⟨v,⟨hv,w⟩,rfl⟩
      exact ⟨_,⟨⟨v,hv,rfl⟩,w⟩,rfl⟩
    · rintro ⟨_,⟨⟨v,hv,rfl⟩,w⟩,rfl⟩
      exact ⟨v,⟨hv,w⟩,rfl⟩


lemma key_change (h : Admissible i j s) (d : Fresh z α i s) (g : Fresh w β i s)
    {o : Fin (z.1.obj j).size} {p : Fin (w.1.obj j).size} (op : o.val = p.val)
    (E : leftChain h d o = leftChain h g p)
    (r : ∀ t, OnRight z t ↔ OnRight w t) (u : Agree z α β) :
    key h d o = key h g p := by
  let R : Red (leftChain h g p) s := (reduce (X := Comparison.Base) _ h).some
  rw [key_eq h d o _ E R,key_eq h g p _ rfl R]
  unfold code
  simp only [op,← r]
  congr 1
  funext t
  exact Set.image_congr (fun a ha => u _ ha.2)

lemma key_labels (e : Fits x z α) (f : Fits x z β) (u : Agree z α β)
    (h : Admissible i j s) (d : Fresh z α i s) (g : Fresh z β i s)
    (o : Fin (z.1.obj j).size) : key h d o = key h g o := by
  obtain ⟨a,b,ha,hb,hj,h0⟩ := choices h d
  apply key_change h d g rfl _ (fun _ => Iff.rfl) u
  exact (chain_eq e h d o ha hb hj h0).trans
    (chain_eq f h g o ha hb hj ((u _ (Live.is_right ha hb)).symm.trans h0)).symm

lemma key_linked (e : Fits x z α) (f : Fits x w α)
    (hz : Cut (stdSimplex.asOrderHom z.2) a) (hw : Cut (stdSimplex.asOrderHom w.2) a)
    {o p} (u : Live.Linked z w a j o p) (h : Admissible i j s)
    (d : Fresh z α i s) (g : Fresh w α i s) : key h d o = key h g p := by
  obtain ⟨t,b,hb,r,h0⟩ := d.2 0
  have l := after _ hz r
  have hj := ((h.2 t).2.2 hb).2
  apply key_change h d g u.1 _ _ (fun _ _ => rfl)
  · rw [chain_eq e h d o hz l hj h0,chain_eq f h g p hw l hj h0]
    exact linked_word e f hz hw l hj u
  · exact fun _ => ⟨fun v => Live.is_right hw (after _ hz v),
      fun v => Live.is_right hz (after _ hw v)⟩

abbrev Table (C : SSet.{v}) (n : SimplexCategory) :=
  ∀ {l}, Code.{v} n l → ∀ r, Family l (power C r) C

def values (x : Chain.{v} n) (T : Table C n) : Values C x :=
  fun {_ _ _} _ {_ _ _ _} h d => collect (fun o => T (key h d o) _)

omit [C.Quasicategory] in
lemma lookup (T : Table C n) (e : Fits x z α) (h : Admissible i j s)
    (d : Fresh z α i s) (o : Fin (z.1.obj j).size) :
    values x T e h d ≫ entry C _ o = T (key h d o) (z.1.obj i).size := rfl

theorem finish_table (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (T : Table C n)
    (point : ∀ {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
      {i j l s} (h : Admissible i j (s : Mot.Flag m l)), Fresh z α i s →
      ∀ o, Output.AtFlag hx S (values x T) e h o) : Finished P := by
  apply Output.finish_of_outputs hx S (values x T)
  refine ⟨point,?_,?_,?_⟩
  · intro m z α β e f u i j l s h d g
    apply Output.entries_ext
    intro o
    rw [lookup,lookup,key_labels e f u h d g]
  · intro m z α e q r i j l s h d g
    apply Output.entries_ext
    intro o
    rw [lookup,key_pre e r h d g o]
    rfl
  · intro m z w α e f a hz hw i j hi hj o p u l s h d g
    rw [lookup,lookup,key_linked e f hz hw u h d g]
    rw [trunc_obj (u.last hj) hi]


variable (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) (T : Table C n)
local notation "A" => act hx S (values x T)

omit [C.Quasicategory] in
lemma action_pre (e : Fits x z α) (r : q ⟶ m) {i j : Mot.Index q} {s : Mot.Flag q l}
    (h : Admissible i j s) : A (e.pre r) h = A e (admissible_image r h) := by
  by_cases hi : OnRight (Prism.map r.op z) i
  · have w := act_right hx S (values x T) (e.pre r) h hi
    rw [CoherentSimplex.restrict_comp] at w
    exact eq_of_heq (w.trans (act_right hx S (values x T) e (admissible_image r h) hi).symm)
  by_cases b : Covers (Prism.map r.op z) (r ≫ α) s
  · rw [act_fresh hx S _ (e.pre r) h ⟨hi,b⟩,
      act_fresh hx S _ e (admissible_image r h) ⟨hi,(covers_image r s).mp b⟩]
    apply Output.entries_ext
    intro o
    erw [lookup,key_pre e r h ⟨hi,b⟩ ⟨hi,(covers_image r s).mp b⟩ o]
    rfl
  have d := (domain_iff hx (e.pre r) h).mpr b
  rw [act_domain hx S _ (e.pre r) h d,
    act_domain hx S _ e (admissible_image r h) ((domain_image hx e r h).mp d)]
  exact F.restrict _ _ _ _ _

lemma all_cuts (e : Fits x z α) (h : Admissible i j s)
    {o : Fin (z.1.obj j).size} (H : Output.AtFlag hx S (values x T) e h o)
    {b : Mot.Index m} {t u : Mot.Flag m l} (g : Admissible i b t) (w : Admissible b j u)
    (eq : ∀ r, s r = t r ∪ u r) (y : (power C (z.1.obj i).size).obj (op l)) :
    run (A e h ≫ entry C _ o) y = run (A e w ≫ entry C _ o) (run (A e g) y) := by
  rcases (Cone.ordered g).eq_or_lt with rfl|hi
  · have E : s = u := by
      funext r
      rw [eq,singletonFlag g,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (w.2 r).1)]
    subst s
    rw [Output.unit_act hx S _ e g]
  rcases (Cone.ordered w).eq_or_lt with rfl|hj
  · have E : s = t := by
      funext r
      rw [eq,singletonFlag w,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (g.2 r).2.1)]
    subst s
    change _ = run (A e w) (run (A e g) y) o
    rw [Output.unit_act hx S _ e w]
    rfl
  exact H.comp g w hi hj eq y

lemma point_pre (e : Fits x z α) (r : q ⟶ m) {i j : Mot.Index q} {s : Mot.Flag q l}
    (h : Admissible i j s) {o : Fin (z.1.obj (r.toOrderHom j)).size}
    (H : Output.AtFlag hx S (values x T) e (admissible_image r h) o) :
    Output.AtFlag hx S (values x T) (e.pre r) h o where
  inv := by
    rw [action_pre]
    exact H.inv
  natural := by
    intro k a g
    rw [action_pre,action_pre]
    exact H.natural a (admissible_image r g)
  comp := by
    intro b t u g w _ _ eq y
    rw [action_pre,action_pre,action_pre]
    exact all_cuts hx S T e _ H (admissible_image r g) (admissible_image r w)
      (fun a => by simp only [imageFlag,eq,Set.image_union]) y


lemma same_chain (e : Fits x z α) (h : Admissible i j s) (d : Fresh z α i s)
    {i' : Mot.Index m} {t : Mot.Flag m q} (g : Admissible i' j t)
    (b : Fresh z α i' t) (o : Fin (z.1.obj j).size) :
    leftChain h d o = leftChain g b o := by
  obtain ⟨a,k,ha,l,u,v⟩ := choices h d
  exact (chain_eq e h d o ha l u v).trans (chain_eq e g b o ha l u v).symm

lemma key_bound (e : Fits x z α) (h : Admissible i j s) (d : Fresh z α i s)
    {i' : Mot.Index m} {t : Mot.Flag m q} (g : Admissible i' j t)
    (b : Fresh z α i' t) (o : Fin (z.1.obj j).size)
    (sub : ∀ r, ∃ k, t r ⊆ s k) : (key g b o).dim ≤ (key h d o).dim := by
  let Y := leftChain h d o
  let R : Red Y s := (reduce (X := Comparison.Base) Y h).some
  let B : Red Y t := (reduce (X := Comparison.Base) Y g).some
  rw [key_eq h d o Y rfl R,key_eq g b o Y (same_chain e g b h d o) B]
  exact (R.sub B g sub).1

def cap (a : Mot.Index m) : m ⟶ ⦋a.val⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨min i.val a.val,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    fun _ _ h => min_le_min_right _ h⟩

structure Expanded (e : Fits x z α) (a : Mot.Index m)
    (o : Fin (z.1.obj (last m)).size) where
  cut : Cut (stdSimplex.asOrderHom z.2) a
  inj : ∀ i j, OnRight z i → OnRight z j → α.toOrderHom i = α.toOrderHom j → i = j
  sur : ∀ b, ∃ i, OnRight z i ∧ α.toOrderHom i = b
  cell : Comparison.Base.{v}.nonDegenerate a.val
  chain : ∀ {l s i} (h : Admissible i (last m) (s : Mot.Flag m l)) (d : Fresh z α i s),
    leftChain h d o = pull cell.val (cap a)

namespace Expanded
variable {e : Fits x z α} {o : Fin (z.1.obj (last m)).size} (E : Expanded e a o)
include E

lemma smaller (h : Admissible i (last m) s) (d : Fresh z α i s)
    (om : OmittedLeft a s) : (key h d o).dim < a.val := by
  let Y := leftChain h d o
  let R : Red Y s := (reduce (X := Comparison.Base) Y h).some
  rw [key_eq h d o Y rfl R]
  have w := R.small (cap a) E.cell.val h (by
    intro r _
    unfold Y
    rw [E.chain h d,op_comp,Comparison.Base.map_comp]
    rfl)
  apply lt_of_le_of_ne w.1
  intro eq
  obtain ⟨b,hb,missing⟩ := om
  obtain ⟨t,p,hp,ep⟩ := w.2 eq ⟨b.val,Nat.lt_succ_of_lt hb⟩
  have ev : min p.val a.val = b.val := congrArg Fin.val ep
  have lt : b.val < a.val := hb
  have same : p = b := Fin.ext (by omega)
  exact missing t (same ▸ hp)

def reduction (h : Admissible 0 (last m) s) (d : Fresh z α 0 s)
    (vis : ¬ Visible a s) : Red (leftChain h d o) s where
  dim := a.val
  cell := E.cell
  index := cap a
  onto b := by
    by_cases hb : b.val = a.val
    · refine ⟨0,last m,(h.2 0).2.1,Fin.ext ?_⟩
      exact (min_eq_right (show a.val ≤ (last m).val from Fin.le_last a)).trans hb.symm
    let p : Mot.Index m := ⟨b.val,by have k : b.val < a.val + 1 := b.isLt; omega⟩
    have hit : ∃ t, p ∈ s t := by
      by_contra! miss
      exact vis ⟨p,fun eq => hb (congrArg Fin.val eq),miss⟩
    obtain ⟨t,ht⟩ := hit
    exact ⟨t,p,ht,Fin.ext (min_eq_left (Nat.le_of_lt_succ b.isLt))⟩
  read r _ := by
    rw [E.chain h d,op_comp,Comparison.Base.map_comp]
    rfl

lemma full (h : Admissible 0 (last m) s) (d : Fresh z α 0 s)
    (vis : ¬ Visible a s) :
    key h d o = code z α s o.val a.val E.cell (cap a) :=
  key_eq h d o _ rfl (E.reduction h d vis)


lemma top : a < last m := by
  obtain ⟨i,r,_⟩ := E.sur 0
  exact (after _ E.cut r).trans_le (Fin.le_last _)

theorem fill_step (pos : 0 < a)
    (prev : ∀ {i l s} (h : Admissible i (last m) (s : Mot.Flag m l)) (d : Fresh z α i s),
      (key h d o).dim < a.val → Output.AtFlag hx S (values x T) e h o) :
    Nonempty (Output.Filled hx S (values x T) e a o) :=
  Output.step o E.cut E.inj hx S (values x T) pos E.top
    (fun h d v => prev h d (E.smaller h d v))

variable (U : Table C n)
    (stable : ∀ {l} (k : Code.{v} n l), k.dim < a.val → ∀ r, U k r = T k r)
include stable

omit [C.Quasicategory] in
lemma old_end (h : Admissible i (last m) s) (om : OmittedLeft a s) :
    act hx S (values x U) e h ≫ entry C _ o = A e h ≫ entry C _ o := by
  by_cases hi : OnRight z i
  · exact congrArg (fun f : Family l (power C (z.1.obj i).size) (power C (z.1.obj (last m)).size)
      => f ≫ entry C _ o) (eq_of_heq ((act_right hx S (values x U) e h hi).trans
        (act_right hx S (values x T) e h hi).symm))
  by_cases b : Covers z α s
  · rw [act_fresh hx S _ e h ⟨hi,b⟩,act_fresh hx S _ e h ⟨hi,b⟩]
    exact stable _ (E.smaller h ⟨hi,b⟩ om) _
  have d := (domain_iff hx e h).mpr b
  rw [act_domain hx S _ e h d,act_domain hx S _ e h d]

omit stable [C.Quasicategory] in
lemma old_start (h : Admissible i j s) (hj : j < last m) :
    act hx S (values x U) e h = A e h := by
  have d := (domain_iff hx e h).mpr (by
    intro b
    obtain ⟨t,y,hy,r,eq⟩ := b (α.toOrderHom (last m))
    have eq' := E.inj _ _ r (Live.is_right E.cut E.top) eq
    exact hj.not_ge (eq' ▸ ((h.2 t).2.2 hy).2 : last m ≤ j))
  rw [act_domain hx S _ e h d,act_domain hx S _ e h d]

omit [C.Quasicategory] in
def upgrade (B : Output.Filled hx S (values x T) e a o) :
    Output.Filled hx S (values x U) e a o where
  long h := B.long h
  inv h := B.inv h
  natural := by intro l s h q r g; exact B.natural h r g
  known := by
    intro l s h vis
    rw [B.known h vis]
    by_cases b : Covers z α s
    · exact (E.old_end hx S T U stable h (visible_left E.cut E.inj b vis)).symm
    have d := (domain_iff hx e h).mpr b
    rw [act_domain hx S _ e h d,act_domain hx S _ e h d]
  comp := by
    intro j l s t u h g w hj hk eq y
    rw [E.old_start hx S T U h hk]
    by_cases ha : 0 < a
    · have om : OmittedLeft a t := ⟨0,ha,fun r hr => hj.not_ge ((g.2 r).2.2 hr).1⟩
      rw [E.old_end hx S T U stable g om]
      exact B.comp h g w hj hk eq y
    have r := Live.is_right E.cut ((le_of_not_gt ha).trans_lt hj)
    have same : act hx S (values x U) e g = A e g :=
      eq_of_heq ((act_right hx S (values x U) e g r).trans
        (act_right hx S (values x T) e g r).symm)
    rw [same]
    exact B.comp h g w hj hk eq y

omit [C.Quasicategory] in
theorem install (B : Output.Filled hx S (values x T) e a o)
    (read : ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)), ¬ Visible a s →
      U (code z α s o.val a.val E.cell (cap a)) (z.1.obj 0).size = B.long h)
    (h : Admissible 0 (last m) s) : Output.AtFlag hx S (values x U) e h o := by
  let G := E.upgrade hx S T U stable B
  apply Output.filled_at o hx S (values x U) G _ h
  intro q t g0
  refine Output.read_filled o hx S (values x U) G E.cut E.sur ?_ g0
  intro l s g d vis
  erw [act_fresh hx S _ e g d,lookup,E.full g d vis]
  exact read g vis


open scoped Classical
omit stable in
lemma decode_eq (s : Mot.Flag m l) :
    (fun t => {i : Mot.Index m |
      if OnRight z i then α.toOrderHom i ∈ (code z α s o.val a.val E.cell (cap a)).rhs t
      else (cap a).toOrderHom i ∈ (code z α s o.val a.val E.cell (cap a)).lhs t}) = s := by
  funext t
  ext i
  simp only [Set.mem_ofPred_eq,code]
  split
  next hi =>
    constructor
    · rintro ⟨b,⟨hb,r⟩,eq⟩
      exact E.inj b i r hi eq ▸ hb
    · exact fun u => ⟨i,⟨u,hi⟩,rfl⟩
  next hi =>
    constructor
    · rintro ⟨b,⟨hb,r⟩,eq⟩
      have low (p) (h : ¬ OnRight z p) : p.val ≤ a.val :=
        le_of_not_gt (fun v : a < p => h (Live.is_right E.cut v))
      have he : min b.val a.val = min i.val a.val := congrArg Fin.val eq
      rw [min_eq_left (low b r),min_eq_left (low i hi)] at he
      exact (Fin.ext he : b = i) ▸ hb
    · exact fun u => ⟨i,⟨u,hi⟩,rfl⟩


omit stable in
lemma encode_inj :
    Function.Injective (fun s : Mot.Flag m l => code z α s o.val a.val E.cell (cap a)) := by
  intro s t eq
  let decode (k : Code.{v} n l) : Mot.Flag m l := fun t => {i |
    if OnRight z i then α.toOrderHom i ∈ k.rhs t else
    ∃ e : k.dim = a.val, (cap a).toOrderHom i ∈ (e ▸ k.lhs : Mot.Flag ⦋a.val⦌ l) t}
  have inv (s : Mot.Flag m l) : decode (code z α s o.val a.val E.cell (cap a)) = s := by
    refine Eq.trans ?_ (E.decode_eq s)
    funext t
    ext i
    by_cases hi : OnRight z i <;> simp [decode,code,hi]
    exact Iff.rfl
  exact (inv s).symm.trans ((congrArg decode eq).trans (inv t))

omit stable [C.Quasicategory] in
lemma patch (B : Output.Filled hx S (values x T) e a o) :
    ∃ U : Table C n, (∀ {l} (k : Code.{v} n l), k.dim ≠ a.val → ∀ r, U k r = T k r) ∧
      ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)), ¬ Visible a s →
      U (code z α s o.val a.val E.cell (cap a)) (z.1.obj 0).size = B.long h := by
  let hit {l} (k : Code.{v} n l) := ∃ s : Mot.Flag m l,
    Admissible 0 (last m) s ∧ code z α s o.val a.val E.cell (cap a) = k
  let W : Table C n := fun {_} k r =>
    if g : hit k then
      if b : (z.1.obj 0).size = r then b ▸ B.long g.choose_spec.1 else T k r
    else T k r
  refine ⟨W,?_,?_⟩
  · intro l k h r
    have no : ¬ hit k := by
      rintro ⟨s,_,rfl⟩
      exact h rfl
    simp [W,no]
  · intro l s h _
    have g : hit (code z α s o.val a.val E.cell (cap a)) := ⟨s,h,rfl⟩
    have eq := E.encode_inj g.choose_spec.2
    have same (t : Mot.Flag m l) (u : Admissible 0 (last m) t) (e : t = s) :
        B.long u = B.long h := by subst t; rfl
    simp only [W,dite_eq_left g]
    exact same _ _ eq


omit stable [C.Quasicategory] in
theorem extend_table (B : Output.Filled hx S (values x T) e a o) :
    ∃ U : Table C n, (∀ {l} (k : Code.{v} n l), k.dim ≠ a.val → ∀ r, U k r = T k r) ∧
      ∀ {l s} (h : Admissible 0 (last m) (s : Mot.Flag m l)),
        Output.AtFlag hx S (values x U) e h o := by
  obtain ⟨W,hW,w⟩ := E.patch hx S T B
  exact ⟨W,hW,fun h => E.install hx S T W (fun k hk => hW k hk.ne) B w h⟩

end Expanded

structure Tag where
  dim : ℕ
  cell : Comparison.Base.{v}.nonDegenerate dim
  out : ℕ

def Code.tag (k : Code.{v} n l) : Tag.{v} := ⟨k.dim,k.cell,k.out⟩

structure Chart (x : Chain.{v} n) where
  m : SimplexCategory
  z : Piece.{v} m
  α : m ⟶ n
  e : Fits x z α
  a : Mot.Index m
  o : Fin (z.1.obj (last m)).size
  E : Expanded e a o

namespace Chart
variable (B : Chart x)
def tag : Tag.{v} := ⟨B.a.val,B.E.cell,B.o.val⟩

def Solved (B : Chart x) (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F)
    (T : Table C n) : Prop :=
  ∀ {l s} (h : Admissible 0 (last B.m) (s : Mot.Flag B.m l)),
    Output.AtFlag hx S (values x T) B.e h B.o

def Matches (B : Chart x) (T U : Table C n) : Prop :=
  ∀ {l s} (_h : Admissible 0 (last B.m) (s : Mot.Flag B.m l)), ¬ Visible B.a s →
    U (code B.z B.α s B.o.val B.a.val B.E.cell (cap B.a)) (B.z.1.obj 0).size =
    T (code B.z B.α s B.o.val B.a.val B.E.cell (cap B.a)) (B.z.1.obj 0).size

omit [C.Quasicategory] in
theorem solve (G : Output.Filled hx S (values x T) B.e B.a B.o) :
    ∃ W : Table C n, ∀ U : Table C n, (∀ {l} (k : Code.{v} n l), k.dim < B.tag.dim →
      ∀ r, U k r = T k r) → B.Matches W U → B.Solved hx S U := by
  obtain ⟨W,_,w⟩ := B.E.patch hx S T G
  refine ⟨W,fun U stable match' {_ _} h => B.E.install hx S T U stable G ?_ h⟩
  intro l s g vis
  exact (match' g vis).trans (w g vis)

end Chart

variable (sel : Chart x → Prop)

/-- Solved charts below the bound stay solved under all later choices. -/
def Below (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F)
    (d : ℕ) (T : Table C n) : Prop :=
  ∀ U : Table C n, (∀ {l} (k : Code.{v} n l), k.dim < d → ∀ r, U k r = T k r) →
    ∀ B : Chart x, sel B → B.tag.dim < d → B.Solved hx S U

def Descends (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) : Prop :=
  ∀ (T : Table C n) {m} {z : Piece.{v} m} {α : m ⟶ n} (e : Fits x z α)
    {i j l s} (h : Admissible i j (s : Mot.Flag m l)) (d : Fresh z α i s) o,
      (∀ B : Chart x, sel B → B.tag = (key h d o).tag → B.Solved hx S T) →
        Output.AtFlag hx S (values x T) e h o

variable (unique : ∀ B D : Chart x, sel B → sel D → B.tag = D.tag → B = D)
  (base : ∀ B : Chart x, sel B → B.a.val = 0 → ∀ T : Table C n,
    Nonempty (Output.Filled hx S (values x T) B.e B.a B.o))
  (down : Descends sel hx S)
include unique base down

theorem advance (d : ℕ) (H : Below sel hx S d T) :
    ∃ W : Table C n, Below sel hx S (d+1) W ∧
      ∀ {l} (k : Code.{v} n l), k.dim < d → ∀ r, W k r = T k r := by
  classical
  let J := {B : Chart x // sel B ∧ B.tag.dim = d}
  have one (i : J) : ∃ W : Table C n, ∀ U : Table C n,
      (∀ {l} (k : Code.{v} n l), k.dim < i.val.tag.dim → ∀ r, U k r = T k r) →
      i.val.Matches W U → i.val.Solved hx S U := by
    obtain ⟨B,hB,rfl⟩ := i
    have f : Nonempty (Output.Filled hx S (values x T) B.e B.a B.o) := by
      by_cases ha : B.a.val = 0
      · exact base B hB ha T
      apply B.E.fill_step hx S T (show 0 < B.a from Nat.pos_of_ne_zero ha)
      intro i l s h f lt
      apply down T B.e h f B.o
      intro D hD eq
      apply H T (fun _ _ _ => rfl) D hD
      rw [eq]
      exact lt
    exact B.solve hx S T f.some
  choose W hW using one
  let hit (k : Tag.{v}) := ∃ i : J, i.val.tag = k
  let V : Table C n := fun {_} k r =>
    if g : hit k.tag then W g.choose k r else T k r
  have low : ∀ {l} (k : Code.{v} n l), k.dim < d → ∀ r, V k r = T k r := by
    intro l k lt r
    have no : ¬ hit k.tag := by
      rintro ⟨i,e⟩
      exact lt.ne ((congrArg Tag.dim e).symm.trans i.property.2)
    exact dite_eq_right no
  refine ⟨V,?_,low⟩
  intro U stable B hB lt
  have prior : ∀ {l} (k : Code.{v} n l), k.dim < d → ∀ r, U k r = T k r :=
    fun k hk r => (stable k (Nat.lt_succ_of_lt hk) r).trans (low k hk r)
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|sm
  · let i : J := ⟨B,hB,eq⟩
    apply hW i U (fun k hk => prior k (hk.trans_eq eq))
    intro l s h vis
    let k := code B.z B.α s B.o.val B.a.val B.E.cell (cap B.a)
    have g : hit k.tag := ⟨i,rfl⟩
    have same : g.choose = i := Subtype.ext (unique _ B g.choose.property.1 hB g.choose_spec)
    refine (stable k (show k.dim < d + 1 from lt) _).trans ?_
    exact (show V k (B.z.1.obj 0).size = W i k (B.z.1.obj 0).size by simp [V,g,same])
  · intro l s h
    exact H U prior B hB sm h

theorem finish_charts : Finished P := by
  let init : Table C n := fun {_} _ _ => SSet.const (baseVertex c)
  let R (d : ℕ) := {W : @Table C n // Below sel hx S d W}
  let step (d : ℕ) (p : R d) := advance hx S p.val sel unique base down d p.property
  let seq : ∀ d, R d := Nat.rec (motive := R)
    ⟨init,fun _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
    (fun d p => ⟨(step d p).choose,(step d p).choose_spec.1⟩)
  let U : Table C n := fun {_} k r => (seq (k.dim + 1)).val k r
  have stable (d : ℕ) : ∀ {l} (k : Code.{v} n l), k.dim < d → ∀ r, U k r = (seq d).val k r := by
    intro l k lt r
    induction d with
    | zero => omega
    | succ d ih =>
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|sm
      · subst d; rfl
      · exact (ih sm).trans ((step d (seq d)).choose_spec.2 k sm r).symm
  apply finish_table hx S U
  intro m z α e i j l s h f o
  apply down U e h f o
  intro B hB _
  exact (seq (B.tag.dim+1)).property U (stable _) B hB (Nat.lt_succ_self _)


open Tests
omit unique base down
lemma const_extend (Y : Chain.{v} m) :
    extend Y 0 (𝟙 (Y.obj 0)) = Constant.chain (Y.obj 0) m := by
  rw [Live.extend_zero]
  generalize Y.obj 0 = Q
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    by_cases e : i ≤ 0
    · exact left _ _ e
    exact right _ _ e
  · intro i j f
    change Cone.arrow _ _ _ f = _ ≫ 𝟙 Q ≫ _
    simp only [Cone.arrow,Constant.chain,CategoryTheory.Functor.const_obj_map]
    split_ifs <;> simp <;> erw [eqToHom_trans] <;> simp [Cone.obj]

def initialChart (x : Chain.{v} n) (o : Fin (x.obj (last n)).size) : Chart x where
  m := ⦋n.len+1⦌
  z := test x o
  α := lower n
  e := fits_prepend x _
  a := 0
  o := o
  E := {
    cut := Live.prepend_cut x _
    inj := by
      intro i j hi hj h
      have u := agree_prepend x _ i hi
      have v := agree_prepend x _ j hj
      exact u.trans ((congrArg Fin.succ h).trans v.symm)
    sur := fun b => ⟨b.succ,Live.is_right (Live.prepend_cut x _) (Fin.succ_pos b),
      Fin.ext (Nat.add_sub_cancel _ _)⟩
    cell := ⟨Constant.chain ⟨arity (composite x) o⟩ ⦋0⦌,by simp; exact Set.mem_univ _⟩
    chain := by
      intro l s i h f
      rw [chain_eq (fits_prepend x _) h f o (Live.prepend_cut x _)
        (Fin.succ_pos (0 : Mot.Index n)) (Fin.succ_le_succ_iff.mpr (Fin.zero_le (last n))) rfl]
      change extend (test x o).1 0 (Q := ⟨arity (composite x) o⟩)
        (Bridge.restrictTo (composite x) o (Bridge.inclusion (composite x) o)) =
        Constant.chain ⟨arity (composite x) o⟩ ⦋n.len+1⦌
      have id : Bridge.restrictTo (composite x) o (Bridge.inclusion (composite x) o) = some :=
        funext (Bridge.project_position (composite x) o)
      erw [id]
      exact const_extend (test x o).1
  }


omit [C.Quasicategory] in
lemma seed_chart (o : Fin (x.obj (last n)).size) :
    Nonempty (Output.Filled hx S (values x T) (initialChart x o).e
      (initialChart x o).a (initialChart x o).o) :=
  ⟨Output.seed_fill hx S (values x T) o⟩

theorem finish_selected
    (inj : ∀ B D : Chart x, sel B → sel D → B.tag = D.tag → B = D)
    (zero : ∀ B : Chart x, sel B → B.a.val = 0 → ∃ o, B = initialChart x o)
    (transfer : Descends sel hx S) : Finished P := by
  apply finish_charts hx S sel inj _ transfer
  intro B hB h0 T
  obtain ⟨o,rfl⟩ := zero B hB h0
  exact seed_chart hx S T o


section Transport
variable {o : Fin (z.1.obj j).size} {p : Fin (w.1.obj j).size}
  (e : Fits x z α) (f : Fits x w α) (hz : Cut (stdSimplex.asOrderHom z.2) a)
  (hw : Cut (stdSimplex.asOrderHom w.2) a)
  (u : Live.Linked z w a j o p)

include hz hw e f u in
omit [C.Quasicategory] in
lemma linked_action (hi : i ≤ a) (hj : a < j) (h : Admissible i j s) :
    HEq (A e h ≫ entry C _ o) (A f h ≫ entry C _ p) := by
  by_cases b : Covers z α s
  · have d : Fresh z α i s := ⟨fun r => (after _ hz r).not_ge hi,b⟩
    have g : Fresh w α i s := ⟨fun r => (after _ hw r).not_ge hi,covers_cut hz hw b⟩
    erw [act_fresh hx S _ e h d,act_fresh hx S _ f h g,lookup,lookup,
      key_linked e f hz hw u h d g,trunc_obj (u.last hj) hi]
  have d := (domain_iff hx e h).mpr b
  have g := (domain_iff hx f h).mpr (mt (covers_cut hw hz) b)
  rw [act_domain hx S _ e h d,act_domain hx S _ f h g]
  exact F.compare e f hz hw hi hj u h d g

include hz hw e f u in
omit [C.Quasicategory] in
lemma left_action (hj : a < j) (hb : b ≤ a) (h : Admissible i b s) :
    HEq (A e h) (A f h) := by
  obtain ⟨r,fix,mem⟩ := retractFlag h
  have low (t) : r.toOrderHom t ≤ a := by
    obtain ⟨v,hv⟩ := mem t
    exact (((h.2 v).2.2 hv).2.trans hb)
  have eq : pull z.1 r = pull w.1 r :=
    (pull_left z.1 a (Q := ⟨1⟩) (Bridge.output (z.1.map (homOfLE hj.le)) o) r low).symm.trans
      ((congrArg (fun y : Chain.{v} m => pull y r) (u.last hj)).trans
        (pull_left _ _ _ r low))
  have old {y : Piece.{v} m} (g : Fits x y α) (k : Cut (stdSimplex.asOrderHom y.2) a) :
      HEq (A g h) ((D.val.app _ (pull y.1 r)).act i b l s h) := by
    have hr : ∀ t, stdSimplex.asOrderHom (Prism.map r.op y).2 t = 0 :=
      fun t => (k _).mpr (low t)
    have known : Known (Prism.map r.op y) (r ≫ α) := by
      left
      intro i j _ v
      exact (by decide : (1 : Fin 2) ≠ 0).elim (v.symm.trans (hr i))
    have d : Domain y α s := ⟨r,fix,known⟩
    rw [act_domain hx S _ g h d]
    have read := F.prescribed g h d r fix known
    rw [P.left _ _ _ (g.pre r) known hr] at read
    exact read
  refine (old e hz).trans (HEq.trans ?_ (old f hw).symm)
  rw [eq]

include e in
lemma right_obj (hi : OnRight z i) : z.1.obj i = x.obj (α.toOrderHom i) :=
  congrArg (fun y : Chain.{v} ⦋0⦌ => y.obj 0)
    (e _ (SimplexCategory.const _ _ i) (fun _ => hi))

include e in
lemma right_map (hi : OnRight z i) (h : i ≤ j) :
    HEq (z.1.map (homOfLE h)) (x.map (homOfLE (α.toOrderHom.monotone h))) := by
  let r := SimplexCategory.mkOfLe i j h
  have eq := e _ r (fun p => right_mono hi
    (show i ≤ r.toOrderHom p from r.toOrderHom.monotone (Fin.zero_le p)))
  change HEq ((pull z.1 r).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    ((pull x (r ≫ α)).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  rw [eq]

lemma same_value {R R' L L' : PointedArity.{v+1}} (r : R = R') (m : L = L')
    {φ : R ⟶ L} {ψ : R' ⟶ L'} (eq : HEq φ ψ)
    {i : Fin R.size} {j : Fin R'.size} {k : Fin L.size} {l : Fin L'.size}
    (a : i.val = j.val) (b : k.val = l.val) (h : φ i = some k) : ψ j = some l := by
  subst R' L'
  cases eq_of_heq eq
  cases Fin.ext a
  cases Fin.ext b
  exact h

include u in
lemma linked_earlier (_l : a < b) (h : b ≤ j) {r : Fin (z.1.obj b).size}
    {t : Fin (w.1.obj b).size} (eq : r.val = t.val) (hr : z.1.map (homOfLE h) r = some o)
    (ht : w.1.map (homOfLE h) t = some p) : Live.Linked z w a b r t := by
  refine ⟨eq,?_⟩
  intro k hk g v w' d v1 w1
  apply u.2 k hk (g.trans h) _ _ d
  · have E : z.1.map (homOfLE (g.trans h)) = z.1.map (homOfLE g) ≫ z.1.map (homOfLE h) :=
      z.1.map_comp _ _
    rw [E]
    change (z.1.map (homOfLE g) v).bind _ = _
    rw [v1]
    exact hr
  · have E : w.1.map (homOfLE (g.trans h)) = w.1.map (homOfLE g) ≫ w.1.map (homOfLE h) :=
      w.1.map_comp _ _
    rw [E]
    change (w.1.map (homOfLE g) w').bind _ = _
    rw [w1]
    exact ht

omit [C.Quasicategory] in
lemma through {R R' R₀ L L' L₀ : PointedArity.{v+1}} {I I' : SSet.{v}}
    (c : Coordinates D C) (er : R = R₀) (er' : R' = R₀)
    (el : L = L₀) (el' : L' = L₀) (ei : I = I')
    {φ : R ⟶ L} {ψ : R' ⟶ L'} {π : R₀ ⟶ L₀} (ep : HEq φ π) (ep' : HEq ψ π)
    {o : Fin L.size} {p : Fin L'.size} (eq : o.val = p.val)
    {F : Family l I (power C R.size)} {G : Family l I' (power C R'.size)}
    {Z : Family l (power C R.size) (power C L.size)}
    {W : Family l (power C R'.size) (power C L'.size)}
    {Y : Family l (power C R₀.size) (power C L₀.size)}
    {H : Family l I C} {K : Family l I' C}
    (ez : HEq Z Y) (ew : HEq W Y) (eh : HEq H K)
    (inv : ∀ a, Bridge.Invariant π a (Y ≫ entry C _ a))
    (prefixEq : ∀ r t, r.val = t.val → φ r = some o → ψ t = some p →
      HEq (F ≫ entry C _ r) (G ≫ entry C _ t))
    (comp : ∀ y, run K y = run (W ≫ entry C _ p) (run G y)) :
    ∀ y, run H y = run (Z ≫ entry C _ o) (run F y) := by
  subst R R' L L' I'
  cases eq_of_heq ep
  cases eq_of_heq ep'
  cases Fin.ext eq
  cases eq_of_heq ez
  cases eq_of_heq ew
  cases eq_of_heq eh
  intro y
  rw [comp]
  apply run_invariant c (inv _)
  intro a ha
  exact congrArg (fun f : Family l I C => run f y) (eq_of_heq (prefixEq a a rfl ha ha)).symm

include hz hw e f u in
omit [C.Quasicategory] in
theorem point_linked (hi : i ≤ a) (hj : a < j) (h : Admissible i j s)
    (H : Output.AtFlag hx S (values x T) f h p) :
    Output.AtFlag hx S (values x T) e h o := by
  have start := congrArg (fun Q : PointedArity.{v+1} => power C Q.size) (trunc_obj (u.last hj) hi)
  have cmp := linked_action hx S T e f hz hw u hi hj h
  refine ⟨move_core start rfl cmp H.inv,?_,?_⟩
  · intro k r g
    exact move_natural start rfl cmp (linked_action hx S T e f hz hw u hi hj g) r (H.natural r g)
  intro b t v g k ib bj union
  have comp := H.comp g k ib bj union
  rcases le_or_gt b a with ba|ab
  · have mid := congrArg (fun Q : PointedArity.{v+1} => power C Q.size) (trunc_obj (u.last hj) ba)
    exact move_comp start mid rfl (left_action hx S T e f hz hw u hj ba g)
      (linked_action hx S T e f hz hw u ba hj k) cmp comp
  have rz := Live.is_right hz ab
  have rw' := Live.is_right hw ab
  have ez := (act_right hx S (values x T) e k rz).trans (S.read (admissible_image α k))
  have ew := (act_right hx S (values x T) f k rw').trans (S.read (admissible_image α k))
  exact through c (right_obj e rz) (right_obj f rw') (right_obj e (Live.is_right hz hj))
    (right_obj f (Live.is_right hw hj)) start (right_map e rz bj.le) (right_map f rw' bj.le)
    u.1 ez ew cmp (S.invariant (admissible_image α k) (α.toOrderHom.monotone bj.le))
    (fun _ _ eq hr ht => linked_action hx S T e f hz hw (linked_earlier u ab bj.le eq hr ht)
      hi ab g) comp

end Transport

section FromWord
variable {Y Z : Chain.{v} m}

lemma detect {R L M : PointedArity.{v+1}} (u : Y.obj a ⟶ R) (v : Z.obj a ⟶ R)
    (φ : R ⟶ L) (ψ : L ⟶ M) (o : Fin M.size) (t : Fin L.size)
    (ht : ψ t = some o)
    (eq : extend Y a (Q := ⟨arity (φ ≫ ψ) o⟩) (Bridge.restrictTo (φ ≫ ψ) o u) =
      extend Z a (Q := ⟨arity (φ ≫ ψ) o⟩) (Bridge.restrictTo (φ ≫ ψ) o v))
    (l : a < b) :
    extend Y a (Q := ⟨1⟩) (Bridge.output (u ≫ φ) t) =
      extend Z a (Q := ⟨1⟩) (Bridge.output (v ≫ φ) t) := by
  have aux {I J : PointedArity.{v+1}} (r : I ⟶ R) (s : J ⟶ R) (e : I = J)
      (h : (show I ⟶ (⟨arity (φ ≫ ψ) o⟩ : PointedArity.{v+1}) from
        Bridge.restrictTo (φ ≫ ψ) o r) = eqToHom e ≫
        (show J ⟶ (⟨arity (φ ≫ ψ) o⟩ : PointedArity.{v+1}) from Bridge.restrictTo (φ ≫ ψ) o s)) :
      (show I ⟶ (⟨1⟩ : PointedArity.{v+1}) from Bridge.output (r ≫ φ) t) =
        eqToHom e ≫ (show J ⟶ (⟨1⟩ : PointedArity.{v+1}) from Bridge.output (s ≫ φ) t) := by
    subst J
    rw [eqToHom_refl,Category.id_comp] at h ⊢
    have rel : Bridge.Same (φ ≫ ψ) o r s := congrFun h
    have w := (Bridge.same_iff ψ o (r ≫ φ) (s ≫ φ)).mp (Bridge.postcompose ψ o φ rel)
    funext i
    exact if_congr (w i t ht) rfl rfl
  exact (congrArg (extend Y a (Q := ⟨1⟩)) (aux u v _ (trunc_map eq l))).trans
    (change_end eq _)

lemma detect_heq {R R' L L' M M' : PointedArity.{v+1}}
    (u : Y.obj a ⟶ R) (v : Z.obj a ⟶ R') (φ : R ⟶ L) (φ' : R' ⟶ L')
    (ψ : L ⟶ M) (ψ' : L' ⟶ M') (o : Fin M.size) (p : Fin M'.size)
    (t : Fin L.size) (t' : Fin L'.size)
    (er : R = R') (el : L = L') (em : M = M') (ef : HEq φ φ') (eg : HEq ψ ψ')
    (eo : o.val = p.val) (et : t.val = t'.val) (ht : ψ t = some o)
    (eq : extend Y a (Q := ⟨arity (φ ≫ ψ) o⟩) (Bridge.restrictTo (φ ≫ ψ) o u) =
      extend Z a (Q := ⟨arity (φ' ≫ ψ') p⟩) (Bridge.restrictTo (φ' ≫ ψ') p v))
    (l : a < b) :
    extend Y a (Q := ⟨1⟩) (Bridge.output (u ≫ φ) t) =
      extend Z a (Q := ⟨1⟩) (Bridge.output (v ≫ φ') t') := by
  subst R' L' M'
  cases eq_of_heq ef
  cases eq_of_heq eg
  cases Fin.ext eo
  cases Fin.ext et
  exact detect u v φ ψ o t ht eq l

lemma linked_of_word (e : Fits x z α) (f : Fits x w α)
    (hz : Cut (stdSimplex.asOrderHom z.2) a) (hw : Cut (stdSimplex.asOrderHom w.2) a)
    (l : a < b) (le : b ≤ j) (first : ∀ k, a < k → b ≤ k)
    {o : Fin (z.1.obj j).size} {p : Fin (w.1.obj j).size}
    (eq : o.val = p.val) (E : word z.1 l le o = word w.1 l le p) :
    Live.Linked z w a j o p := by
  refine ⟨eq,?_⟩
  intro k hk kj t t' et ht _
  have bk := first k hk
  have r := Live.is_right hz l
  have r' := Live.is_right hw l
  have s := Live.is_right hz hk
  have s' := Live.is_right hw hk
  have factor (y : Chain.{v} m) {i k j : Mot.Index m} (u : i ≤ k) (v : k ≤ j) :
      y.map (homOfLE (u.trans v)) = y.map (homOfLE u) ≫ y.map (homOfLE v) := y.map_comp _ _
  unfold word at E
  rw [factor z.1 bk kj,factor w.1 bk kj] at E
  unfold Live.screen
  rw [factor z.1 l.le bk,factor w.1 l.le bk]
  exact detect_heq (Y := z.1) (Z := w.1) _ _ _ _ _ _ o p t t'
    ((right_obj e r).trans (right_obj f r').symm)
    ((right_obj e s).trans (right_obj f s').symm)
    ((right_obj e (right_mono s kj)).trans (right_obj f (right_mono s' kj)).symm)
    ((right_map e r bk).trans (right_map f r' bk).symm)
    ((right_map e s kj).trans (right_map f s' kj).symm) eq et ht E l
end FromWord


lemma fresh_last (h : Admissible i j s) (d : Fresh z α i s) :
    OnRight z j ∧ α.toOrderHom j = last n := by
  obtain ⟨t,k,hk,r,u⟩ := d.2 (last n)
  have le := ((h.2 t).2.2 hk).2
  exact ⟨right_mono r le,le_antisymm (Fin.le_last _) (u.symm.trans_le (α.toOrderHom.monotone le))⟩

lemma fresh_zero (d : Fresh z α i s) (v : Mot.Index m) (l : ¬ OnRight z v) :
    α.toOrderHom v = 0 := by
  obtain ⟨t,k,hk,r,u⟩ := d.2 0
  exact le_antisymm ((α.toOrderHom.monotone (le_of_not_ge (fun h => l (right_mono r h)))).trans_eq u)
    (Fin.zero_le _)

def push (a : Mot.Index m) : m ⟶ m :=
  SimplexCategory.mkHom ⟨fun i => if i ≤ a then i else last m, by
    intro i j h
    dsimp only
    split_ifs with u v
    · exact h
    · exact Fin.le_last _
    · omega
    · exact le_rfl⟩

lemma push_extend (Y : Chain.{v} m) (a : Mot.Index m) {Q : PointedArity.{v+1}} (u : Y.obj a ⟶ Q) :
    pull (extend Y a u) (push a) = extend Y a u := by
  let W := extend Y a u
  have low (i) : i ≤ (push a).toOrderHom i := by
    change i ≤ if i ≤ a then i else last m
    split
    · exact le_rfl
    · exact Fin.le_last _
  have step (i) : ∃ d : W.obj i = W.obj ((push a).toOrderHom i),
      W.map (homOfLE (low i)) = eqToHom d := by
    by_cases hi : i ≤ a
    · have aux (j) (h : i ≤ j) (w : j = i) : ∃ d : W.obj i = W.obj j,
          W.map (homOfLE h) = eqToHom d := by
        subst j
        exact ⟨rfl,W.map_id _⟩
      exact aux _ (low i) (ite_eq_left hi)
    have hj : ¬ (push a).toOrderHom i ≤ a := fun le => hi ((low i).trans le)
    exact ⟨(right Y a hi).trans (right Y a hj).symm,by
      simp only [W,extend,Cone.arrow,dite_eq_right hj,dite_eq_right hi]⟩
  choose d g using step
  refine CategoryTheory.Functor.ext (fun i => (d i).symm) ?_
  intro i j f
  change W.map (homOfLE ((push a).toOrderHom.monotone (leOfHom f))) =
    eqToHom (d i).symm ≫ W.map f ≫ eqToHom (d j)
  apply (cancel_epi (eqToHom (d i))).mp
  rw [eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,← g i,← g j,← W.map_comp,← W.map_comp]
  rfl

lemma first_zero (h : Admissible i j s) (d : Fresh z α i s)
    (hz : Cut (stdSimplex.asOrderHom z.2) a) :
    ∃ b, a < b ∧ b ≤ j ∧ α.toOrderHom b = 0 ∧ ∀ k, a < k → b ≤ k := by
  obtain ⟨t,b,hb,r,eq⟩ := d.2 0
  have ab := after _ hz r
  let k : Mot.Index m := ⟨a.val+1,lt_of_le_of_lt (show a.val+1 ≤ b.val from ab) b.isLt⟩
  have le : k ≤ b := ab
  exact ⟨k,by show a.val < a.val+1; omega,le.trans ((h.2 t).2.2 hb).2,
    le_antisymm ((α.toOrderHom.monotone le).trans_eq eq) (Fin.zero_le _),fun _ h => h⟩

lemma chain_pre (e : Fits x z α) (r : q ⟶ m) {i j : Mot.Index q} {s : Mot.Flag q l}
    (h : Admissible i j s) (d : Fresh (Prism.map r.op z) (r ≫ α) i s)
    (g : Fresh z α (r.toOrderHom i) (imageFlag r s))
    (o : Fin (z.1.obj (r.toOrderHom j)).size) :
    leftChain h d o = pull (leftChain (admissible_image r h) g o) r := by
  obtain ⟨c,k,hc,hk,hj,h0⟩ := choices h d
  obtain ⟨a,_,ha,_⟩ := choices (admissible_image r h) g
  have hf : ∀ t, r.toOrderHom t ≤ a ↔ t ≤ c := fun t => (ha _).symm.trans (hc t)
  rw [chain_eq (e.pre r) h d o hc hk hj h0,
    chain_eq e _ g o ha (lt_of_not_ge (mt (hf k).mp hk.not_ge)) (r.toOrderHom.monotone hj) h0]
  exact word_pull z.1 r hf hk hj o

namespace Chart
variable (B : Chart x)

lemma section_right :
    ∃ r : n ⟶ B.m, (∀ i, OnRight B.z (r.toOrderHom i)) ∧ r ≫ B.α = 𝟙 _ ∧
      r.toOrderHom (last n) = last B.m := by
  choose f hf he using B.E.sur
  have mono : Monotone f := by
    intro i j h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact le_of_not_ge fun k => h.not_ge ((he j).symm.trans_le
      ((B.α.toOrderHom.monotone k).trans_eq (he i)))
  let r := SimplexCategory.mkHom (show Mot.Index n →o Mot.Index B.m from ⟨f,mono⟩)
  refine ⟨r,hf,?_,B.E.inj _ _ (hf _) (Live.is_right B.E.cut B.E.top) ?_⟩
  · ext : 2
    exact funext he
  · exact le_antisymm ((he _).trans_le
      ((he (last n)).symm.trans_le (B.α.toOrderHom.monotone (Fin.le_last _))))
      ((Fin.le_last _).trans_eq (he _).symm)


lemma lift_map (h : Admissible i j s) (d : Fresh z α i s)
    (hz : Cut (stdSimplex.asOrderHom z.2) a)
    (v : m ⟶ ⦋B.a.val⦌) (vi : v.toOrderHom i = 0) (vj : v.toOrderHom (last m) = Fin.last B.a.val) :
    ∃ r : m ⟶ B.m, r.toOrderHom i = 0 ∧ r.toOrderHom j = last B.m ∧ r ≫ B.α = α ∧
      (∀ t, r.toOrderHom t ≤ B.a ↔ t ≤ a) ∧ r ≫ cap B.a = push a ≫ v := by
  obtain ⟨g,hr,he,hl⟩ := B.section_right
  let L (t : Mot.Index m) : Mot.Index B.m := ⟨(v.toOrderHom t).val,
    lt_of_le_of_lt (Nat.le_of_lt_succ (v.toOrderHom t).isLt) B.a.isLt⟩
  have low (t) : L t ≤ B.a := Nat.le_of_lt_succ (v.toOrderHom t).isLt
  let R (t : Mot.Index m) := g.toOrderHom (α.toOrderHom t)
  have high (t) : B.a < R t := after _ B.E.cut (hr _)
  let f (t : Mot.Index m) := if t ≤ a then L t else R t
  have mono : Monotone f := by
    intro t u tu
    unfold f
    split_ifs with ht hu
    · exact v.toOrderHom.monotone tu
    · exact (low t).trans (high u).le
    · exact (ht (tu.trans (by assumption))).elim
    · exact g.toOrderHom.monotone (α.toOrderHom.monotone tu)
  let r := SimplexCategory.mkHom (show Mot.Index m →o Mot.Index B.m from ⟨f,mono⟩)
  have il : i ≤ a := le_of_not_gt (fun u => d.1 (Live.is_right hz u))
  obtain ⟨rj,ej⟩ := fresh_last h d
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · change f i = 0
    rw [show f i = L i from ite_eq_left il]
    exact Fin.ext (show (v.toOrderHom i).val = 0 from congrArg Fin.val vi)
  · change f j = _
    rw [show f j = R j from ite_eq_right (after _ hz rj).not_ge]
    unfold R
    rw [ej,hl]
  · ext : 2
    funext t
    change B.α.toOrderHom (f t) = _
    unfold f
    split
    next ht =>
      obtain ⟨b,hb,h0⟩ := B.E.sur 0
      have e : B.α.toOrderHom (L t) = 0 := le_antisymm
        ((B.α.toOrderHom.monotone ((low t).trans (after _ B.E.cut hb).le)).trans_eq h0) (Fin.zero_le _)
      exact e.trans (fresh_zero d t (fun u => (after _ hz u).not_ge ht)).symm
    next =>
      exact SimplexCategory.congr_toOrderHom_apply he (α.toOrderHom t)
  · intro t
    change f t ≤ B.a ↔ _
    unfold f
    split
    next ht => exact iff_of_true (low t) ht
    next ht => exact iff_of_false (high t).not_ge ht
  · ext : 2
    funext t
    apply Fin.ext
    change min (f t).val B.a.val = (v.toOrderHom (if t ≤ a then t else last m)).val
    unfold f
    split
    · exact min_eq_left (low t)
    · rw [min_eq_right (show B.a.val ≤ (R t).val from (high t).le),vj]
      rfl

omit [C.Quasicategory] in
lemma read_chart (sol : B.Solved hx S T) {i j : Mot.Index B.m} {s : Mot.Flag B.m l}
    (h : Admissible i j s) (d : Fresh B.z B.α i s) (ei : i = 0) (ej : j = last B.m) :
    ∃ p : Fin (B.z.1.obj j).size, p.val = B.o.val ∧
      leftChain h d p = pull B.E.cell.val (cap B.a) ∧
      Output.AtFlag hx S (values x T) B.e h p := by
  subst i j
  exact ⟨B.o,rfl,B.E.chain h d,sol h⟩

lemma transfer (sol : B.Solved hx S T) (e : Fits x z α) (h : Admissible i j s)
    (d : Fresh z α i s) (o : Fin (z.1.obj j).size) (ho : o.val = B.o.val)
    (v : m ⟶ ⦋B.a.val⦌) (vi : v.toOrderHom i = 0) (vj : v.toOrderHom (last m) = Fin.last B.a.val)
    (ev : leftChain h d o = pull B.E.cell.val v) :
    Output.AtFlag hx S (values x T) e h o := by
  obtain ⟨a,_,ha,_⟩ := choices h d
  obtain ⟨r,ri,rj,er,hr,ec⟩ := B.lift_map h d ha v vi vj
  subst α
  let w := Prism.map r.op B.z
  have hw : Cut (stdSimplex.asOrderHom w.2) a := fun t => (B.E.cut _).trans (hr t)
  have il := le_of_not_gt (fun u : a < i => d.1 (Live.is_right ha u))
  have b : Fresh w (r ≫ B.α) i s :=
    ⟨fun u => (after _ hw u).not_ge il,covers_cut ha hw d.2⟩
  have g : Fresh B.z B.α (r.toOrderHom i) (imageFlag r s) :=
    ⟨b.1,(covers_image r s).mp b.2⟩
  obtain ⟨p,ep,eq,H⟩ := B.read_chart hx S T sol (admissible_image r h) g ri rj
  obtain ⟨k,ak,kj,k0,first⟩ := first_zero h d ha
  have same : leftChain h b p = leftChain h d o := by
    rw [chain_pre B.e r h b g p,eq]
    change pull B.E.cell.val (r ≫ cap B.a) = _
    rw [ec]
    change pull (pull B.E.cell.val v) (push a) = _
    rw [← ev,chain_eq e h d o ha ak kj k0]
    exact push_extend _ _ _
  have link := linked_of_word e (B.e.pre r) ha hw ak kj first (o := o) (p := p)
    (ho.trans ep.symm) ((chain_eq e h d o ha ak kj k0).symm.trans
      (same.symm.trans (chain_eq (B.e.pre r) h b p hw ak kj k0)))
  exact point_linked hx S T e (B.e.pre r) ha hw link il (ak.trans_le kj) h
    (point_pre hx S T B.e r h H)


def Presents (k : Tag.{v}) (Y : Chain.{v} m) (i : Mot.Index m) : Prop :=
  ∃ v : m ⟶ ⦋k.dim⦌, v.toOrderHom i = 0 ∧ v.toOrderHom (last m) = Fin.last k.dim ∧
    Y = pull k.cell.val v


/-- Lift a cut of an image flag at a vertex already present at level zero.
This includes the case where several vertices have the same image. -/
lemma point_image (e : Fits x z α) (r : q ⟶ m) {i j : Mot.Index q} {s : Mot.Flag q l}
    (h : Admissible i j s) (o : Fin (z.1.obj (r.toOrderHom j)).size)
    (H : Output.AtFlag hx S (values x T) (e.pre r) h o) :
    Output.AtFlag hx S (values x T) e (admissible_image r h) o := by
  refine ⟨?_,?_,?_⟩
  · have w := H.inv
    rw [action_pre] at w
    exact w
  · intro k u g
    have w := H.natural u (show Admissible i j (s ∘ u.toOrderHom) from
      ⟨h.1.comp u.toOrderHom.monotone,fun _ => h.2 _⟩)
    rw [action_pre,action_pre] at w
    exact w
  intro k t u ht hu ik kj union y
  have hit : k ∈ imageFlag r s 0 := by rw [union]; exact Or.inr (hu.2 0).1
  obtain ⟨c,hc,rfl⟩ := hit
  have mem (v) : c ∈ s v := h.1 (Fin.zero_le v) hc
  let L : Mot.Flag q l := fun v => s v ∩ Set.Iic c
  let R : Mot.Flag q l := fun v => s v ∩ Set.Ici c
  have hl : Admissible i c L := by
    refine ⟨fun _ _ e _ ha => ⟨h.1 e ha.1,ha.2⟩,?_⟩
    · intro v
      exact ⟨⟨(h.2 v).1,((h.2 0).2.2 hc).1⟩,⟨mem v,le_refl c⟩,
        fun _ ha => ⟨((h.2 v).2.2 ha.1).1,ha.2⟩⟩
  have hr : Admissible c j R := by
    refine ⟨fun _ _ e _ ha => ⟨h.1 e ha.1,ha.2⟩,?_⟩
    intro v
    exact ⟨⟨mem v,le_refl c⟩,⟨(h.2 v).2.1,((h.2 0).2.2 hc).2⟩,
      fun _ ha => ⟨ha.2,((h.2 v).2.2 ha.1).2⟩⟩
  have eq : ∀ v, s v = L v ∪ R v := by
    intro v
    ext b
    exact ⟨fun g => (le_total b c).imp (fun w => ⟨g,w⟩) (fun w => ⟨g,w⟩),
      fun g => g.elim And.left And.left⟩
  have U (v) : imageFlag r s v = imageFlag r L v ∪ imageFlag r R v := by
    unfold imageFlag
    rw [eq,Set.image_union]
  have splitEq {AA B D E : Set (Mot.Index m)} {x : Mot.Index m}
      (h : AA ∪ B = D ∪ E) (b : x ∈ AA) (d : x ∈ D)
      (u : ∀ i ∈ AA, i ≤ x) (v : ∀ i ∈ B, x ≤ i)
      (w : ∀ i ∈ D, i ≤ x) (z : ∀ i ∈ E, x ≤ i) : AA = D := by
    ext i
    constructor
    · intro g
      have k : i ∈ D ∪ E := h ▸ (show i ∈ AA ∪ B from Or.inl g)
      exact k.elim id (fun p => (le_antisymm (u i g) (z i p)).symm ▸ d)
    · intro g
      have k : i ∈ AA ∪ B := h.symm ▸ (show i ∈ D ∪ E from Or.inl g)
      exact k.elim id (fun p => (le_antisymm (w i g) (v i p)).symm ▸ b)
  have al := admissible_image r hl
  have ar := admissible_image r hr
  have el : imageFlag r L = t := funext fun v =>
    splitEq ((U v).symm.trans (union v)) (al.2 v).2.1 (ht.2 v).2.1
      (fun _ p => ((al.2 v).2.2 p).2) (fun _ p => ((ar.2 v).2.2 p).1)
      (fun _ p => ((ht.2 v).2.2 p).2) (fun _ p => ((hu.2 v).2.2 p).1)
  have er : imageFlag r R = u := by
    funext v
    ext i
    have e := (U v).symm.trans (union v)
    rw [el] at e
    have test : i ∈ t v ∪ imageFlag r R v ↔ i ∈ t v ∪ u v := by rw [e]
    by_cases hi : i ∈ t v
    · exact ⟨fun p => (le_antisymm ((ht.2 v).2.2 hi).2 ((ar.2 v).2.2 p).1).symm ▸ (hu.2 v).1,
        fun p => (le_antisymm ((ht.2 v).2.2 hi).2 ((hu.2 v).2.2 p).1).symm ▸ (ar.2 v).1⟩
    simpa only [Set.mem_union,hi,false_or] using test
  subst t u
  have comp := all_cuts hx S T _ h H hl hr eq y
  rw [action_pre,action_pre,action_pre] at comp
  exact comp


lemma transfer_key (sol : B.Solved hx S T) (e : Fits x z α) (h : Admissible i j s)
    (d : Fresh z α i s) (o : Fin (z.1.obj j).size) (eq : B.tag = (key h d o).tag) :
    Output.AtFlag hx S (values x T) e h o := by
  obtain ⟨r,fix,mem⟩ := retractFlag h
  have ri := fix 0 _ (h.2 0).1
  have rj := fix 0 _ (h.2 0).2.1
  have rl : r.toOrderHom (last m) = j := by
    obtain ⟨t,ht⟩ := mem (last m)
    exact le_antisymm ((h.2 t).2.2 ht).2 (rj.symm.trans_le (r.toOrderHom.monotone (Fin.le_last _)))
  have g : Fresh z α (r.toOrderHom i) (imageFlag r s) := by
    rw [ri,fix_image fix]
    exact d
  have b : Fresh (Prism.map r.op z) (r ≫ α) i s := ⟨g.1,(covers_image r s).mpr g.2⟩
  have aux {i' j' : Mot.Index m} {s' : Mot.Flag m l}
      (h' : Admissible i' j' s') (g' : Fresh z α i' s') (ei : i' = i) (ej : j' = j)
      (es : s' = s) :
      ∃ p : Fin (z.1.obj j').size, B.tag = (key h' g' p).tag ∧
        (Output.AtFlag hx S (values x T) e h' p → Output.AtFlag hx S (values x T) e h o) := by
    subst i' j' s'
    exact ⟨o,eq,id⟩
  obtain ⟨p,ep,back⟩ := aux (admissible_image r h) g ri rj (fix_image fix)
  have pres : Presents B.tag (leftChain h b p) i := by
    let Y := leftChain (admissible_image r h) g p
    let R : Red Y (imageFlag r s) := (reduce (X := Comparison.Base) Y (admissible_image r h)).some
    rw [ep,key_eq _ g p Y rfl R,chain_pre e r h b g p]
    refine ⟨r ≫ R.index,R.first (admissible_image r h),?_,R.read r ?_⟩
    · change R.index.toOrderHom (r.toOrderHom (last m)) = Fin.last R.dim
      rw [rl,← rj]
      exact R.last_eq (admissible_image r h)
    · rw [fix_image fix]
      exact mem
  have out : p.val = B.o.val := (congrArg Tag.out ep).symm
  obtain ⟨v,vi,vj,ev⟩ := pres
  have H := B.transfer hx S T sol (e.pre r) h b p out v vi vj ev
  apply back
  exact point_image hx S T e r h p H


end Chart

def Eligible (x : Chain.{v} n) (k : Tag.{v}) :=
  ∃ o : Fin (x.obj (last n)).size, o.val = k.out ∧
    k.cell.val.obj (Fin.last k.dim) = ⟨arity (composite x) o⟩

lemma eligible_key (e : Fits x z α) (h : Admissible i j s) (d : Fresh z α i s)
    (o : Fin (z.1.obj j).size) : Eligible x (key h d o).tag := by
  obtain ⟨a,b,ha,l,hj,h0⟩ := choices h d
  obtain ⟨rj,ej⟩ := fresh_last h d
  have er := right_obj e (Live.is_right ha l)
  have et := right_obj e rj
  rw [h0] at er
  rw [ej] at et
  have M : HEq (z.1.map (homOfLE hj)) (composite x) := by
    have u := right_map e (Live.is_right ha l) hj
    have aux {i j : Mot.Index n} (h : i ≤ j) (e : i = 0) (f : j = last n) :
        HEq (x.map (homOfLE h)) (composite x) := by subst i j; rfl
    exact u.trans (aux _ h0 ej)
  have aux {R L : PointedArity.{v+1}} (φ : R ⟶ L) (p : Fin L.size)
      (u : R = x.obj 0) (v : L = x.obj (last n)) (w : HEq φ (composite x)) :
      ∃ t : Fin (x.obj (last n)).size, t.val = p.val ∧ arity φ p = arity (composite x) t := by
    subst R L
    cases eq_of_heq w
    exact ⟨p,rfl,rfl⟩
  obtain ⟨t,ht,ar⟩ := aux _ o er et M
  let Y := leftChain h d o
  let R : Red Y s := (reduce (X := Comparison.Base) Y h).some
  rw [key_eq h d o Y rfl R]
  refine ⟨t,ht,?_⟩
  change R.cell.val.obj (Fin.last R.dim) = _
  have atj : Y.obj j = R.cell.val.obj (R.index.toOrderHom j) :=
    congrArg (fun y : Chain.{v} ⦋0⦌ => y.obj 0)
      (R.read (SimplexCategory.const _ _ j) (fun _ => ⟨0,(h.2 0).2.1⟩))
  rw [← R.last_eq h,← atj]
  unfold Y
  rw [chain_eq e h d o ha l hj h0,← ar]
  exact right z.1 a (l.trans_le hj).not_ge

namespace Join
variable (Y Z : Chain.{v} m) (a b : Mot.Index m)
  (next : ∀ k, a < k → b ≤ k) (u : Y.obj a ⟶ Z.obj b)

def obj (i : Mot.Index m) := if i ≤ a then Y.obj i else Z.obj i

lemma lo (hi : i ≤ a) : obj Y Z a i = Y.obj i := ite_eq_left hi
lemma hi (hj : ¬ j ≤ a) : obj Y Z a j = Z.obj j := ite_eq_right hj

def arrow {i j : Mot.Index m} (f : i ⟶ j) : obj Y Z a i ⟶ obj Y Z a j :=
  if hj : j ≤ a then
    eqToHom (lo Y Z a ((leOfHom f).trans hj)) ≫ Y.map f ≫ eqToHom (lo Y Z a hj).symm
  else if h : i ≤ a then
    eqToHom (lo Y Z a h) ≫ Y.map (homOfLE h) ≫ u ≫
      Z.map (homOfLE (next j (lt_of_not_ge hj))) ≫ eqToHom (hi Y Z a hj).symm
  else eqToHom (hi Y Z a h) ≫ Z.map f ≫ eqToHom (hi Y Z a hj).symm

def join : Chain.{v} m where
  obj := obj Y Z a
  map := arrow Y Z a b next u
  map_id := by
    intro i
    by_cases h : i ≤ a <;> simp [arrow,h]
  map_comp := by
    intro i j k f g
    by_cases hk : k ≤ a
    · have hj := (leOfHom g).trans hk
      simp [arrow,hk,hj]
    by_cases hj : j ≤ a
    · have hi := (leOfHom f).trans hj
      simp [arrow,hk,hj,hi]
      rw [← Y.map_comp_assoc]; rfl
    by_cases h : i ≤ a
    · simp [arrow,hk,hj,h]
      rw [← Z.map_comp_assoc]; rfl
    simp [arrow,hk,hj,h]

local notation "J" => join Y Z a b next u

lemma pull_high (r : q ⟶ m) (hr : ∀ i, a < r.toOrderHom i) :
    pull J r = pull Z r := by
  refine CategoryTheory.Functor.ext (fun i => hi Y Z a (hr i).not_ge) ?_
  intro i j f
  change arrow Y Z a b next u (homOfLE (r.toOrderHom.monotone (leOfHom f))) = _
  rw [arrow,dite_eq_right (hr j).not_ge,dite_eq_right (hr i).not_ge]
  rfl

lemma middle (l : a < b) :
    (J).map (homOfLE l.le) = eqToHom (lo Y Z a (le_refl a)) ≫ u ≫
      eqToHom (hi Y Z a l.not_ge).symm := by
  change arrow Y Z a b next u _ = _
  rw [arrow,dite_eq_right l.not_ge,dite_eq_left le_rfl]
  erw [show homOfLE (le_refl a) = 𝟙 _ from rfl,Y.map_id,Category.id_comp,
    show homOfLE (next b l) = 𝟙 _ from rfl,Z.map_id,Category.id_comp]

lemma high_map (l : a < b) (h : b ≤ j) :
    (J).map (homOfLE h) = eqToHom (hi Y Z a l.not_ge) ≫ Z.map (homOfLE h) ≫
      eqToHom (hi Y Z a (l.trans_le h).not_ge).symm := by
  change arrow Y Z a b next u _ = _
  rw [arrow,dite_eq_right (l.trans_le h).not_ge,dite_eq_right l.not_ge]

lemma reset (e : (J).obj a = Y.obj a) :
    extend J a (eqToHom e) = extend Y a (𝟙 (Y.obj a)) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    by_cases h : i ≤ a
    · exact (left _ _ h).trans ((lo Y Z a h).trans (left _ _ h).symm)
    exact (right _ _ h).trans (right _ _ h).symm
  · intro i j f
    by_cases hj : j ≤ a
    · simp only [extend,Cone.arrow,join,arrow,dite_eq_left hj,Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_trans]
    by_cases h : i ≤ a
    · simp only [extend,Cone.arrow,join,arrow,dite_eq_right hj,dite_eq_left h,dite_eq_left le_rfl,
        Category.assoc,Category.id_comp]
      erw [eqToHom_trans_assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_trans,eqToHom_trans_assoc]
    · simp [extend,Cone.arrow,hj,h]
      erw [eqToHom_trans,eqToHom_trans]


lemma capped (a : Mot.Index m) (W : Chain.{v} ⦋a.val⦌) :
    extend (pull W (cap a)) a (𝟙 _) = pull W (cap a) := by
  let Y := pull W (cap a)
  let r : m ⟶ m := SimplexCategory.mkHom ⟨fun i => min i a,fun _ _ h => min_le_min_right _ h⟩
  have hr (i) : r.toOrderHom i ≤ i := min_le_left _ _
  have low (i) : r.toOrderHom i ≤ a := min_le_right _ _
  have E : r ≫ cap a = cap a := by
    ext : 2
    funext i
    apply Fin.ext
    change min (min i.val a.val) a.val = min i.val a.val
    exact min_eq_left (min_le_right _ _)
  have aux : pull (extend Y a (𝟙 _)) r = extend Y a (𝟙 _) := by
    apply fixed_chain _ _ hr
    intro i
    by_cases h : i ≤ a
    · have w (j) (le : j ≤ i) (eq : j = i) :
          ∃ d : (extend Y a (𝟙 _)).obj j = (extend Y a (𝟙 _)).obj i,
            (extend Y a (𝟙 _)).map (homOfLE le) = eqToHom d := by
        subst j
        exact ⟨rfl,(extend Y a (𝟙 _)).map_id _⟩
      exact w _ _ (min_eq_left h)
    have w (j) (le : j ≤ i) (eq : j = a) :
        ∃ d : (extend Y a (𝟙 _)).obj j = (extend Y a (𝟙 _)).obj i,
          (extend Y a (𝟙 _)).map (homOfLE le) = eqToHom d := by
      subst j
      refine ⟨(left Y a le_rfl).trans (right Y a h).symm,?_⟩
      simp only [extend,Cone.arrow,dite_eq_right h,dite_eq_left le_rfl,
        show homOfLE (le_refl a) = 𝟙 _ from rfl,Y.map_id,Category.id_comp]
      erw [eqToHom_trans]
    exact w _ _ (min_eq_right (le_of_not_ge h))
  rw [← aux,pull_left Y a _ r low]
  change pull W (r ≫ cap a) = _
  rw [E]

lemma proj_eq {R L I : PointedArity.{v+1}} (φ : R ⟶ L) (o : Fin L.size)
    (u : I ⟶ R) (e : I = ⟨arity φ o⟩) (g : HEq u (Bridge.inclusion φ o)) :
    (show I ⟶ (⟨arity φ o⟩ : PointedArity.{v+1}) from Bridge.restrictTo φ o u) = eqToHom e := by
  subst I
  have d : u = Bridge.inclusion φ o := eq_of_heq g
  subst u
  exact funext (Bridge.project_position φ o)

lemma proj_heq {R L I R' L' : PointedArity.{v+1}}
    (φ : R ⟶ L) (o : Fin L.size) (u : I ⟶ R) (φ' : R' ⟶ L') (p : Fin L'.size)
    (er : R = R') (el : L = L') (ep : HEq φ φ') (eo : o.val = p.val)
    (e : I = ⟨arity φ' p⟩) (g : HEq u (Bridge.inclusion φ' p)) :
    ∃ d : I = ⟨arity φ o⟩,
      (show I ⟶ (⟨arity φ o⟩ : PointedArity.{v+1}) from Bridge.restrictTo φ o u) = eqToHom d := by
  subst R' L'
  cases eq_of_heq ep
  cases Fin.ext eo
  exact ⟨e,proj_eq φ o u e g⟩

lemma transport {R L R' L' : PointedArity.{v+1}} (er : R = R') (el : L = L') (f : R' ⟶ L') :
    HEq (eqToHom er ≫ f ≫ eqToHom el.symm) f := by
  subst R L
  simp


lemma reset' {Q : PointedArity.{v+1}} (e : (J).obj a = Q) :
    extend J a (eqToHom e) = extend Y a (𝟙 (Y.obj a)) := by
  have aux (Q : PointedArity.{v+1}) (w : Q = Y.obj a) (d : (J).obj a = Q) :
      extend J a (eqToHom d) = extend Y a (𝟙 (Y.obj a)) := by
    cases w.symm
    exact reset Y Z a b next u d
  exact aux Q (e.symm.trans (lo Y Z a le_rfl)) e

lemma word_join (l : a < b) (h : b ≤ j)
    (p : Fin (Z.obj j).size) (e : Y.obj a = ⟨arity (Z.map (homOfLE h)) p⟩)
    (g : HEq u (Bridge.inclusion (Z.map (homOfLE h)) p))
    (o : Fin ((J).obj j).size) (eo : o.val = p.val) :
    word J l h o = extend Y a (𝟙 (Y.obj a)) := by
  have er : (J).obj b = Z.obj b := hi Y Z a l.not_ge
  have el : (J).obj j = Z.obj j := hi Y Z a (l.trans_le h).not_ge
  have ep : HEq ((J).map (homOfLE h)) (Z.map (homOfLE h)) := by
    rw [high_map Y Z a b next u l h]
    exact transport er el _
  have eg : HEq ((J).map (homOfLE l.le)) u := by
    rw [middle Y Z a b next u l]
    exact transport (lo Y Z a le_rfl) er _
  obtain ⟨d,w⟩ := proj_heq _ o _ _ p er el ep eo ((lo Y Z a le_rfl).trans e) (eg.trans g)
  exact (congrArg (extend J a (Q := ⟨arity ((J).map (homOfLE h)) o⟩)) w).trans
    (reset' Y Z a b next u d)

def color (a : Mot.Index m) : (Δ[1] : SSet.{v+1}).obj (op m) :=
  stdSimplex.objEquiv.symm (show m ⟶ ⦋1⦌ from SimplexCategory.mkHom
    ⟨fun i => if i ≤ a then 0 else 1,by
      intro i j h
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩)

lemma color_cut (a : Mot.Index m) : Cut (stdSimplex.asOrderHom (color.{v} a)) a := by
  intro i
  change (if i ≤ a then (0 : Fin 2) else 1) = 0 ↔ _
  split <;> simp_all

lemma last_op (x : Chain.{v} n) (α : m ⟶ n) (eb : α.toOrderHom b = 0)
    (ej : α.toOrderHom j = last n) (p : Fin (x.obj (last n)).size) (h : b ≤ j) :
    ∃ o : Fin ((pull x α).obj j).size, o.val = p.val ∧
      arity ((pull x α).map (homOfLE h)) o = arity (composite x) p := by
  change ∃ o : Fin (x.obj (α.toOrderHom j)).size, o.val = p.val ∧
    arity (x.map (homOfLE (α.toOrderHom.monotone h))) o = _
  have aux {c d : Mot.Index n} (v : c ≤ d) (hc : c = 0) (hd : d = last n) :
      ∃ o : Fin (x.obj d).size, o.val = p.val ∧
        arity (x.map (homOfLE v)) o = arity (composite x) p := by
    subst c d
    exact ⟨p,rfl,rfl⟩
  exact aux _ eb ej

include next in
lemma build (x : Chain.{v} n) (α : m ⟶ n) (l : a < b)
    (eb : α.toOrderHom b = 0) (ej : α.toOrderHom (last m) = last n)
    (inj : ∀ i j, a < i → a < j → α.toOrderHom i = α.toOrderHom j → i = j)
    (sur : ∀ k, ∃ i, a < i ∧ α.toOrderHom i = k)
    (W : Comparison.Base.{v}.nonDegenerate a.val)
    (p : Fin (x.obj (last n)).size)
    (ep : W.val.obj (Fin.last a.val) = ⟨arity (composite x) p⟩) :
    ∃ B : Chart x, B.tag = ⟨a.val,W,p.val⟩ := by
  let y := pull W.val (cap a)
  let z := pull x α
  have hj : b ≤ last m := Fin.le_last _
  obtain ⟨v,ev,ar⟩ := last_op b x α eb ej p hj
  have e : y.obj a = ⟨arity (z.map (homOfLE hj)) v⟩ := by
    have eq : (cap a).toOrderHom a = Fin.last a.val := Fin.ext (min_self _)
    change W.val.obj ((cap a).toOrderHom a) = _
    rw [eq,ep]
    exact congrArg PointedArity.mk ar.symm
  let u : y.obj a ⟶ z.obj b := eqToHom e ≫
    (show (⟨arity (z.map (homOfLE hj)) v⟩ : PointedArity.{v+1}) ⟶ z.obj b from
      Bridge.inclusion (z.map (homOfLE hj)) v)
  have g : HEq u (Bridge.inclusion (z.map (homOfLE hj)) v) := by
    have aux {I K R : PointedArity.{v+1}} (h : I = K) (f : K ⟶ R) :
        HEq (eqToHom h ≫ f) f := by subst I; simp
    exact aux e _
  let w : Piece.{v} m := (join y z a b next u,color a)
  have cut : Cut (stdSimplex.asOrderHom w.2) a := color_cut a
  have fit : Fits x w α := by
    intro k r hr
    exact pull_high y z a b next u r (fun i => after _ cut (hr i))
  have eq : w.1.obj (last m) = z.obj (last m) := hi y z a (l.trans_le hj).not_ge
  let o := Fin.cast (congrArg PointedArity.size eq.symm) v
  let H : Expanded fit a o := {
    cut := cut
    inj := fun i j hi hj => inj i j (after _ cut hi) (after _ cut hj)
    sur := by
      intro k
      obtain ⟨i,hi,h⟩ := sur k
      exact ⟨i,Live.is_right cut hi,h⟩
    cell := W
    chain := by
      intro l' s i h d
      rw [chain_eq fit h d o cut l hj eb]
      exact (word_join y z a b next u l hj v e g o rfl).trans (capped a W.val)
  }
  exact ⟨⟨m,w,α,fit,a,o,H⟩,by change Tag.mk a.val W v.val = _; rw [ev]⟩

end Join

lemma construct (x : Chain.{v} n) (d : ℕ) (W : Comparison.Base.{v}.nonDegenerate d)
    (p : Fin (x.obj (last n)).size)
    (ep : W.val.obj (Fin.last d) = ⟨arity (composite x) p⟩) :
    ∃ B : Chart x, B.tag = ⟨d,W,p.val⟩ := by
  let m := ⦋d+1+n.len⦌
  let a : Mot.Index m := ⟨d,by change d < d+1+n.len+1; omega⟩
  let b : Mot.Index m := ⟨d+1,by change d+1 < d+1+n.len+1; omega⟩
  let α : m ⟶ n := SimplexCategory.mkHom ⟨fun i => ⟨i.val - (d+1),by
    have : i.val < d+1+n.len+1 := i.isLt
    omega⟩, fun _ _ h => Nat.sub_le_sub_right h _⟩
  have next (i) (h : a < i) : b ≤ i := h
  have l : a < b := Nat.lt_succ_self _
  have eb : α.toOrderHom b = 0 := Fin.ext (Nat.sub_self _)
  have ej : α.toOrderHom (last m) = last n := by
    apply Fin.ext
    change d+1+n.len-(d+1) = n.len
    omega
  have inj (i j) (hi : a < i) (hj : a < j) (eq : α.toOrderHom i = α.toOrderHom j) : i = j := by
    have e : i.val - (d+1) = j.val - (d+1) := congrArg Fin.val eq
    have li : d < i.val := hi
    have lj : d < j.val := hj
    exact Fin.ext (by omega)
  have sur (k : Mot.Index n) : ∃ i, a < i ∧ α.toOrderHom i = k := by
    let i : Mot.Index m := ⟨d+1+k.val,by change d+1+k.val < d+1+n.len+1; omega⟩
    exact ⟨i,show d < d+1+k.val by omega,Fin.ext (show d+1+k.val-(d+1) = k.val by omega)⟩
  exact Join.build a b next x α l eb ej inj sur W p ep

lemma realize (x : Chain.{v} n) (k : Tag.{v}) (h : Eligible x k) :
    ∃ B : Chart x, B.tag = k ∧ (B.a.val = 0 → ∃ p, B = initialChart x p) := by
  obtain ⟨d,W,o⟩ := k
  obtain ⟨p,hp,ep⟩ := h
  change p.val = o at hp
  subst o
  by_cases hd : d = 0
  · subst d
    refine ⟨initialChart x p,?_,fun _ => ⟨p,rfl⟩⟩
    let y : Comparison.Base.{v}.nonDegenerate 0 := (initialChart x p).E.cell
    have he : y = W := Subtype.ext (ComposableArrows.ext₀ ep.symm)
    exact congrArg (fun w => Tag.mk 0 w p.val) he
  obtain ⟨B,eq⟩ := construct x d W p ep
  exact ⟨B,eq,fun hz => (hd ((congrArg Tag.dim eq).symm.trans hz)).elim⟩

theorem complete (hx : ∀ Q, x ≠ Constant.chain Q n) (S : Seed P F) : Finished P := by
  let K := {k : Tag.{v} // Eligible x k}
  let B (k : K) := (realize x k.val k.property).choose
  have tag (k : K) : (B k).tag = k.val := (realize x k.val k.property).choose_spec.1
  apply finish_selected hx S (Set.range B)
  · rintro _ _ ⟨k,rfl⟩ ⟨u,rfl⟩ eq
    rw [tag,tag] at eq
    exact congrArg B (Subtype.ext eq)
  · rintro _ ⟨k,rfl⟩
    exact (realize x k.val k.property).choose_spec.2
  · intro T m z α e i j l s h d o sol
    let k : K := ⟨(key h d o).tag,eligible_key e h d o⟩
    have H : (B k).Solved hx S T := by
      intro l s h
      exact sol (B k) ⟨k,rfl⟩ (tag k) h
    exact (B k).transfer_key hx S T H e h d o (tag k)

end Codes
end Normal
end GeoVolumeTwo.MotDayFiberRectification.Frames.Mixed

namespace GeoVolumeTwo.MotDayFiberRectification.Frames
/-- Extend the partial frame over a nonconstant right simplex using its seed. -/
theorem mixed : Expected.mixed.{v} := by
  intro C inst D c _ k x hx P F S
  exact Mixed.Normal.complete hx S
end GeoVolumeTwo.MotDayFiberRectification.Frames
