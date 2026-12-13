import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberFaces
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Cone Initial Matching MotDayPowerTransport MotDay.Operations MotMappingCore.LongHom
namespace Faces
variable {n m l q : SimplexCategory} {C : SSet.{v}}
  {D : SymmetricMonoidal.{v}} {c : Coordinates D C} {x : Chain.{v} n}
  (P : Partial c x) {z w : Piece.{v} m} {α β : m ⟶ n}
  {i j : Mot.Index m} {s : Mot.Flag m l}

abbrev available (z : Piece.{v} m) (α : m ⟶ n) (a : q ⟶ m) :=
  Known (Prism.map a.op z) (a ≫ α)

def read (e : Fits x z α) (a : q ⟶ m) (k : available z α a) :=
  P.get _ _ _ (e.pre a) k

lemma preAvail {a : q ⟶ m} (k : available z α a) (p : l ⟶ q) :
    available z α (p ≫ a) := k.pre p

lemma read_nat (e : Fits x z α) {a : q ⟶ m} (k : available z α a)
    {p : l ⟶ q} {b : l ⟶ m} (d : available z α b) (u : p ≫ a = b) :
    read P e b d = (read P e a k).restrict p := by
  subst b
  exact P.nat _ _ _ (e.pre a) k _ p

lemma canonical {p : m ⟶ m} (d : Domain z α s) (u : ∀ b, ∃ t, p.toOrderHom b ∈ s t) :
    available z α p := by
  obtain ⟨r,f,k⟩ := d
  have eq : p ≫ r = p := by
    ext : 2
    funext b
    obtain ⟨t,ht⟩ := u b
    exact f t _ ht
  exact eq ▸ (show available z α (p ≫ r) from preAvail k p)

lemma act_eq (Z : Cone.Simplex.{v} m) {a b : Mot.Index m} {t : Mot.Flag m l}
    (g : Admissible a b t) (h : Admissible i j s) (u : a = i) (v : b = j) (w : t = s) :
    HEq (Z.act _ _ _ _ g) (Z.act _ _ _ _ h) := by subst_vars; rfl

lemma ob_eq (e : Fits x z α) {r : m ⟶ m} (k : available z α r)
    (u : r.toOrderHom i = i) :
    power C (z.1.obj i).size = ((read P e r k).ob i).val := by
  refine Eq.trans ?_ (P.objects _ _ _ (e.pre r) k i).symm
  exact congrArg (fun b => power C (z.1.obj b).size) u.symm

section Move
variable {A B L U V W : SSet.{v}}
private lemma move_core {f : Family m A B} {g : Family m U V}
    (l : A = U) (r : B = V) (h : HEq f g) (e : CoreFamily g) : CoreFamily f := by
  subst U V; cases h; exact e

private lemma move_natural {f : Family m A B} {g : Family m U V}
    {f' : Family l A B} {g' : Family l U V}
    (a : A = U) (b : B = V) (h : HEq f g) (k : HEq f' g') (α : l ⟶ m)
    (e : g' = (stdSimplex.map α ▷ U) ≫ g) :
    f' = (stdSimplex.map α ▷ A) ≫ f := by
  subst U V; cases h; cases k; exact e

private lemma move_comp {f : Family m A B} {g : Family m B L} {h : Family m A L}
    {f' : Family m U V} {g' : Family m V W} {h' : Family m U W}
    (a : A = U) (b : B = V) (d : L = W) (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    (e : ∀ z, run h' z = run g' (run f' z)) : ∀ z, run h z = run g (run f z) := by
  subst U V W; cases hf; cases hg; cases hh; exact e

private lemma move_unit {f : Family m A A} {g : Family m U U}
    (a : A = U) (h : HEq f g) (e : ∀ z, run g z = z) : ∀ z, run f z = z := by
  subst U; cases h; exact e

private lemma asFamily (a : A = U) (b : B = V) (g : Family m U V) :
    ∃ f : Family m A B, HEq f g := by
  subst U V; exact ⟨g,HEq.rfl⟩
end Move

lemma exists_action (e : Fits x z α) (h : Admissible i j s) (d : Domain z α s) :
    ∃ f : Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size),
      ∀ (r : m ⟶ m), Fixes r s → ∀ k, HEq f ((read P e r k).act i j _ s h) := by
  obtain ⟨p,g,u⟩ := retractFlag h
  have b := canonical d u
  obtain ⟨f,hf⟩ := asFamily (ob_eq P e b (g 0 _ (h.2 0).1))
    (ob_eq P e b (g 0 _ (h.2 0).2.1)) ((read P e p b).act _ _ _ _ h)
  refine ⟨f,fun r t k => hf.trans ?_⟩
  have eq : p ≫ r = p := by
    ext : 2
    funext y
    obtain ⟨a,ha⟩ := u y
    exact t a _ ha
  rw [read_nat P e k b eq]
  exact act_eq _ (admissible_image p h) h (g 0 _ (h.2 0).1) (g 0 _ (h.2 0).2.1) (fix_image g)

def action (e : Fits x z α) (h : Admissible i j s) (d : Domain z α s) :=
  (exists_action P e h d).choose

lemma action_eq (e : Fits x z α) (h : Admissible i j s) (d : Domain z α s) :
    ∀ (r : m ⟶ m), Fixes r s → ∀ k, HEq (action P e h d) ((read P e r k).act i j _ s h) :=
  (exists_action P e h d).choose_spec

lemma relabel (e : Fits x z α) (f : Fits x z β) (u : Agree z α β)
    (h : Admissible i j s) (d : Domain z α s) (b : Domain z β s) :
    action P e h d = action P f h b := by
  obtain ⟨r,g,v⟩ := retractFlag h
  have k := canonical d v
  have t := canonical b v
  have eq : read P e r k = read P f r t :=
    P.labels _ _ _ _ _ _ _ _ (fun y hy => u _ hy)
  have w := action_eq P e h d r g k
  rw [eq] at w
  exact eq_of_heq (w.trans (action_eq P f h b r g t).symm)

lemma restriction (e : Fits x z α) (a : q ⟶ m) {i j : Mot.Index q} {s : Mot.Flag q l}
    (h : Admissible i j s) (d : Domain (Prism.map a.op z) (a ≫ α) s)
    (b : Domain z α (imageFlag a s)) :
    action P (e.pre a) h d = action P e (admissible_image a h) b := by
  obtain ⟨p,g,v⟩ := retractFlag h
  obtain ⟨r,u,k⟩ := id b
  have eq : p ≫ a ≫ r = p ≫ a := by
    ext : 2
    funext y
    obtain ⟨t,ht⟩ := v y
    exact u t _ (Set.mem_image_of_mem _ ht)
  have t := canonical d v
  have w := action_eq P (e.pre a) h d p g t
  have E : read P (e.pre a) p t = (read P e r k).restrict (p ≫ a) :=
    read_nat P e k (b := p ≫ a) t ((Category.assoc p a r).trans eq)
  rw [E] at w
  refine eq_of_heq (w.trans (HEq.trans ?_ (action_eq P e (admissible_image a h) b r u k).symm))
  apply act_eq _ (admissible_image (p ≫ a) h) (admissible_image a h)
  · exact congrArg a.toOrderHom (g 0 _ (h.2 0).1)
  · exact congrArg a.toOrderHom (g 0 _ (h.2 0).2.1)
  · funext y
    exact Set.image_congr (fun _ hy => congrArg a.toOrderHom (g y _ hy))

private lemma pull_extend (y : Chain.{v} n) (a : Mot.Index n)
    {Q : PointedArity.{v+1}} (u : y.obj a ⟶ Q)
    (f : m ⟶ n) (b : Mot.Index m)
    (hf : ∀ j, f.toOrderHom j ≤ a ↔ j ≤ b) :
    pull (extend y a u) f =
      extend (pull y f) b (y.map (homOfLE ((hf b).mpr le_rfl)) ≫ u) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    change obj y a Q (f.toOrderHom i) = obj (pull y f) b Q i
    simp only [obj,hf]; rfl
  · intro i j g
    change arrow y a u (homOfLE (f.toOrderHom.monotone (leOfHom g))) = _
    by_cases hj : j ≤ b
    · simp only [extend,Cone.arrow,dite_eq_left hj,dite_eq_left ((hf j).mpr hj)]
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans]; rfl
    by_cases hi : i ≤ b
    · simp only [extend,Cone.arrow,dite_eq_right hj,dite_eq_right (mt (hf j).mp hj),
        dite_eq_left hi,dite_eq_left ((hf i).mpr hi)]
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans,Category.assoc (y.map _) u,← y.map_comp_assoc]; rfl
    · simp [extend,Cone.arrow,hj,hi,mt (hf j).mp hj,mt (hf i).mp hi]
      erw [eqToHom_trans,eqToHom_trans]; rfl


private lemma pull_screen (y : Chain.{v} m) {a : Mot.Index m} (r : m ⟶ m)
    (b : Mot.Index m) (hf : ∀ j, r.toOrderHom j ≤ a ↔ j ≤ b)
    {d : Mot.Index m} (hd : b < d) (o : Fin (y.obj (r.toOrderHom d)).size) :
    Live.screen (pull y r) hd o =
      pull (Live.screen y (lt_of_not_ge (mt (hf d).mp hd.not_ge)) o) r := by
  unfold Live.screen
  rw [pull_extend _ _ _ r b hf]
  let u := (hf b).mpr le_rfl
  let v := (lt_of_not_ge (mt (hf d).mp hd.not_ge)).le
  have eq : (pull y r).map (homOfLE hd.le) =
      y.map (homOfLE u) ≫ y.map (homOfLE v) := by
    rw [← y.map_comp]
    rfl
  rw [eq]
  apply congrArg (extend (pull y r) b (Q := ⟨1⟩))
  funext t
  change Bridge.output (fun z => (y.map (homOfLE u) z).bind (y.map (homOfLE v))) o t =
    (y.map (homOfLE u) t).bind (Bridge.output (y.map (homOfLE v)) o)
  unfold Bridge.output
  cases e : y.map (homOfLE u) t <;> simp [e]

private lemma last_left (r : m ⟶ m) (a : Mot.Index m) (h : r.toOrderHom i ≤ a) :
    ∃ b, ∀ j, r.toOrderHom j ≤ a ↔ j ≤ b := by
  let S := Finset.univ.filter (fun j => r.toOrderHom j ≤ a)
  have hn : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  refine ⟨S.max' hn, fun j => ⟨fun e => Finset.le_max' S _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e⟩), fun u => (r.toOrderHom.monotone u).trans ?_⟩⟩
  exact (Finset.mem_filter.mp (S.max'_mem hn)).2

private lemma linked_pull (r : m ⟶ m) {a b : Mot.Index m}
    (hf : ∀ j, r.toOrderHom j ≤ a ↔ j ≤ b)
    {o p} (u : Live.Linked z w a (r.toOrderHom j) o p) :
    Live.Linked (Prism.map r.op z) (Prism.map r.op w) b j o p := by
  refine ⟨u.1,?_⟩
  intro d hd l v t e g k
  exact (pull_screen z.1 r b hf hd v).trans
    ((congrArg (fun y => pull y r)
      (u.2 _ (lt_of_not_ge (mt (hf d).mp hd.not_ge)) (r.toOrderHom.monotone l)
        v t e g k)).trans (pull_screen w.1 r b hf hd t).symm)

private lemma transfer_compare {a i' j' : Mot.Index m}
    (ei : i' = i) (ej : j' = j)
    (f : Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size))
    (g : Family l (power C (w.1.obj i).size) (power C (w.1.obj j).size))
    (H : ∀ o p, Live.Linked z w a j' o p →
      ∃ (f' : Family l (power C (z.1.obj i').size) (power C (z.1.obj j').size))
        (g' : Family l (power C (w.1.obj i').size) (power C (w.1.obj j').size)),
        HEq f f' ∧ HEq g g' ∧ HEq (f' ≫ entry C _ o) (g' ≫ entry C _ p))
    {o p} (u : Live.Linked z w a j o p) :
    HEq (f ≫ entry C _ o) (g ≫ entry C _ p) := by
  subst i' j'
  obtain ⟨_,_,hf,hg,k⟩ := H o p u
  cases hf
  cases hg
  exact k

lemma comparison (e : Fits x z α) (f : Fits x w α) {a}
    (hz : Cut (stdSimplex.asOrderHom z.2) a) (hw : Cut (stdSimplex.asOrderHom w.2) a)
    (hi : i ≤ a) (hj : a < j) {o p} (u : Live.Linked z w a j o p)
    (h : Admissible i j s) (d : Domain z α s) (b : Domain w α s) :
    HEq (action P e h d ≫ entry C _ o) (action P f h b ≫ entry C _ p) := by
  obtain ⟨r,g,v⟩ := retractFlag h
  have ei := g 0 _ (h.2 0).1
  have ej := g 0 _ (h.2 0).2.1
  obtain ⟨t,ht⟩ := last_left r a (ei.trans_le hi)
  have k := canonical d v
  have y := canonical b v
  refine transfer_compare ei ej _ _ ?_ u
  intro o' p' u'
  obtain ⟨F,G,hF,hG,L⟩ := P.compare _ _ _ _ (e.pre r) (f.pre r) k y t
    (fun j => (hz _).trans (ht j)) (fun j => (hw _).trans (ht j)) i j
    ((ht i).mp (ei.trans_le hi)) (lt_of_not_ge (mt (ht j).mpr (hj.trans_eq ej.symm).not_ge))
    o' p' (linked_pull r ht u') l s h
  exact ⟨F,G,(action_eq P e h d r g k).trans hF,(action_eq P f h b r g y).trans hG,L⟩

private lemma transfer_right {i' j' : Mot.Index m} (ei : i' = i) (ej : j' = j)
    (f : Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size))
    (u : i' ≤ j')
    (g : Family l (power C (z.1.obj i').size) (power C (z.1.obj j').size))
    (e : HEq f g) (k : ∀ o, Bridge.Invariant (z.1.map (homOfLE u)) o (g ≫ entry C _ o)) :
    ∀ (w : i ≤ j) o, Bridge.Invariant (z.1.map (homOfLE w)) o (f ≫ entry C _ o) := by
  subst i' j'
  cases e
  exact fun _ => k

lemma right_action (e : Fits x z α) (h : Admissible i j s) (d : Domain z α s)
    (hi : OnRight z i) (u : i ≤ j) :
    ∀ o, Bridge.Invariant (z.1.map (homOfLE u)) o (action P e h d ≫ entry C _ o) := by
  obtain ⟨r,g,v⟩ := retractFlag h
  have k := canonical d v
  have hr : ∀ b, OnRight (Prism.map r.op z) b := by
    intro b
    obtain ⟨t,ht⟩ := v b
    change stdSimplex.asOrderHom z.2 (r.toOrderHom b) = 1
    unfold OnRight at hi
    exact le_antisymm (Fin.le_last _) (hi.symm.trans_le
      ((stdSimplex.asOrderHom z.2).monotone ((h.2 t).2.2 ht).1))
  obtain ⟨G,H,L⟩ := P.local_action _ _ _ (e.pre r) k hr i j u l s h
  exact transfer_right (z := z) (g 0 _ (h.2 0).1) (g 0 _ (h.2 0).2.1)
    _ (r.toOrderHom.monotone u) G ((action_eq P e h d r g k).trans H) L u

def build : Faces P where
  act e _ _ _ _ h d := action P e h d
  prescribed e _ _ _ _ h d := action_eq P e h d
  inv := by
    intro m z α e i j l s h d
    obtain ⟨r,g,k⟩ := id d
    exact move_core (ob_eq P e k (g 0 _ (h.2 0).1)) (ob_eq P e k (g 0 _ (h.2 0).2.1))
      (action_eq P e h d r g k) ((read P e r k).inv _ _ _ _ h rfl)
  natural := by
    intro m z α e i j l s h d q a t b
    obtain ⟨r,g,k⟩ := id d
    exact move_natural (ob_eq P e k (g 0 _ (h.2 0).1)) (ob_eq P e k (g 0 _ (h.2 0).2.1))
      (action_eq P e h d r g k) (action_eq P e t b r (fun y => g (a.toOrderHom y)) k)
      a ((read P e r k).natural _ _ _ _ h _ a t)
  unit := by
    intro m z α e i l s h d u
    obtain ⟨r,g,k⟩ := id d
    exact move_unit (ob_eq P e k (g 0 _ (h.2 0).1)) (action_eq P e h d r g k)
      ((read P e r k).unit _ _ _ h u)
  comp := by
    intro m z α e i j k l s t u h g w d b a eq
    obtain ⟨r,f,y⟩ := id a
    have fs : Fixes r s := fun q v hv => f q v ((eq q).symm ▸ (show v ∈ s q ∪ t q from Or.inl hv))
    have ft : Fixes r t := fun q v hv => f q v ((eq q).symm ▸ (show v ∈ s q ∪ t q from Or.inr hv))
    exact move_comp (ob_eq P e y (fs 0 _ (h.2 0).1)) (ob_eq P e y (ft 0 _ (g.2 0).1))
      (ob_eq P e y (ft 0 _ (g.2 0).2.1)) (action_eq P e h d r fs y)
      (action_eq P e g b r ft y) (action_eq P e w a r f y)
      ((read P e r y).comp _ _ _ _ _ _ _ h g w eq)
  labels e f u _ _ _ _ h d b := relabel P e f u h d b
  restrict e _ a _ _ _ _ h d b := restriction P e a h d b
  compare e f _ hz hw _ _ hi hj _ _ u _ _ h d b := comparison P e f hz hw hi hj u h d b
  invariant e _ _ _ _ h d hi u := right_action P e h d hi u

end Faces

theorem faces_conditional : Expected.faces.{v} := by
  intro C _ D c _ k x _ P
  exact ⟨Faces.build P⟩

end GeoVolumeTwo.MotDayFiberRectification.Frames

theorem _root_.«GeoVolumeTwo».«MotDayFiberRectification».«Frames».«faces» : _root_.«GeoVolumeTwo».«MotDayFiberRectification».«Frames».«Expected».«faces» :=
  @_root_.«GeoVolumeTwo».«MotDayFiberRectification».«Frames».«faces_conditional»
