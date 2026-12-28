import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03

open CategoryTheory TopologicalSpace Specs.JointFoundations.FND08
open Specs.JointFoundations.FND08.Descent
namespace JointFoundations.FND08.Descent
noncomputable section
universe t v w u z

theorem criterionAux {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B]
    (F : A ⥤ B) : HasQuasiInverse F ↔ Glues F ∧ Effective F := by
  rw [hasQuasiInverse_iff]
  constructor
  · rintro ⟨hf, hi, he⟩
    refine ⟨fun x y a => ?_, he.mem_essImage⟩
    obtain ⟨b, e⟩ := hf.map_surjective a
    exact ⟨b, e, fun c hc => hi.map_injective (hc.trans e.symm)⟩
  · rintro ⟨hg, he⟩
    exact ⟨⟨fun {x y} a => (hg x y a).exists⟩,
      ⟨fun {x y b c} e => (hg x y (F.map c)).unique e rfl⟩, ⟨he⟩⟩

theorem criterion : Criterion.{t,v,w,u,z} := by
  intro C _ E _ p R h I S X f sq tr
  exact criterionAux _

theorem sheafFibration : SheafFibration.{u} := by
  intro X _
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro P V f
  let Q : Total X := ⟨V, cut P.sheaf f.le⟩
  let a : Q ⟶ P := Arrow.mk f.le (lift P.sheaf f.le)
  have ha : (projection X).IsHomLift f a := Functor.IsHomLift.map (p := projection X) a
  refine ⟨Q, a, ⟨?_⟩⟩
  · intro R g b _
    let c : R ⟶ Q := Arrow.mk g.le (Arrow.map b)
    refine ⟨c, ⟨Functor.IsHomLift.map (p := projection X) c, rfl⟩, ?_⟩
    intro d hd
    exact congrArg (fun e : R ⟶ P => (Arrow.mk g.le (Arrow.map e) : Arrow R Q)) hd.2

theorem cartesian : Cartesian.{u} := by
  intro X _ U V W G h F k a
  exact ⟨a, rfl, fun _ e => e⟩

variable {X : Type u} [TopologicalSpace X] {U V W Z : Opens X} {I J : Type u}
  {A : Cover U I}

lemma sep (F : Sh Z) (h : V ≤ Z) (A : Cover U I) (k : V ≤ U)
    {s t : F.S V h} (e : ∀ i (W : Opens X) (l : W ≤ V), W ≤ A.piece i →
      F.r h l s = F.r h l t) : s = t := by
  let B : Cover V I := ⟨fun i => V ⊓ A.piece i, fun _ => inf_le_left, by
    intro x hx
    obtain ⟨i, hi⟩ := A.covers x (k hx)
    exact ⟨i, hx, hi⟩⟩
  apply (F.glue h B (fun i => F.r h (B.sub i) t) (by
    intros; rw [F.trans, F.trans])).unique _ (fun _ => rfl)
  exact fun i => e i _ (B.sub i) inf_le_right

lemma assemble (F : Sh Z) (h : V ≤ Z) (A : Cover U I) (k : V ≤ U)
    (s : ∀ i (W : Opens X) (l : W ≤ V), W ≤ A.piece i → F.S W (l.trans h))
    (nat : ∀ i (W : Opens X) (l : W ≤ V) a (T : Opens X) (m : T ≤ W),
      F.r (l.trans h) m (s i W l a) = s i T (m.trans l) (m.trans a))
    (agree : ∀ i j W l a b, s i W l a = s j W l b) :
    ∃ x : F.S V h, ∀ i W l a, F.r h l x = s i W l a := by
  let B : Cover V I := ⟨fun i => V ⊓ A.piece i, fun _ => inf_le_left, by
    intro x hx
    obtain ⟨i, hi⟩ := A.covers x (k hx)
    exact ⟨i, hx, hi⟩⟩
  obtain ⟨x, hx, _⟩ := F.glue h B (fun i => s i _ (B.sub i) inf_le_right) (by
    intro i j T a b
    rw [nat, nat]
    apply agree)
  refine ⟨x, fun i W l a => ?_⟩
  have m : W ≤ B.piece i := le_inf l a
  exact (F.trans h (B.sub i) m x).symm.trans
    ((congrArg (F.r ((B.sub i).trans h) m) (hx i)).trans (nat i _ _ _ W m))

/-- Store each component on V ∩ Uᵢ together with all its restrictions. -/
@[ext] structure Tuple (D : Datum A) (V : Opens X) where
  val (i : I) (W : Opens X) (l : W ≤ V) (a : W ≤ A.piece i) : (D.F i).S W a
  nat (i : I) (W : Opens X) (l : W ≤ V) (a : W ≤ A.piece i) (T : Opens X) (m : T ≤ W) :
    (D.F i).r a m (val i W l a) = val i T (m.trans l) (m.trans a)
  compat (i j : I) (W : Opens X) (l : W ≤ V) (a : W ≤ A.piece i) (b : W ≤ A.piece j) : D.θ i j W a b (val i W l a) = val j W l b

variable {D : Datum A}

def shrink (k : W ≤ V) (s : Tuple D V) : Tuple D W where
  val i T l := s.val i T (l.trans k)
  nat i T l := s.nat i T (l.trans k)
  compat i j T l := s.compat i j T (l.trans k)

theorem tupleGlue (B : Cover V J) (s : ∀ j, Tuple D (B.piece j))
    (agree : ∀ i j (T : Opens X) (a : T ≤ B.piece i) (b : T ≤ B.piece j),
      shrink a (s i) = shrink b (s j)) :
    ∃! x : Tuple D V, ∀ j, shrink (B.sub j) x = s j := by
  have ex (i : I) (W : Opens X) (l : W ≤ V) (a : W ≤ A.piece i) :=
    assemble (D.F i) a B l (fun j T m b => (s j).val i T b (m.trans a))
      (fun j T m b R n => (s j).nat i T b (m.trans a) R n)
      (fun j k T m b c => congrArg (fun t : Tuple D T => t.val i T le_rfl (m.trans a))
        (agree j k T b c))
  choose x hx using ex
  let t : Tuple D V := {
    val := x
    nat := by
      intro i W l a T m
      apply sep (D.F i) (m.trans a) B (m.trans l)
      intro j R n b
      rw [Sh.trans, hx i W l a j R _ b, hx i T _ _ j R n b]
    compat := by
      intro i k W l a c
      apply sep (D.F k) c B l
      intro j R n b
      rw [D.nat, hx i W l a j R n b, hx k W l c j R n b, Tuple.compat] }
  refine ⟨t, ?_, ?_⟩
  · intro j
    apply Tuple.ext
    funext i W l a
    exact ((D.F i).self a _).symm.trans (hx i W (l.trans (B.sub j)) a j W le_rfl l)
  · intro y hy
    apply Tuple.ext
    funext i W l a
    apply sep (D.F i) a B l
    intro j R n b
    change _ = (D.F i).r a n (x i W l a)
    rw [y.nat, hx i W l a j R n b]
    exact congrArg (fun z : Tuple D (B.piece j) => z.val i R b (n.trans a)) (hy j)

def glued (D : Datum A) : Sh U where
  S V _ := Tuple D V
  r _ k := shrink k
  self := by intros; rfl
  trans := by intros; rfl
  glue _ := fun {_} B => tupleGlue B

theorem transitions : Transitions.{u} := by
  intro X _ U I A D i j
  refine ⟨{ hom := (⟨fun V h => D.θ i j V (h.trans inf_le_left) (h.trans inf_le_right),
                      fun h k s => D.nat i j _ _ k s⟩ : Map _ _)
            inv := (⟨fun V h => D.θ j i V (h.trans inf_le_right) (h.trans inf_le_left),
                      fun h k s => D.nat j i _ _ k s⟩ : Map _ _)
            hom_inv_id := ?_
            inv_hom_id := ?_ }, fun _ _ => rfl⟩
  · apply Map.ext
    funext V h s
    exact (D.tri i j i V _ _ _ s).trans (D.diag i V _ s)
  · apply Map.ext
    funext V h s
    exact (D.tri j i j V _ _ _ s).trans (D.diag j V _ s)

def project (D : Datum A) : Compatible ((restrict A).obj (glued D)) D where
  f i := {
    app := fun V a (s : Tuple D V) => s.val i V le_rfl a
    nat := fun {V W} a k (s : Tuple D V) => s.nat i V le_rfl a W k }
  comm i j V a b s := Tuple.compat s i j V le_rfl a b

def transport (D : Datum A) (i : I) (V : Opens X) (a : V ≤ A.piece i)
    (s : (D.F i).S V a) : Tuple D V where
  val j W l b := D.θ i j W (l.trans a) b ((D.F i).r a l s)
  nat j W l b T m := by rw [D.nat, Sh.trans]
  compat j k W l b c := D.tri i j k W _ b c _

def extend (D : Datum A) : Compatible D ((restrict A).obj (glued D)) where
  f i := {
    app := transport D i
    nat := by
      intro V W a k s
      apply Tuple.ext
      funext j T l b
      change D.θ i j T _ b ((D.F i).r a (l.trans k) s) =
        D.θ i j T _ b ((D.F i).r (k.trans a) l ((D.F i).r a k s))
      rw [Sh.trans] }
  comm := by
    intro i j V a b s
    apply Tuple.ext
    funext k T l c
    change D.θ i k T _ c ((D.F i).r a l s) =
      D.θ j k T _ c ((D.F j).r b l (D.θ i j V a b s))
    rw [D.nat, D.tri]

def recovery (D : Datum A) : (restrict A).obj (glued D) ≅ D where
  hom := project D
  inv := extend D
  hom_inv_id := by
    apply Compatible.ext
    funext i
    apply Map.ext
    funext V a s
    let t : Tuple D V := s
    apply Tuple.ext
    funext j W l b
    change D.θ i j W _ b ((D.F i).r a l (t.val i V le_rfl a)) = t.val j W l b
    rw [t.nat, t.compat]
  inv_hom_id := by
    apply Compatible.ext
    funext i
    apply Map.ext
    funext V a s
    change D.θ i i V a a ((D.F i).r a le_rfl s) = s
    rw [D.diag, Sh.self]

theorem glueMaps (A : Cover U I) : Glues (restrict A) := by
  intro F G f
  let g : Compatible ((restrict A).obj F) ((restrict A).obj G) := f
  have ex (V : Opens X) (h : V ≤ U) (s : F.S V h) :=
    assemble G h A h (fun i W l a => (g.f i).app W a (F.r h l s))
      (by
        intro i W l a T m
        exact ((g.f i).nat a m (F.r h l s)).trans
          (congrArg ((g.f i).app T (m.trans a)) (F.trans h l m s)))
      (fun i j W l a b => g.comm i j W a b (F.r h l s))
  choose x hx using ex
  let b : Map F G := {
    app := x
    nat := by
      intro V W h k s
      apply sep G (k.trans h) A (k.trans h)
      intro i T l a
      rw [G.trans, hx V h s i T _ a, hx W _ _ i T l a, F.trans] }
  refine ⟨b, ?_, ?_⟩
  · apply Compatible.ext
    funext i
    apply Map.ext
    funext V a s
    have h := a.trans (A.sub i)
    exact (G.self h _).symm.trans ((hx V h s i V le_rfl a).trans
      (congrArg ((g.f i).app V a) (F.self h s)))
  · intro c hc
    let d : Map F G := c
    apply Map.ext
    funext V h s
    apply sep G h A h
    intro i W l a
    change G.r h l (d.app V h s) = G.r h l (x V h s)
    rw [d.nat, hx V h s i W l a]
    exact congrArg (fun m : Compatible ((restrict A).obj F) ((restrict A).obj G) =>
      (m.f i).app W a (F.r h l s)) hc

theorem openDescent : OpenDescent.{u} := by
  intro X _ U I A
  have he : Effective (restrict A) := fun D => ⟨glued D, ⟨recovery D⟩⟩
  exact ⟨glueMaps A, he, (criterionAux _).mpr ⟨glueMaps A, he⟩⟩

end
end JointFoundations.FND08.Descent
