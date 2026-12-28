import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SatExt
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BackForth

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w z t i
namespace JointFoundations.FND03
open BF

def IsStronglyHomogeneous (L : Language.{u,v}) (M : Type w)
    [L.Structure M] [Nonempty M] (κ : Cardinal.{z}) : Prop :=
  ∀ (A : Set M) (f : A → M), IsPartialElementary L A f →
    lift.{z} (#A) < lift.{w} κ → ∃ e : M ≃[L] M, ∀ a : A, e a = f a

namespace Ambient
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}

lemma smallSub {α : Type i} {S T : Set α} (h : S ⊆ T) (ht : Below κ T) : Below κ S :=
  (lift_le.mpr (mk_le_mk_of_subset h)).trans_lt ht

lemma extendLeft {R : Set (M × N)} (h : Good L R) (hs : IsSaturated L N κ)
    (hr : Below κ R) (A : Set M) (ha : Below κ A) :
    ∃ S : Set (M × N), Good L S ∧ R ⊆ S ∧ Below κ S ∧ ∀ x ∈ A, ∃ y, (x,y) ∈ S := by
  classical
  let I := (#A).ord.ToType
  obtain ⟨e⟩ : Nonempty (I ≃ A) := Cardinal.eq.mp (by simp [I])
  have hi : Below κ I := by unfold Below at *; simpa [I] using ha
  have step (j : I) (q : ∀ k : I, k < j → M × N) : ∃ y : N,
      let T := R ∪ range (fun k : Iio j => q k k.property)
      Good L T → Good L (insert ((e j).val,y) T) := by
    let T := R ∪ range (fun k : Iio j => q k k.property)
    by_cases g : Good L T
    · have hb : Below κ ↥(Iio j) := (lift_le.mpr (mk_set_le _)).trans_lt hi
      obtain ⟨y,hy⟩ := g.add hs (hr.union hs.1 (hb.rng _)) (e j).val
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary _,fun a => (g a).elim⟩
  choose F hF using step
  let G := fun j q => ((e j).val,F j q)
  let p := wellFounded_lt.fix (C := fun _ : I => M × N) G
  have eq (j : I) : p j = G j (fun k _ => p k) := wellFounded_lt.fix_eq G j
  have hg (j : I) : Good L (insert (p j) (R ∪ p '' Iio j)) := by
    refine wellFounded_lt.induction (C := fun j => Good L (insert (p j) (R ∪ p '' Iio j))) j ?_
    intro j ih
    have a := hF j (fun k _ => p k)
    dsimp only at a
    rw [eq j, image_eq_range]
    apply a
    rw [← image_eq_range]
    exact h.limit p _ (fun k hk => ih k hk)
  refine ⟨R ∪ p '' univ,h.limit p _ (fun j _ => hg j),subset_union_left,
    hr.union hs.1 (by simpa using hi.rng p),?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  refine ⟨(p j).2,.inr ⟨j,trivial,Prod.ext ?_ rfl⟩⟩
  rw [eq]
  exact congrArg Subtype.val hj

end Ambient
open Ambient

theorem embedSmallOver {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}
    (hs : IsSaturated L N κ) (hm : lift.{t} (#M) < lift.{w} κ)
    (A : Set M) (f : A → N) (hf : IsPartialElementary L A f) :
    ∃ e : M ↪ₑ[L] N, ∀ a : A, e a = f a := by
  have small (B : Set M) : Below κ B := (lift_le.mpr (mk_set_le _)).trans_lt hm
  obtain ⟨S,hS,sub,_,cov⟩ := extendLeft (graph_good hf) hs ((small A).rng _) univ (small _)
  choose g hg using fun x => cov x trivial
  exact ⟨⟨g,fun {_} φ a => (hS a (g ∘ a) (fun j => hg _) φ).symm⟩,
    fun a => (hS.eq (hg a.val) (sub (show (a.val,f a) ∈ graph f from ⟨a,rfl⟩))).mp rfl⟩

theorem transportTuple {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{z}} (hk : ℵ₀ ≤ κ) (hom : IsStronglyHomogeneous L M κ)
    (A : Set M) (ha : lift.{z} (#A) < lift.{w} κ)
    {n : ℕ} (a b : Fin n → M) (hab : (namedTheory L A).typeOf a = (namedTheory L A).typeOf b) :
    ∃ e : M ≃[L] M, (∀ x : A, e x = x.val) ∧ ∀ i, e (a i) = b i := by
  let x := Sum.elim (Subtype.val : A → M) a
  let y := Sum.elim (Subtype.val : A → M) b
  have test (φ : L.Formula (A ⊕ Fin n)) : φ.Realize x ↔ φ.Realize y := by
    let ψ : L[[A]].Formula (Fin n) := BoundedFormula.constantsVarsEquiv.symm φ
    have h : ψ.Realize a ↔ ψ.Realize b := by
      rw [← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),
        ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),hab]
    have g := (namesToVariables (L := L) a default ψ).trans (h.trans (namesToVariables (L := L) b default ψ).symm)
    simpa only [ψ,Equiv.apply_symm_apply] using! g
  have hsmall : Below κ (A ⊕ Fin n) := by
    unfold Below
    rw [mk_sum,lift_add]
    simp only [lift_lift]
    apply add_lt_of_lt (by simpa using lift_le.{w}.mpr hk) ha
    have h : ℵ₀ ≤ lift.{w} κ := by simpa using lift_le.{w}.mpr hk
    simpa using (natCast_lt_aleph0 (n := n)).trans_le h
  choose r hr using fun u : range x => u.property
  have hf : IsPartialElementary L (range x) (y ∘ r) := by
    intro m c φ
    have h := test (φ.relabel (r ∘ c))
    rw [Formula.realize_relabel,Formula.realize_relabel,
      show x ∘ (r ∘ c) = fun j => (c j).val from funext fun j => hr _] at h
    exact h
  obtain ⟨e,he⟩ := hom _ _ hf (hsmall.rng x)
  have mov (i) : e (x i) = y i := by
    let u : range x := ⟨x i,i,rfl⟩
    refine (he u).trans ?_
    have h := test ((Term.var (r u)).equal (Term.var i))
    simpa using h.mp (by simpa using hr u)
  exact ⟨e,fun i => mov (.inl i),fun i => mov (.inr i)⟩

namespace Ambient
open Saturation (Node Obj Rich unionCone)
variable {L : Language.{u,v}} {I : Type z} [LinearOrder I]

lemma richOfSat {X Y : Type w} [L.Structure X] [L.Structure Y] [Nonempty Y]
    (e : X ↪ₑ[L] Y) {μ : Cardinal.{w}} (hs : IsSaturated L Y μ) (hx : #X < μ) :
    Rich e := by
  intro P SP np f a
  let R := range (fun x : X => (f (e x),e x))
  have g : Good L R := by
    intro n c d h φ
    have eq : c = f ∘ d := by
      funext j
      obtain ⟨x,hx⟩ := h j
      exact (congrArg Prod.fst hx).symm.trans (congrArg f (congrArg Prod.snd hx))
    rw [eq,f.map_formula]
  obtain ⟨y,hy⟩ := g.add hs (Below.rng (κ := μ) (by simpa [Below] using hx : Below μ X) _) (a 0)
  refine ⟨fun _ => y, fun α x φ => (hy.all _ _ ?_ φ).mp⟩
  rintro (j|j)
  · exact mem_insert_of_mem _ ⟨x j,rfl⟩
  · rw [Subsingleton.elim j 0]
    exact mem_insert _ _

/-- Every incoming image lies in one set smaller than the degree of saturation. -/
def Large (j : I) (D : ∀ i, i < j → Node.{u,v,w,z} L I) (Y : Node.{u,v,w,z} L I) : Prop :=
  ∃ (μ : Cardinal.{w}) (B : Set Y.obj), IsSaturated L Y.obj μ ∧ Below μ B ∧
    ∀ i (h : i < j) (e : (D i h).obj ↪ₑ[L] Y.obj),
      Y.incoming i (D i h).obj = some e → ∀ x, e x ∈ B

variable {M : Type t} [L.Structure M]

lemma nextLarge (base : Obj.{u,v,max u v w z} L) (emb : M ↪ₑ[L] base)
    (j : I) (D : ∀ i, i < j → Node.{u,v,max u v w z,z} L I)
    (ih : ∀ i (h : i < j), Saturation.Good L M i (fun k hk => D k (hk.trans h)) (D i h)) :
    ∃ Y, Saturation.Good L M j D Y ∧ Large j D Y := by
  classical
  by_cases hn : Nonempty (Iio j)
  · let X := fun i : Iio j => (D i.val i.property).obj
    choose g hg _ ht using fun i h => (ih i h).2
    let f : ∀ i k : Iio j, i < k → X i ↪ₑ[L] X k :=
      fun i k h => g k.val k.property i.val h
    obtain ⟨U,c,hc,_⟩ := unionCone X f
      (fun i k l h h' => ht l.val l.property i.val k.val h h' _ (hg k.val k.property i.val h))
    let μ := Order.succ (max (#U) ℵ₀)
    have hu : #U < μ := lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
    obtain ⟨N,S,ne,⟨r⟩,hs⟩ := saturatedExtension L U μ
      (le_trans (le_max_right _ _) (Order.lt_succ _).le)
    let B := Theory.ModelType.of (∅ : L.Theory) N
    let a (i : I) (h : i < j) : (D i h).obj ↪ₑ[L] B := r.comp (c ⟨i,h⟩)
    let Y : Node L I := ⟨B, fun i T =>
      if h : i < j then
        if q : (D i h).obj = T then some (q ▸ a i h) else none
      else none⟩
    have ha (i) (h : i < j) : Y.incoming i (D i h).obj = some (a i h) := by simp [Y,h]
    obtain ⟨i,hi⟩ := Classical.choice hn
    obtain ⟨m⟩ := (ih i hi).1
    refine ⟨Y, ⟨⟨(a i hi).comp m⟩, a, ha, ?_, ?_⟩, μ, range r, hs,
      Below.rng (by simpa [Below] using hu : Below μ U) _, ?_⟩
    · intro k hk
      exact richOfSat _ hs ((mk_le_of_injective (c ⟨k,hk⟩).injective).trans_lt hu)
    · intro i k h hk d hd x
      have eq := Option.some.inj ((hg k hk i h).symm.trans hd)
      subst d
      exact congrArg r (hc ⟨i,h.trans hk⟩ ⟨k,hk⟩ h x)
    · intro k hk d hd x
      rw [← Option.some.inj ((ha k hk).symm.trans hd)]
      exact ⟨_,rfl⟩
  · obtain ⟨N,S,ne,⟨r⟩,hs⟩ := saturatedExtension L base (ℵ₀ : Cardinal.{max u v w z}) le_rfl
    let B := Theory.ModelType.of (∅ : L.Theory) N
    have no (i : I) (h : i < j) : False := hn ⟨⟨i,h⟩⟩
    refine ⟨⟨B,fun _ _ => none⟩, ⟨⟨r.comp emb⟩, fun i h => (no i h).elim,
      fun i h => (no i h).elim, fun i h => (no i h).elim, fun i _ h hk => (no i (h.trans hk)).elim⟩,
      _, ∅, hs, ?_, fun i h => (no i h).elim⟩
    simp [Below,aleph0_pos]

lemma largeTower [WellFoundedLT I] (base : Obj.{u,v,max u v w z} L) (emb : M ↪ₑ[L] base) :
    ∃ D : I → Node.{u,v,max u v w z,z} L I, ∀ j,
      Saturation.Good L M j (fun i _ => D i) (D j) ∧ Large j (fun i _ => D i) (D j) := by
  classical
  let A := Node.{u,v,max u v w z,z} L I
  let P := fun j (d : ∀ i : I, i < j → A) Y => Saturation.Good L M j d Y ∧ Large j d Y
  let step (j : I) (d : ∀ i, i < j → A) : A :=
    if h : ∃ Y, P j d Y then h.choose else ⟨base,fun _ _ => none⟩
  let D := wellFounded_lt.fix (C := fun _ : I => A) step
  refine ⟨D, ?_⟩
  intro j
  refine wellFounded_lt.induction (C := fun j => P j (fun i _ => D i) (D j)) j ?_
  intro j ih
  have h : ∃ Y, P j (fun i _ => D i) Y :=
    nextLarge.{u,v,w,z,t} base emb j _ (fun i hi => (ih i hi).1)
  rw [show D j = step j (fun i _ => D i) from wellFounded_lt.fix_eq step j]
  unfold step
  rw [dite_eq_left h]
  exact h.choose_spec

section Graphs
variable {N Y : Type w} [L.Structure N] [Nonempty N] [L.Structure Y] [Nonempty Y]

def Inside (R : Set (N × N)) (B : Set N) : Prop := ∀ p ∈ R, p.1 ∈ B ∧ p.2 ∈ B
def FullOn (R : Set (N × N)) (B : Set N) : Prop :=
  ∀ x ∈ B, (∃ y, (x,y) ∈ R) ∧ (∃ y, (y,x) ∈ R)

omit [Nonempty N] in
lemma coverStage (e : Y ↪ₑ[L] N) {μ : Cardinal.{w}} (hs : IsSaturated L Y μ)
    (B : Set Y) (hb : Below μ B) {R : Set (N × N)} (g : Good L R)
    (hr : Inside R (e '' B)) :
    ∃ S, Good L S ∧ R ⊆ S ∧ Inside S (range e) ∧ FullOn S (e '' B) := by
  let T := {p : Y × Y | (e p.1,e p.2) ∈ R}
  have gt : Good L T := by
    intro n a b hab φ
    exact (e.map_formula φ a).symm.trans
      ((g (e ∘ a) (e ∘ b) hab φ).trans (e.map_formula φ b))
  have small : Below μ T := by
    have fst (p : T) : p.val.1 ∈ B := by
      obtain ⟨x,hx,h⟩ := (hr _ p.property).1
      exact e.injective h ▸ hx
    let q : T → B := fun p => ⟨p.val.1,fst p⟩
    have inj : Function.Injective q := by
      intro p r he
      have h : p.val.1 = r.val.1 := congrArg Subtype.val he
      exact Subtype.ext (Prod.ext h ((gt.eq p.property r.property).mp h))
    exact (lift_le.mpr (mk_le_of_injective inj)).trans_lt hb
  obtain ⟨U,gu,tu,bu,cu⟩ := extendLeft gt hs small B hb
  have flipSmall : Below μ ↥(Prod.swap ⁻¹' U) := by
    apply smallSub _ (bu.image Prod.swap)
    exact fun p hp => ⟨p.swap,hp,rfl⟩
  obtain ⟨V,gv,uv,_,cv⟩ := extendLeft gu.flip hs flipSmall B hb
  let S := (fun p : Y × Y => (e p.2,e p.1)) '' V
  have push {a b : Y} (h : (a,b) ∈ U) : (e a,e b) ∈ S := ⟨(b,a),uv h,rfl⟩
  refine ⟨S,?_,?_,?_,?_⟩
  · intro n a b hab φ
    choose p hp he using hab
    have ea : e ∘ (fun j => (p j).2) = a := funext fun j => congrArg Prod.fst (he j)
    have eb : e ∘ (fun j => (p j).1) = b := funext fun j => congrArg Prod.snd (he j)
    rw [← ea,← eb,e.map_formula,e.map_formula]
    exact (gv _ _ hp φ).symm
  · rintro ⟨a,b⟩ h
    obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := hr _ h
    change e x = a at hx
    change e y = b at hy
    subst a b
    exact push (tu h)
  · rintro _ ⟨p,_,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := cu x hx
    obtain ⟨b,hb⟩ := cv x hx
    exact ⟨⟨_,push ha⟩,⟨e b,(x,b),hb,rfl⟩⟩

def collect (R : Set (N × N)) (s : I → Set (N × N)) (D : Set I) :=
  {p | p ∈ R ∨ ∃ i, ∃ _ : i ∈ D, p ∈ s i}

omit [Nonempty N] in
lemma collectGood {R : Set (N × N)} (h : Good L R) (s : I → Set (N × N)) (D : Set I)
    (hs : ∀ i ∈ D, Good L (s i) ∧ collect R s (Iio i) ⊆ s i) :
    Good L (collect R s D) := by
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simpa [collect] using h
  have : Nonempty D := hd.to_subtype
  intro n a b hab φ
  have ex (j) : ∃ i : D, (a j,b j) ∈ s i := by
    rcases hab j with h|⟨i,hi,h⟩
    · obtain ⟨i,hi⟩ := hd
      exact ⟨⟨i,hi⟩,(hs i hi).2 (.inl h)⟩
    · exact ⟨⟨i,hi⟩,h⟩
  choose k hk using ex
  obtain ⟨m,hm⟩ := (directed_id : Directed (· ≤ ·) (id : D → D)).finite_le k
  apply (hs m m.property).1 a b _ φ
  intro j
  rcases (show (k j).val ≤ m.val from hm j).eq_or_lt with he|he
  · rw [← he]
    exact hk j
  · exact (hs m m.property).2 (.inr ⟨_,he,hk j⟩)

omit [Nonempty N] in
/-- Recursion over the tail on which the seed graph is already available. -/
lemma fill [WellFoundedLT I] (R : Set (N × N)) (h : Good L R)
    (P B : I → Set N) (seed : ∀ j, Inside R (B j))
    (inc : ∀ i j, i < j → P i ⊆ B j) (cov : ∀ x, ∃ j, x ∈ B j)
    (extend : ∀ j T, Good L T → Inside T (B j) →
      ∃ S, Good L S ∧ T ⊆ S ∧ Inside S (P j) ∧ FullOn S (B j)) :
    ∃ S, Good L S ∧ R ⊆ S ∧ FullOn S univ := by
  classical
  let Q := fun j T S => Good L S ∧ T ⊆ S ∧ Inside S (P j) ∧ FullOn S (B j)
  let F (j : I) (d : ∀ i, i < j → Set (N × N)) :=
    let T := {p | p ∈ R ∨ ∃ i, ∃ hi : i < j, p ∈ d i hi}
    if a : ∃ S, Q j T S then a.choose else R
  let s := wellFounded_lt.fix (C := fun _ : I => Set (N × N)) F
  have hs (j) : Q j (collect R s (Iio j)) (s j) := by
    refine wellFounded_lt.induction (C := fun j => Q j (collect R s (Iio j)) (s j)) j ?_
    intro j ih
    have g := collectGood h s (Iio j) (fun i hi => ⟨(ih i hi).1,(ih i hi).2.1⟩)
    have a : ∃ S, Q j (collect R s (Iio j)) S := by
      apply extend j _ g
      rintro p (hp|⟨i,hi,hp⟩)
      · exact seed j p hp
      obtain ⟨hx,hy⟩ := (ih i hi).2.2.1 p hp
      exact ⟨inc i j hi hx,inc i j hi hy⟩
    rw [show s j = F j (fun i _ => s i) from wellFounded_lt.fix_eq F j]
    unfold F
    dsimp only
    split
    · next b => exact b.choose_spec
    · next b => exact (b a).elim
  refine ⟨collect R s univ,collectGood h s _ (fun j _ => ⟨(hs j).1,(hs j).2.1⟩),
    fun _ hp => .inl hp, ?_⟩
  intro x _
  obtain ⟨j,hj⟩ := cov x
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (hs j).2.2.2 x hj
  exact ⟨⟨a,.inr ⟨j,trivial,ha⟩⟩,⟨b,.inr ⟨j,trivial,hb⟩⟩⟩

lemma toAuto {A : Set N} {f : A → N} {S : Set (N × N)} (g : Good L S)
    (sub : graph f ⊆ S) (full : FullOn S univ) :
    ∃ e : N ≃[L] N, ∀ a : A, e a = f a := by
  choose p hp using fun x => (full x trivial).1
  let e : N ↪ₑ[L] N := ⟨p,fun {_} φ a => (g a (p ∘ a) (fun i => hp _) φ).symm⟩
  have sur : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := (full y trivial).2
    exact ⟨x,(g.eq (hp x) hx).mp rfl⟩
  refine ⟨⟨_root_.Equiv.ofBijective p ⟨e.injective,sur⟩,
    fun {_} => e.toEmbedding.map_fun,fun {_} => e.toEmbedding.map_rel⟩,?_⟩
  intro a
  exact (g.eq (hp a.val) (sub (show (a.val,f a) ∈ graph f from ⟨a,rfl⟩))).mp rfl

end Graphs

lemma homogeneousLimit [WellFoundedLT I] {κ : Cardinal.{z}} (hc : κ ≤ Order.cof I)
    (later : ∀ i : I, ∃ j, i < j)
    (D : I → Node.{u,v,w,z} L I)
    (large : ∀ j, Large j (fun i _ => D i) (D j))
    {N : Type w} [L.Structure N] [Nonempty N]
    (f : ∀ i, (D i).obj ↪ₑ[L] N)
    (cov : ∀ x : N, ∃ i a, f i a = x)
    (comm : ∀ i j, i < j → ∃ e : (D i).obj ↪ₑ[L] (D j).obj,
      (D j).incoming i (D i).obj = some e ∧ ∀ a, f j (e a) = f i a) :
    IsStronglyHomogeneous L N κ := by
  choose μ B hs hb he using large
  let P (i : I) := range (f i)
  let C (i : I) := f i '' B i
  have inc (i j : I) (h : i < j) : P i ⊆ C j := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨e,eq,ha⟩ := comm i j h
    exact ⟨e a,he j i h e eq a,ha a⟩
  intro A r hr ha
  choose k x hx using cov
  obtain ⟨l,hl⟩ := Saturation.strictBound hc ha (fun a : A => max (k a.val) (k (r a)))
  have seed (j : Ici l) : Inside (graph r) (C j) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨h1,h2⟩ := max_lt_iff.mp ((hl a).trans_le j.property)
    exact ⟨inc _ _ h1 ⟨_,hx _⟩,inc _ _ h2 ⟨_,hx _⟩⟩
  have cover (y : N) : ∃ j : Ici l, y ∈ C j := by
    obtain ⟨j,hj⟩ := later (max l (k y))
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hj
    exact ⟨⟨j,h1.le⟩,inc _ _ h2 ⟨_,hx _⟩⟩
  obtain ⟨S,g,sub,full⟩ := fill _ (graph_good hr) (fun j : Ici l => P j)
    (fun j => C j) seed (fun i j h => inc i j h) cover
    (fun j _ hg hin => coverStage (f j) (hs j) (B j) (hb j) hg hin)
  exact toAuto g sub full

end Ambient

theorem ambientExtension (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{z}) (hk : ℵ₀ ≤ κ) :
    ∃ (N : Type (max u v w z)) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M ↪ₑ[L] N) ∧ IsSaturated L N κ ∧ IsStronglyHomogeneous L N κ := by
  let I := (Order.succ κ).ord.ToType
  have hc : κ ≤ Order.cof I := by
    unfold I
    rw [Ordinal.cof_toType, (isRegular_succ hk).cof_ord]
    exact (Order.lt_succ κ).le
  have later (i : I) : ∃ j : I, i < j := by
    obtain ⟨j,hj⟩ := Saturation.strictBound hc (A := Unit)
      (by simpa using one_lt_aleph0.trans_le hk) (fun _ => i)
    exact ⟨j,hj ()⟩
  obtain ⟨i₀,_⟩ := Saturation.strictBound hc (A := Empty)
    (by simpa using aleph0_pos.trans_le hk) (fun a => a.elim)
  have : Nonempty I := ⟨i₀⟩
  let l : M ≃ ULift.{max u v z} M := Equiv.ulift.symm
  let := l.inducedStructure (L := L)
  let base := Theory.ModelType.of (∅ : L.Theory) (ULift.{max u v z} M)
  let emb : M ↪ₑ[L] base := (l.inducedStructureEquiv (L := L)).toElementaryEmbedding
  obtain ⟨D,hD⟩ := largeTower.{u,v,w,z,w} (I := I) base emb
  obtain ⟨g,hg,hr,tr⟩ := Saturation.arrows D (fun j => (hD j).1)
  obtain ⟨N,f,hf,cover⟩ := Saturation.unionCone (fun i => (D i).obj) g tr
  obtain ⟨m⟩ := (hD i₀).1.1
  refine ⟨N,inferInstance,inferInstance,⟨(f i₀).comp m⟩,⟨hk,?_⟩,
    homogeneousLimit hc later D (fun j => (hD j).2) f cover
      (fun i j h => ⟨g i j h,hg i j h,hf i j h⟩)⟩
  intro A ha p
  choose s a ha' using fun b : A => cover b.val
  obtain ⟨i,hi⟩ := Saturation.strictBound hc ha s
  obtain ⟨j,hij⟩ := later i
  apply Saturation.realizeAt.{u,v,max w z} (g i j hij) (hr i j hij) (f j) A
    (fun b => g (s b) i (hi b) (a b)) _ p
  intro b
  exact (hf i j hij _).trans ((hf (s b) i (hi b) _).trans (ha' b))

/-- Simultaneous use of the two extension results. Each small model has its
own specified parameter map to the base, so agreements persist in the union. -/
theorem commonAmbientOver {L : Language.{u,v}} {T : L.Theory}
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    {κ : Cardinal.{z}} (hk : ℵ₀ ≤ κ) {ι : Type i}
    (X : ι → Theory.ModelType.{u,v,t} T)
    (small : ∀ j, lift.{z} (#(X j)) < lift.{t} κ)
    (A : ∀ j, Set (X j)) (p : ∀ j, A j → M)
    (agree : ∀ j, IsPartialElementary L (A j) (p j)) :
    ∃ (N : Type (max u v w z)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (f : ∀ j, X j ↪ₑ[L] N),
      N ⊨ T ∧ IsSaturated L N κ ∧ IsStronglyHomogeneous L N κ ∧
      ∀ j (a : A j), f j a = e (p j a) := by
  obtain ⟨N,S,ne,⟨e⟩,hs,hh⟩ := ambientExtension L M κ hk
  have hp (j) : IsPartialElementary L (A j) (e ∘ p j) := by
    intro n a φ
    exact (agree j n a φ).trans (e.map_formula φ (p j ∘ a)).symm
  choose f hf using fun j => embedSmallOver hs (small j) (A j) _ (hp j)
  exact ⟨N,S,ne,e,f,(e.theory_model_iff T).mp inferInstance,hs,hh,hf⟩

end JointFoundations.FND03
