import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRetractions
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSmash

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
variable {n : PointedArity.{u+1}} (X : Listing n)

def support (j : Fin X.count) : Set (Fin n.size) := {i | X.route i = some j}

/-- A tuple of partial quotients from the product of all atoms.
An active empty block is the constant unit. -/
def quotient (s : Set (Fin X.count)) : atoms n ⟶ X where
  run t := {j | j ∈ s ∧ support X j ⊆ t}
  meet a b := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,Set.subset_inter_iff]
    tauto
  equivariant i a := by
    ext j
    change (j ∈ s ∧ support X j ⊆ mask (some i) a) ↔
      (j ∈ s ∧ support X j ⊆ a) ∧ some j ≠ X.route i
    constructor
    · rintro ⟨l,k⟩
      exact ⟨⟨l,fun t h => (k h).1⟩, fun h => (k (show i ∈ support X j from h.symm)).2 rfl⟩
    · rintro ⟨⟨l,k⟩,d⟩
      exact ⟨l,fun t ht => ⟨k ht,fun e => d (by cases Option.some.inj e; exact Eq.symm ht)⟩⟩

lemma quotient_top (s : Set (Fin X.count)) : (quotient X s).run Set.univ = s := by
  ext; simp [quotient]

lemma quotient_unique (f : atoms n ⟶ X) :
    quotient X (f.run Set.univ) = f := by
  let g := quotient X (f.run Set.univ)
  have full : g.run Set.univ = f.run Set.univ := quotient_top _ _
  have step (t : Set (Fin n.size)) (h : g.run t = f.run t) (i : Fin n.size) :
      g.run (t \ {i}) = f.run (t \ {i}) := by
    have e : t \ {i} = mask ((atoms n).route i) t := by
      ext; simp [atoms,mask]
    rw [e,g.equivariant,f.equivariant,h]
  apply Operation.ext
  funext t
  change g.run t = f.run t
  suffices ∀ a : Set (Fin n.size), g.run aᶜ = f.run aᶜ by simpa using this tᶜ
  intro a
  induction a, Set.toFinite a using Set.Finite.induction_on with
  | empty => simpa using full
  | @insert i a _ _ ih =>
    have e : (insert i a)ᶜ = aᶜ \ {i} := by ext; simp; tauto
    rw [e]; exact step _ ih i

def operationEquiv : (atoms n ⟶ X) ≃ Set (Fin X.count) where
  toFun f := f.run Set.univ
  invFun := quotient X
  left_inv := quotient_unique X
  right_inv := quotient_top X

lemma quotient_comp {Y : Listing n} (s : Set (Fin X.count)) (f : X ⟶ Y) :
    quotient X s ≫ f = quotient Y (f.run s) := by
  apply (operationEquiv Y).injective
  change f.run ((quotient X s).run Set.univ) = (quotient Y (f.run s)).run Set.univ
  rw [quotient_top,quotient_top]

def cut (n : PointedArity.{u+1}) (a : Set (Fin n.size)) : atoms n ⟶ atoms n :=
  quotient (atoms n) a

lemma cut_run (a b : Set (Fin n.size)) : (cut n a).run b = a ∩ b := by
  ext i
  change (i ∈ a ∧ support (atoms n) i ⊆ b) ↔ i ∈ a ∩ b
  have e : support (atoms n) i = {i} := by ext; simp [support,atoms]
  rw [e,Set.singleton_subset_iff]
  rfl

lemma cut_comp (n : PointedArity.{u+1}) (a b : Set (Fin n.size)) :
    cut n a ≫ cut n b = cut n (a ∩ b) := by
  erw [cut,quotient_comp,cut_run,Set.inter_comm]
  rfl

lemma cut_id (n : PointedArity.{u+1}) : cut n Set.univ = 𝟙 _ :=
  quotient_unique (atoms n) (𝟙 _)

lemma cut_quotient (a : Set (Fin n.size)) (s : Set (Fin X.count)) :
    cut n a ≫ quotient X s = quotient X {j | j ∈ s ∧ support X j ⊆ a} :=
  quotient_comp (atoms n) a (quotient X s)

/-- If the output needs all variables, deleting any variable collapses
that output. This includes the two coordinate axes in the binary case. -/
lemma cut_fold (n : PointedArity.{u+1}) (a : Set (Fin n.size)) (h : a ≠ Set.univ) :
    let Y := single (n := n) (fun _ => some 0)
    cut n a ≫ quotient Y Set.univ = zero _ _ := by
  intro Y
  rw [cut_quotient]
  have k : {j : Fin Y.count | j ∈ (Set.univ : Set (Fin Y.count)) ∧ support Y j ⊆ a} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro j ⟨_,l⟩
    apply h
    apply Set.eq_univ_of_forall
    intro i
    apply l
    exact congrArg some (Subsingleton.elim _ _ : (0 : Fin 1) = j)
  rw [k]
  apply Operation.ext
  funext t
  ext j
  simp [quotient,zero]

abbrev atom (i : Fin n.size) : Listing n := ⟨1,fun j => if j = i then some 0 else none⟩

lemma atom_support (i : Fin n.size) (j : Fin (atom (n := n) i).count) :
    support (atom (n := n) i) j = {i} := by
  have e : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  ext t
  by_cases h : t = i <;> simp [support,atom,h]

def project (i : Fin n.size) : atoms n ⟶ atom (n := n) i :=
  quotient _ Set.univ

def axis (i : Fin n.size) : atom (n := n) i ⟶ atoms n where
  run t := {j | j = i ∧ (0 : Fin 1) ∈ t}
  meet a b := by ext; simp; tauto
  equivariant j t := by
    ext k
    change (k = i ∧ (0 : Fin 1) ∈ mask (if j = i then some 0 else none) t) ↔
      (k = i ∧ (0 : Fin 1) ∈ t) ∧ some k ≠ some j
    by_cases h : k = i
    · subst k
      by_cases d : j = i
      · subst j; simp [mask]
      · simp [mask,d,Ne.symm d]
    · simp [h]

lemma project_run (i : Fin n.size) (a : Set (Fin n.size)) (j : Fin 1) :
    j ∈ (project (n := n) i).run a ↔ i ∈ a := by
  change (j ∈ Set.univ ∧ support (atom (n := n) i) j ⊆ a) ↔ _
  rw [atom_support, Set.singleton_subset_iff]
  simp

lemma axis_project (i : Fin n.size) : axis (n := n) i ≫ project i = 𝟙 _ := by
  apply Operation.ext
  funext t
  ext j
  have e : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  exact (project_run (n := n) i _ 0).trans (and_iff_right rfl)

lemma project_axis (i : Fin n.size) : project (n := n) i ≫ axis i = cut n {i} := by
  rw [project,quotient_comp]
  have e : (axis (n := n) i).run Set.univ = {i} := by ext; simp [axis]
  rw [e]; rfl

lemma axis_zero (i j : Fin n.size) (h : i ≠ j) :
    axis (n := n) i ≫ project j = zero _ _ := by
  apply Operation.ext
  funext t
  ext k
  exact (project_run (n := n) j _ k).trans
    ⟨fun g => (h g.1.symm).elim,fun g => False.elim g⟩

variable {X Y Z : Listing n}

lemma run_mono (f : X ⟶ Y) : Monotone f.run := by
  intro a b h
  have e := f.meet a b
  rw [Set.inter_eq_self_of_subset_left h] at e
  exact fun _ k => (show _ ∈ f.run a ∩ f.run b from e ▸ k).2

lemma run_empty (f : X ⟶ Y) (h : f.run Set.univ = ∅) : f = zero X Y := by
  apply Operation.ext
  funext t
  exact Set.eq_empty_of_subset_empty ((run_mono f (Set.subset_univ t)).trans h.le)

lemma to_nil (f : X ⟶ nil n) : f = zero X _ := by
  apply run_empty
  exact Set.eq_empty_of_forall_notMem fun i => Fin.elim0 i

lemma comp_zero (f : X ⟶ Y) : f ≫ zero Y Z = zero X Z := Operation.ext rfl

abbrev two : PointedArity.{u+1} := ⟨2⟩
abbrev total : Listing two.{u} := single (fun _ => some 0)
abbrev prod := atoms two.{u}
abbrev collapse : prod.{u} ⟶ total := quotient _ Set.univ

lemma collapse_run (s : Set (Fin 2)) (j : Fin 1) :
    j ∈ (collapse.{u}).run s ↔ s = Set.univ := by
  change (j ∈ Set.univ ∧ support total.{u} j ⊆ s) ↔ _
  have e : support total.{u} j = Set.univ :=
    Set.eq_univ_of_forall fun _ => congrArg some (Subsingleton.elim _ _ : (0 : Fin 1) = j)
  rw [e,Set.univ_subset_iff]
  simp

variable {A : Listing two.{u}}

lemma collapsed_iff (f : A ⟶ prod) :
    f ≫ collapse = zero A total ↔ f.run Set.univ ≠ Set.univ := by
  constructor
  · intro h e
    have k : (0 : Fin 1) ∈ (f ≫ collapse).run Set.univ := (collapse_run _ _).mpr e
    rw [h] at k
    exact k
  · intro h
    exact run_empty _ (Set.eq_empty_of_forall_notMem fun j a => h ((collapse_run _ j).mp a))

lemma through_axis (f : A ⟶ prod) (i : Fin 2) :
    (∃! g : A ⟶ atom i, g ≫ axis i = f) ↔ f.run Set.univ ⊆ {i} := by
  constructor
  · rintro ⟨g,rfl,_⟩ j hj
    exact hj.1
  · intro h
    refine ⟨f ≫ project i, ?_, ?_⟩
    · dsimp only
      rw [Category.assoc, project_axis]
      apply Operation.ext
      funext t
      exact (cut_run _ _).trans (Set.inter_eq_self_of_subset_right
        ((run_mono f (Set.subset_univ t)).trans h))
    · intro g e
      rw [← e, Category.assoc, axis_project, Category.comp_id]

lemma boundary (f : A ⟶ prod) :
    f ≫ collapse = zero A total ↔
      ∃ i : Fin 2, ∃! g : A ⟶ atom i, g ≫ axis i = f := by
  rw [collapsed_iff]
  simp only [through_axis]
  constructor
  · intro h
    by_cases a : 0 ∈ f.run Set.univ
    · refine ⟨0, ?_⟩
      intro j hj
      fin_cases j
      · exact rfl
      · exact (h (Set.eq_univ_of_forall fun k => by fin_cases k <;> assumption)).elim
    · refine ⟨1, ?_⟩
      intro j hj
      fin_cases j
      · exact (a hj).elim
      · exact rfl
  · rintro ⟨i,h⟩ e
    rw [e] at h
    fin_cases i
    · exact (by decide : (1 : Fin 2) ≠ 0) (h (Set.mem_univ 1))
    · exact (by decide : (0 : Fin 2) ≠ 1) (h (Set.mem_univ 0))


lemma both_axes (f : A ⟶ prod)
    (h : f.run Set.univ ⊆ {0}) (k : f.run Set.univ ⊆ {1}) : f = zero _ _ :=
  run_empty _ (Set.eq_empty_of_forall_notMem fun j hj =>
    (by decide : (0 : Fin 2) ≠ 1) ((show j = 0 from h hj).symm.trans (k hj)))

lemma only_total (f : A ⟶ total)
    (h : A = nil two ∨ (∃ i : Fin 2, A = atom i) ∨ A = prod) :
    f = zero _ _ ∨ ∃ e : A = prod, f = eqToHom e ≫ collapse := by
  rcases h with h|⟨i,h⟩|h
  · subst A
    left
    apply Operation.ext
    funext s
    have e := f.equivariant 0 s
    rw [show (nil two).route 0 = none from rfl,mask_none] at e
    refine e.trans ?_
    ext j
    change Fin 1 at j
    rw [Subsingleton.elim j 0]
    exact iff_of_false (fun h => h.2 rfl) (fun h => h)
  · subst A
    left
    apply Operation.ext
    funext s
    obtain ⟨j,hj⟩ : ∃ j : Fin 2, j ≠ i := by fin_cases i <;> decide
    have e := f.equivariant j s
    rw [show (atom (n := two.{u}) i).route j = none by simp [atom,hj],mask_none] at e
    refine e.trans ?_
    ext l
    change Fin 1 at l
    rw [Subsingleton.elim l 0]
    exact iff_of_false (fun h => h.2 rfl) (fun h => h)
  · subst A
    by_cases d : (0 : Fin 1) ∈ f.run Set.univ
    · right
      refine ⟨rfl, ?_⟩
      rw [eqToHom_refl, Category.id_comp]
      have e : f.run Set.univ = Set.univ := Set.eq_univ_of_forall fun j =>
        by change Fin 1 at j; rw [Subsingleton.elim j 0]; exact d
      exact (quotient_unique _ f).symm.trans (congrArg (quotient _) e)
    · left
      apply run_empty
      exact Set.eq_empty_of_forall_notMem fun j => by change Fin 1 at j; rw [Subsingleton.elim j 0]; exact d

lemma only_live (f : A ⟶ prod)
    (h : A = nil two ∨ (∃ i : Fin 2, A = atom i) ∨ A = prod)
    (k : f ≫ collapse ≠ zero _ _) : ∃ e : A = prod, f = eqToHom e := by
  obtain ⟨e,_⟩ := (only_total (f ≫ collapse) h).resolve_left k
  subst A
  have a := not_not.mp (mt (collapsed_iff f).mpr k)
  exact ⟨rfl,(quotient_unique _ f).symm.trans ((congrArg (quotient _) a).trans (cut_id two))⟩

open Limits
set_option backward.isDefEq.respectTransparency false
abbrev B := (Basic.{u} 2 : SSet)
variable {m l : SimplexCategoryᵒᵖ}
abbrev seqB (x : B.{u}.obj m) : ComposableArrows (Listing two.{u+1}) m.unop.len := x.val
abbrev lastB (x : B.{u}.obj m) := (seqB x).obj (Fin.last _)

lemma last_basic (x : B.{u}.obj m) :
    lastB x = nil two ∨ (∃ i : Fin 2, lastB x = atom i) ∨ lastB x = prod := by
  rcases x.property (SimplexCategory.const ⦋0⦌ m.unop (Fin.last _)).op with h|⟨i,h⟩|h
  · exact .inl (congrArg nerveEquiv h)
  · exact .inr (.inl ⟨i,congrArg nerveEquiv h⟩)
  · exact .inr (.inr (congrArg nerveEquiv h))

def tailMap (a : m ⟶ l) (x : B.{u}.obj m) : lastB (B.map a x) ⟶ lastB x :=
  (seqB x).map (homOfLE (Fin.le_last (a.unop.toOrderHom (Fin.last _))))

/-- Chains in the elementary category with a map from the last object to T. -/
def overB (T : Listing two.{u+1}) : SSet.{u+1} where
  obj m := Σ x : B.obj m, lastB x ⟶ T
  map a := ↾fun p => ⟨B.map a p.1,tailMap a p.1 ≫ p.2⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    change Sigma.mk (β := fun z => lastB z ⟶ T) x (tailMap (𝟙 m) x ≫ f) = Sigma.mk (β := fun z => lastB z ⟶ T) x f
    have e : tailMap (𝟙 m) x = 𝟙 (lastB x) := (seqB x).map_id _
    rw [e,Category.id_comp]
  map_comp {m l j} a b := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    have e : tailMap (a ≫ b) x = tailMap b (B.map a x) ≫ tailMap a x := by
      let i := b.unop.toOrderHom (Fin.last _)
      let g := a.unop.toOrderHom
      exact (seqB x).map_comp (homOfLE (g.monotone (Fin.le_last i))) (homOfLE (Fin.le_last _))
    change Sigma.mk (β := fun z => lastB z ⟶ T) (B.map (a ≫ b) x) (tailMap (a ≫ b) x ≫ f) =
      Sigma.mk (β := fun z => lastB z ⟶ T) (B.map (a ≫ b) x) (tailMap b (B.map a x) ≫ tailMap a x ≫ f)
    rw [e,Category.assoc]

variable {T U : Listing two.{u+1}}
def post (f : T ⟶ U) : overB T ⟶ overB U where
  app _ := ↾fun p => ⟨p.1,p.2 ≫ f⟩
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    rintro ⟨x,g⟩
    exact congrArg (Sigma.mk (β := fun z => lastB z ⟶ U) (B.map a x)) (Category.assoc _ _ _)

abbrev P := overB prod.{u+1}
abbrev Q := overB total.{u+1}
def rim : P.{u}.Subcomplex where
  obj _ := {p | p.2 ≫ collapse = zero _ _}
  map := by
    intro m l a p h
    change (tailMap a p.1 ≫ p.2) ≫ collapse = _
    rw [Category.assoc,show p.2 ≫ collapse = zero _ _ from h,comp_zero]
    rfl

def forgetB (T : Listing two.{u+1}) : overB T ⟶ B where
  app _ := ↾fun p => p.1
  naturality _ _ _ := rfl

def pointB (T : Listing two.{u+1}) : B ⟶ overB T where
  app _ := ↾fun x => ⟨x,zero _ _⟩
  naturality _ _ _ := rfl

abbrev tag {m} (x : B.{u}.obj m) (f : lastB x ⟶ T) : (overB T).obj m := ⟨x,f⟩

lemma tag_eq {x : B.{u}.obj m} {f g : lastB x ⟶ T} (h : tag x f = tag x g) : f = g :=
  eq_of_heq (Sigma.mk.inj h).2

lemma point_inj (m) : Function.Injective ((pointB T).app m) :=
  fun _ _ e => congrArg Sigma.fst e

abbrev side (i : Fin 2) := overB (atom (n := two.{u+1}) i)

lemma axis_collapses (i : Fin 2) {A : Listing two.{u}} (g : A ⟶ atom i) :
    (g ≫ axis i) ≫ collapse = zero _ _ :=
  (boundary _).mpr ⟨i,(through_axis _ i).mpr (fun _ h => h.1)⟩

def includeSide (i : Fin 2) : side.{u} i ⟶ (rim : SSet) where
  app _ := ↾fun p => ⟨tag p.1 (p.2 ≫ axis i), axis_collapses i p.2⟩
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    exact Subtype.ext (congrArg (tag (B.map a x)) (Category.assoc _ _ _))

abbrev S := (smallObjects.{u} 2 : SSet)
abbrev seqS (x : S.{u}.obj m) : ComposableArrows (Listing two.{u+1}) m.unop.len := x.val
abbrev firstS (x : S.{u}.obj m) := (seqS x).obj 0

def headMap (a : m ⟶ l) (x : S.{u}.obj m) : firstS x ⟶ firstS (S.map a x) :=
  (seqS x).map (homOfLE (Fin.zero_le (a.unop.toOrderHom 0)))

def underS (T : Listing two.{u+1}) : SSet.{u+1} where
  obj m := Σ x : S.obj m, T ⟶ firstS x
  map a := ↾fun p => ⟨S.map a p.1,p.2 ≫ headMap a p.1⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    change Sigma.mk (β := fun z => T ⟶ firstS z) x (f ≫ headMap (𝟙 m) x) = ⟨x,f⟩
    have e : headMap (𝟙 m) x = 𝟙 (firstS x) := (seqS x).map_id _
    rw [e,Category.comp_id]
  map_comp {m l j} a b := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    have e : headMap (a ≫ b) x = headMap a x ≫ headMap b (S.map a x) := by
      let i := b.unop.toOrderHom 0
      let g := a.unop.toOrderHom
      exact (seqS x).map_comp (homOfLE (Fin.zero_le _)) (homOfLE (g.monotone (Fin.zero_le i)))
    change Sigma.mk (β := fun z => T ⟶ firstS z) (S.map (a ≫ b) x) (f ≫ headMap (a ≫ b) x) =
      ⟨S.map (a ≫ b) x, (f ≫ headMap a x) ≫ headMap b (S.map a x)⟩
    rw [e,Category.assoc]

abbrev mark {m} (x : S.{u}.obj m) (f : T ⟶ firstS x) : (underS T).obj m := ⟨x,f⟩
lemma mark_eq {x : S.{u}.obj m} {f g : T ⟶ firstS x} (h : mark x f = mark x g) : f = g :=
  eq_of_heq (Sigma.mk.inj h).2

def preS (f : T ⟶ U) : underS U ⟶ underS T where
  app _ := ↾fun p => mark p.1 (f ≫ p.2)
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    rintro ⟨x,g⟩
    exact congrArg (mark (S.map a x)) (Category.assoc _ _ _).symm

abbrev toRoot (i : Fin 2) : atom (n := two.{u+1}) i ⟶ nil two := zero _ _
namespace Prism
variable {C : Type u} [Category.{0} C] {d : ℕ}
variable {X Y : ComposableArrows C d}
def pick (x y : C) (i : Fin 2) := if i = 0 then x else y

def step {x y z w : C} (f : x ⟶ z) (g : y ⟶ w) (a : z ⟶ w)
    (i j : Fin 2) (h : i ≤ j) : pick x y i ⟶ pick z w j := by
  unfold pick
  split <;> split
  · exact f
  · exact f ≫ a
  · omega
  · exact g

lemma step_id {x y : C} (a : x ⟶ y) (i : Fin 2) :
    step (𝟙 x) (𝟙 y) a i i le_rfl = 𝟙 _ := by fin_cases i <;> rfl

lemma step_comp {x y z w p q : C} (f : x ⟶ z) (g : y ⟶ w) (a : z ⟶ w)
    (r : z ⟶ p) (s : w ⟶ q) (b : p ⟶ q) (e : r ≫ b = a ≫ s)
    (i j k : Fin 2) (h : i ≤ j) (l : j ≤ k) :
    step (f ≫ r) (g ≫ s) b i k (h.trans l) = step f g a i j h ≫ step r s b j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try rfl
  all_goals first | exact Category.assoc f r b | exact (Category.assoc f r b).trans ((congrArg (f ≫ ·) e).trans (Category.assoc f a s).symm) | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h) | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) l)

def chain (a : X ⟶ Y) (t : Fin (d+1) →o Fin 2) : ComposableArrows C d where
  obj i := pick (X.obj i) (Y.obj i) (t i)
  map {i j} f := step (X.map f) (Y.map f) (a.app j) _ _ (t.monotone (leOfHom f))
  map_id i := by rw [X.map_id,Y.map_id]; exact step_id _ _
  map_comp f g := by rw [X.map_comp,Y.map_comp]; exact step_comp _ _ _ _ _ _ (a.naturality g) _ _ _ _ _


end Prism
end GeoVolumeTwo.Mot.Based.Blocks.Binary
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Families
open MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false
open MonoidalClosed
variable {A C D J : SSet.{u}}
abbrev flipMap (a : A ⟶ Mapping J C) : J ⟶ Mapping A C :=
  curry ((β_ _ _).hom ≫ uncurry a)

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Families

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed
open MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false

open Prism Families MonoidalClosed

def Supported (T : Listing two.{u+1}) : Prop :=
  ∀ f : nil two ⟶ T, f = zero _ _

lemma supported_of_route (T : Listing two.{u+1})
    (h : ∀ j, ∃ i, T.route i = some j) : Supported T := by
  intro f
  apply run_empty
  apply Set.eq_empty_of_forall_notMem
  intro j a
  obtain ⟨i,e⟩ := h j
  have k := f.equivariant i Set.univ
  rw [show (nil two).route i = none from rfl,mask_none,e] at k
  exact (show j ∈ mask (some j) (f.run Set.univ) from k ▸ a).2 rfl

lemma elementary_supported (x : Vertex (K.{u} 2)) (h : elementary 2 x) :
    Supported (nerveEquiv x) := by
  rcases h with rfl|⟨i,rfl⟩|rfl
  · exact fun f => to_nil f
  · apply supported_of_route
    intro j
    exact ⟨i,by change Fin 1 at j; change (if i = i then some (0 : Fin 1) else none) = some j; simp [Subsingleton.elim j 0]⟩
  · exact supported_of_route _ fun j => ⟨j,rfl⟩

lemma supported_total : Supported total.{u+1} :=
  supported_of_route _ fun _j => ⟨0,congrArg some (Subsingleton.elim _ _)⟩

abbrev plus := fullPart (K.{u} 2) (fun x => Supported (nerveEquiv x))
abbrev domain := (plus.{u} : SSet)
def basicIn : B.{u} ⟶ domain :=
  SSet.Subcomplex.homOfLE (show Basic 2 ≤ plus from fun _ _ h a => elementary_supported _ (h a))

abbrev seq {m} (x : domain.{u}.obj m) : ComposableArrows (Listing two.{u+1}) m.unop.len :=
  x.val

def fromRoot {m} (x : domain.{u}.obj m) :
    (Functor.const _).obj (nil two) ⟶ seq x where
  app i := zero _ _
  naturality := by
    intro i j f
    have h : Supported ((seq x).obj j) := x.property (SimplexCategory.const ⦋0⦌ m.unop j).op
    exact (h _).trans (h _).symm

def pointing : Δ[1] ⊗ domain.{u} ⟶ K 2 where
  app _ := ↾fun p => chain (fromRoot p.2) (SSet.stdSimplex.asOrderHom p.1)
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    rintro ⟨t,x⟩
    exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

lemma pointing_ends :
    atEnd 0 _ ≫ pointing.{u} = SSet.const (root 2) ∧ atEnd 1 _ ≫ pointing.{u} = plus.ι := by
  constructor <;> apply NatTrans.ext <;> funext m <;> apply ConcreteCategory.hom_ext <;>
    intro x <;> exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)


def obj (T : Listing two.{u+1}) (h : Supported T) : Vertex domain.{u} :=
  ⟨nerveEquiv.symm T,fun _ => h⟩

lemma at_obj (T : Listing two.{u+1}) (h : Supported T) :
    (ρ_ Δ[1]).inv ≫ (Δ[1] ◁ SSet.const (obj T h)) ≫ pointing =
      SSet.yonedaEquiv.symm (nerve.edgeMk (zero (nil two) T)).edge := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

variable {A C : SSet.{u+1}} {y : Vertex C} (b : A ⟶ Mapping (K 2) C)
    (h : b ≫ evaluate C (root 2) = SSet.const y)

def sectionFamily : Δ[1] ⊗ (A ⊗ domain) ⟶ C :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
    (A ◁ pointing) ≫ uncurry (flipMap b)

include h in
lemma endsFamily :
    atEnd 0 _ ≫ sectionFamily b = SSet.const y ∧
    atEnd 1 _ ≫ sectionFamily b = (A ◁ plus.ι) ≫ uncurry (flipMap b) := by
  have eq (i : Fin 2) :
      atEnd i _ ≫ sectionFamily b =
        (A ◁ (atEnd i _ ≫ pointing)) ≫ uncurry (flipMap b) := rfl
  rw [eq,eq,pointing_ends.1,pointing_ends.2]
  refine ⟨?_,rfl⟩
  rw [flipMap,uncurry_curry]
  change fst A domain ≫ b ≫ evaluate C (root 2) = _
  rw [h,SSet.comp_const]



private lemma evalCurry {T : SSet.{u+1}} (p : Δ[1] ⊗ T ⟶ C) (i : Fin 2) :
    curry p ≫ evalAt C 1 i = atEnd i T ≫ p := by
  have e := uncurry_natural_left (curry p) (𝟙 (Mapping Δ[1] C))
  rw [Category.comp_id,uncurry_curry] at e
  conv_rhs => rw [e,← Category.assoc]
  rfl

private def liftSection {T : SSet.{u+1}} (a : T ⟶ C) (p : Δ[1] ⊗ T ⟶ C)
    (e₀ : atEnd 0 T ≫ p = SSet.const y) (e₁ : atEnd 1 T ≫ p = a) : T ⟶ Under y := by
  have e : a ≫ ends (SSet.const (X := C) y) (𝟙 C) =
      curry p ≫ ends (evalAt C 1 0) (evalAt C 1 1) :=
    CartesianMonoidalCategory.hom_ext _ _
      ((SSet.comp_const a y).trans ((evalCurry p 0).trans e₀).symm)
      ((Category.comp_id a).trans ((evalCurry p 1).trans e₁).symm)
  exact {
    app := fun m => ↾fun t => ⟨(a.app m t,(curry p).app m t),ConcreteCategory.congr_hom (NatTrans.congr_app e m) t⟩
    naturality := by
      intro m l i
      apply ConcreteCategory.hom_ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · exact NatTrans.naturality_apply a i t
      · exact NatTrans.naturality_apply (curry p) i t }

def pointedFamily (h : b ≫ evaluate C (root 2) = SSet.const y) :
    domain ⟶ Mapping A (Under y) :=
  curry (liftSection _ (sectionFamily b) (endsFamily b h).1 (endsFamily b h).2)

open SSet.HomotopyCategory
variable {T U V' : Listing two.{u+1}}

def edge (a : Supported T) (b : Supported U) (f : T ⟶ U) :
    SSet.Edge (obj T a) (obj U b) :=
  ⟨⟨ComposableArrows.mk₁ f,by
    intro i
    change Supported ((ComposableArrows.mk₁ f).obj (i.unop.toOrderHom 0))
    generalize i.unop.toOrderHom 0 = j
    fin_cases j
    · exact a
    · exact b⟩,Subtype.ext (ComposableArrows.ext₀ rfl),Subtype.ext (ComposableArrows.ext₀ rfl)⟩

variable {D : SSet.{u+1}} (q : domain ⟶ D)

abbrev value (a : Supported T) := q.app _ (obj T a)
def arrow (a : Supported T) (b : Supported U) (f : T ⟶ U) :
    mk (value q a) ⟶ mk (value q b) := homMk ((edge a b f).map q)

lemma atom_ok (i : Fin 2) : Supported (atom (n := two.{u+1}) i) :=
  elementary_supported _ (Or.inr (Or.inl ⟨i,rfl⟩))
lemma prod_ok : Supported prod.{u+1} := elementary_supported _ (Or.inr (Or.inr rfl))
lemma nil_ok : Supported (nil two.{u+1}) := fun f => to_nil f

abbrev inputValue (i : Fin 2) := value q (atom_ok i)
abbrev productValue := value q prod_ok
abbrev zeroValue := value q nil_ok
abbrev totalValue := value q supported_total
abbrev inclusion (i : Fin 2) := arrow q (atom_ok i) prod_ok (axis i)
abbrev projection (i : Fin 2) := arrow q prod_ok (atom_ok i) (project i)
abbrev toZero (i : Fin 2) := arrow q (atom_ok i) nil_ok (toRoot i)
abbrev fromZero (i : Fin 2) := arrow q nil_ok (atom_ok i) (zero _ _)


def unitPoint (y : Vertex C) : Vertex (Under y) :=
  ⟨(y,(diagonal Δ[1] C).app _ y),by
    have E (i : Fin 2) : (evalAt C 1 i).app _ ((diagonal Δ[1] C).app _ y) = y := by
      change ((curry (snd Δ[1] C) ≫ evalAt C 1 i).app (op ⦋0⦌)) y = y
      rw [evalCurry]
      rfl
    apply Prod.ext
    · change (SSet.const (X := C) y).app _ y = (evalAt C 1 0).app _ ((diagonal Δ[1] C).app _ y)
      simpa using (E 0).symm
    · exact (E 1).symm⟩

open Motivic

def HasProduct : Prop :=
  ∀ (w : Vertex D) (a : mk w ⟶ mk (inputValue q 0)) (b : mk w ⟶ mk (inputValue q 1)),
    ∃! f : mk w ⟶ mk (productValue q), f ≫ projection q 0 = a ∧ f ≫ projection q 1 = b

/-- A wedge with its comparison span, including the universal cocone of the span. -/
structure WedgePushout where
  w : Vertex D
  includeInput (i : Fin 2) : mk (inputValue q i) ⟶ mk w
  universal : ∀ (v : Vertex D) (a : mk (inputValue q 0) ⟶ mk v) (b : mk (inputValue q 1) ⟶ mk v),
    ∃! f : mk w ⟶ mk v, includeInput 0 ≫ f = a ∧ includeInput 1 ≫ f = b
  a : SSet.Edge w (productValue q)
  b : SSet.Edge w (zeroValue q)
  toProduct (i : Fin 2) : includeInput i ≫ homMk a = inclusion q i
  toPoint (i : Fin 2) : includeInput i ≫ homMk b = toZero q i
  span : Span ⟶ D
  left : SSet.yonedaEquiv (branch 2 (by decide) ≫ span) = a.edge
  right : SSet.yonedaEquiv (branch 1 (by decide) ≫ span) = b.edge
  cone : Vertex (cocones span)
  colimit : IsColimit span cone
  totalIso : Nonempty (mk (apex span cone) ≅ mk (totalValue q))


end GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
open AlgebraicGeometry Motivic Relations MotSite
def Expected.product : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (Motivic.P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        ∀ sm : Under y ⊗ Under y ⟶ Under y, Smash sm → Separate sm →
          ∀ (b : Under y ⊗ Under y ⟶ Mapping (K 2) (H M)),
            ∀ h : b ≫ MappingCore.evaluate (H M) (root 2) = SSet.const y,
            (∀ x : Vertex (Under y ⊗ Under y), Calculated 2 (GeoVolumeTwo.MotYonedaFree.Transport.unname (b.app _ x))) →
            Initial (Pointed.unitPoint y) ∧ Terminal (Pointed.unitPoint y) ∧
              Pointed.HasProduct (Pointed.pointedFamily b h)
end GeoVolumeTwo.Mot.Based.Blocks.Binary
