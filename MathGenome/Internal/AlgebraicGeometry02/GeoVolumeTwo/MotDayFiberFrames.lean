import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberFrames
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi

open CategoryTheory MonoidalCategory Opposite Limits
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification
open Mot MotDay.Core MotDay.Operations MotDayPowerTransport MotMappingCore.LongHom
open Mot.SmallCategories SSet

variable {n m : SimplexCategory} {a i b : Mot.Index n}

/-- In the cube with an extra left vertex, all faces except the cut at
the first right vertex are prescribed. -/
def KnownExceptCut (a b i : Mot.Index n) (s : Mot.Flag n m) : Prop :=
  ∃ j, a < j ∧ j < b ∧ ((∀ t, j ∉ s t) ∨ (j ≠ i ∧ ∀ t, j ∈ s t))

def outerBox (a b i : Mot.Index n) : (cube.{v} a b).Subcomplex where
  obj _ := {z | KnownExceptCut a b i z.down.val}
  map f := by
    rintro z ⟨j,l,r,h|⟨e,h⟩⟩
    · exact ⟨j,l,r,Or.inl fun _ => h _⟩
    · exact ⟨j,l,r,Or.inr ⟨e,fun _ => h _⟩⟩

variable (ha : a < i) (hb : i < b)
include ha hb

/-- Delay the appearance of i until the interval coordinate becomes one. -/
def delay : cube.{v} a b ⊗ Δ[1] ⟶ cube.{v} a b where
  app _ := ↾fun z => ⟨⟨fun t => {j | j ∈ z.1.down.val t ∧
      (j = i → stdSimplex.asOrderHom z.2 t = 1)}, by
    constructor
    · intro t u l j hj
      exact ⟨z.1.down.property.1 l hj.1,fun h =>
        le_antisymm (Fin.le_last _) ((hj.2 h) ▸ (stdSimplex.asOrderHom z.2).monotone l)⟩
    · intro t
      obtain ⟨p,q,r⟩ := z.1.down.property.2 t
      exact ⟨⟨p,fun e => (ha.ne e).elim⟩,⟨q,fun e => (hb.ne e.symm).elim⟩,
        fun _ h => r h.1⟩⟩⟩
  naturality := by intros; rfl

def delayBox : (outerBox.{v} a b i : SSet) ⊗ Δ[1] ⟶ (outerBox a b i : SSet) :=
  Subcomplex.lift (((outerBox a b i).ι ▷ _) ≫ delay ha hb) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    obtain ⟨j,l,r,h|⟨e,h⟩⟩ := z.1.property
    · exact ⟨j,l,r,Or.inl fun t h' => h t h'.1⟩
    · exact ⟨j,l,r,Or.inr ⟨e,fun t => ⟨h t,fun f => (e f).elim⟩⟩⟩)

def omitAll : cube.{v} a b ⟶ (outerBox a b i : SSet) :=
  Subcomplex.lift (MotKan.endpoint _ 0 ≫ delay ha hb) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    exact ⟨i,ha,hb,Or.inl fun t h' => (show (0 : Fin 2) ≠ 1 by decide) (h'.2 rfl)⟩)

lemma delayBox_one :
    MotKan.endpoint _ 1 ≫ delayBox.{v} ha hb = 𝟙 _ := by
  ext m z
  apply Subtype.ext
  apply ULift.ext
  apply Subtype.ext
  funext t
  apply Set.ext
  intro j
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ => rfl⟩⟩

theorem extendOuter {T : SSet.{v}} [T.KanComplex] (p : (outerBox a b i : SSet) ⟶ T) :
    ∃ q : cube a b ⟶ T, (outerBox a b i).ι ≫ q = p := by
  obtain ⟨H,_,r,_⟩ := MotKan.prism (outerBox a b i) (terminal.from T) 0
    (omitAll ha hb ≫ p) (delayBox ha hb ≫ p) (terminal.from _) (by simp) (by simp) rfl
  refine ⟨MotKan.endpoint _ 1 ≫ H,?_⟩
  calc
    _ = MotKan.endpoint _ 1 ≫ ((outerBox a b i).ι ▷ Δ[1]) ≫ H := rfl
    _ = p := by rw [r,← Category.assoc,delayBox_one ha hb,Category.id_comp]

omit hb in
def addLeft : cube.{v} i b ⟶ cube.{v} a b where
  app _ := ↾fun z => ⟨⟨fun t => insert a (z.down.val t), by
    constructor
    · intro t u l
      exact Set.insert_subset_insert (z.down.property.1 l)
    · intro t
      obtain ⟨p,q,r⟩ := z.down.property.2 t
      refine ⟨Or.inl rfl,Or.inr q,?_⟩
      rintro j (rfl|h)
      · exact ⟨le_rfl,ha.le.trans (r p).2⟩
      · exact ⟨ha.le.trans (r h).1,(r h).2⟩⟩⟩
  naturality := by intros; rfl

omit ha hb in
def boundary (a b : Mot.Index n) : (cube.{v} a b).Subcomplex where
  obj _ := {z | ∃ j, a < j ∧ j < b ∧
    ((∀ t, j ∉ z.down.val t) ∨ (∀ t, j ∈ z.down.val t))}
  map f := by
    rintro z ⟨j,l,r,h|h⟩
    · exact ⟨j,l,r,Or.inl fun _ => h _⟩
    · exact ⟨j,l,r,Or.inr fun _ => h _⟩

omit hb in
def prefixBoundary : (boundary.{v} i b : SSet) ⟶ (outerBox a b i : SSet) :=
  Subcomplex.lift ((boundary i b).ι ≫ addLeft ha) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    obtain ⟨j,l,r,h|h⟩ := z.property
    · exact ⟨j,ha.trans l,r,Or.inl fun t e => e.elim (ha.trans l).ne' (h t)⟩
    · exact ⟨j,ha.trans l,r,Or.inr ⟨l.ne',fun t => Or.inr (h t)⟩⟩)

/-- Simultaneous choice of the mixed comparison and the new operation.
The input at the extra vertex is already the power on the selected fiber. -/
theorem fillSlot {C : SSet.{v}} [C.Quasicategory] {k : ℕ}
    (p : (outerBox a b i : SSet) ⟶ (core (Mapping (power C k) C)).toSSet)
    (f : (boundary i b : SSet) ⟶ (core (Mapping (power C k) C)).toSSet)
    (agree : prefixBoundary ha ≫ p = f) :
    ∃ (q : cube a b ⟶ (core (Mapping (power C k) C)).toSSet)
      (g : cube i b ⟶ (core (Mapping (power C k) C)).toSSet),
      (outerBox a b i).ι ≫ q = p ∧ (boundary i b).ι ≫ g = f ∧ addLeft ha ≫ q = g := by
  have : (Mapping (power C k) C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (core (Mapping (power C k) C)).toSSet.KanComplex := MotCategoriesQuasi.coreKan
  obtain ⟨q,hq⟩ := extendOuter ha hb p
  refine ⟨q,addLeft ha ≫ q,hq,?_,rfl⟩
  rw [← agree,← hq,← Category.assoc,← Category.assoc]
  rfl

omit ha hb
namespace Bridge
variable {r k l p q : ℕ} (φ : Fin p → Option (Fin q)) (o : Fin q)
lemma position_mem (j : Fin (arity φ o)) : φ (position φ o j) = some o :=
  ((Fintype.equivFin (block φ o)).symm j).property

@[simp] lemma project_position (j : Fin (arity φ o)) :
    project φ o (position φ o j) = some j := by
  rw [project,dite_eq_left (position_mem φ o j)]
  exact congrArg some ((Fintype.equivFin (block φ o)).apply_symm_apply j)

lemma position_project {x : Fin p} {j : Fin (arity φ o)}
    (h : project φ o x = some j) : position φ o j = x := by
  unfold project at h
  split at h
  · cases Option.some.inj h
    simp [position]
  · contradiction


lemma same_iff (u v : Fin r → Option (Fin p)) :
    Same φ o u v ↔ ∀ x y, φ y = some o → (u x = some y ↔ v x = some y) := by
  have test (z : Option (Fin p)) (j : Fin (arity φ o)) :
      z.bind (project φ o) = some j ↔ z = some (position φ o j) := by
    cases z with
    | none => simp
    | some x =>
      change project φ o x = some j ↔ some x = _
      exact ⟨fun h => congrArg some (position_project φ o h).symm,
        fun h => by rw [Option.some.inj h,project_position]⟩
  constructor
  · intro e x y hy
    let j := Fintype.equivFin (block φ o) ⟨y,hy⟩
    have h : position φ o j = y := by simp [position,j]
    rw [← h,← test,← test,e x]
  · intro e x
    apply Option.ext
    intro j
    rw [test,test]
    exact e _ _ (position_mem φ o j)

def restrictTo (u : Fin r → Option (Fin p)) (x : Fin r) :=
  (u x).bind (project φ o)

def includeFrom (t : Fin r → Option (Fin (arity φ o))) (x : Fin r) :=
  (t x).map (position φ o)

@[simp] lemma restrict_include (t : Fin r → Option (Fin (arity φ o))) :
    restrictTo φ o (includeFrom φ o t) = t := by
  funext x
  unfold restrictTo includeFrom
  cases t x <;> simp

lemma representative (u : Fin r → Option (Fin p)) :
    Same φ o (includeFrom φ o (restrictTo φ o u)) u :=
  congrFun (restrict_include φ o (restrictTo φ o u))

lemma precompose {u v : Fin r → Option (Fin p)} (h : Same φ o u v)
    (t : Fin l → Option (Fin r)) :
    Same φ o (fun x => (t x).bind u) (fun x => (t x).bind v) := by
  intro x
  dsimp only
  cases t x with
  | none => rfl
  | some y => exact h y

/-- Dropping the first right vertex preserves the condition on mixed arrows. -/
lemma postcompose (ψ : Fin k → Option (Fin p))
    {u v : Fin r → Option (Fin k)}
    (h : Same (fun x => (ψ x).bind φ) o u v) :
    Same φ o (fun x => (u x).bind ψ) (fun x => (v x).bind ψ) := by
  rw [same_iff] at h ⊢
  intro x y hy
  simp only [Option.bind_eq_some_iff]
  exact exists_congr fun z => and_congr_left fun hz =>
    h x z (by simp [hz,hy])

/-- A cut at an intermediate right vertex only needs the mixed
components indexed by the fiber of the remaining right chain. -/
lemma cut (ψ : Fin k → Option (Fin p)) (y : Fin p) (hy : φ y = some o)
    {u v : Fin r → Option (Fin k)}
    (h : Same (fun x => (ψ x).bind φ) o u v) :
    Same ψ y u v := by
  rw [same_iff] at h ⊢
  exact fun x z hz => h x z (by simp [hz,hy])

variable {C T : SSet.{v}}

/-- For each mixed arrow u, the tuple of components on the live
positions computes exactly the restricted operation input. -/
lemma mixed_select (e : Option (Fin r) → (T ⟶ C))
    (t : Fin p → Option (Fin r)) :
    collect (fun j => e (t j)) ≫ select C φ o =
      collect (fun j => e (t (position φ o j))) := rfl

def mask (x : Vertex C) (t : Option (Fin r)) : power C r ⟶ C :=
  match t with
  | some j => entry C r j
  | none => SSet.const x

def restore (x : Vertex C) : power C (arity φ o) ⟶ power C p :=
  collect fun j => mask x (project φ o j)

lemma restore_select (x : Vertex C) :
    restore φ o x ≫ select C φ o = 𝟙 _ := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro t
  funext j
  change (mask x (project φ o (position φ o j))).app l t = t j
  rw [project_position]
  rfl

/-- A family factors through the selected inputs precisely when its
output is unchanged after filling all other entries with a fixed vertex. -/
lemma factor_iff (x : Vertex C) (f : T ⊗ power C p ⟶ C) :
    (∃ g : T ⊗ power C (arity φ o) ⟶ C, f = (T ◁ select C φ o) ≫ g) ↔
    f = (T ◁ (select C φ o ≫ restore φ o x)) ≫ f := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,Category.assoc,
      restore_select,Category.comp_id]
  · intro h
    exact ⟨(T ◁ restore φ o x) ≫ f,by
      rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp]; exact h⟩

lemma tuple_factors (x : Vertex C) (f : T ⊗ power C p ⟶ power C q)
    (h : ∀ o, f ≫ entry C q o =
      (T ◁ (select C φ o ≫ restore φ o x)) ≫ f ≫ entry C q o) :
    ∃ g : ∀ o : Fin q, T ⊗ power C (arity φ o) ⟶ C,
      f = collect (fun o => (T ◁ select C φ o) ≫ g o) := by
  choose g hg using fun j => (factor_iff φ j x (f ≫ entry C q j)).mpr (h j)
  refine ⟨g,?_⟩
  rw [show (fun o => (T ◁ select C φ o) ≫ g o) = (fun o => f ≫ entry C q o) from
    funext fun j => (hg j).symm]
  rfl


def test (d : Fin p → Bool) : Inert (p+p) p where
  arrow i := Sum.elim (fun j => if d j then none else some j)
    (fun j => if d j then some j else none) (finSumFinEquiv.symm i)
  pick j := finSumFinEquiv (if d j then Sum.inr j else Sum.inl j)
  exactFiber := by
    intro i j
    rw [← Equiv.symm_apply_eq]
    cases finSumFinEquiv.symm i with
    | inl k =>
      by_cases h : k = j
      · subst k; cases e : d j <;> simp [e]
      · cases e : d j <;> cases e' : d k <;> simp [e',h]
    | inr k =>
      by_cases h : k = j
      · subst k; cases e : d j <;> simp [e]
      · cases e : d j <;> cases e' : d k <;> simp [e',h]

def duplicate (x : Vertex C) : power C p ⟶ power C (p+p) :=
  collect fun i => Sum.elim (entry C p) (fun _ => SSet.const x) (finSumFinEquiv.symm i)

lemma duplicate_test (x : Vertex C) (d : Fin p → Bool) :
    duplicate (p := p) x ≫ reindex C (test d).pick =
      collect (fun j => if d j then SSet.const x else entry C p j) := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro t
  funext j
  change (Sum.elim (entry C p) (fun _ => SSet.const x)
    (finSumFinEquiv.symm (finSumFinEquiv (if d j then Sum.inr j else Sum.inl j)))).app l t =
      (if d j then SSet.const x else entry C p j).app l t
  rw [Equiv.symm_apply_apply]
  split <;> rfl

lemma invariant_factor (x : Vertex C) {f : T ⊗ power C p ⟶ C} (h : Invariant φ o f) :
    ∃ g : T ⊗ power C (arity φ o) ⟶ C, f = (T ◁ select C φ o) ≫ g := by
  let d := fun j => decide (φ j ≠ some o)
  let z := fun _ : Fin p => false
  have e : Same φ o (test z).arrow (test d).arrow := by
    rw [same_iff]
    intro i j hj
    rw [Inert.exactFiber,Inert.exactFiber]
    simp [test,z,d,hj]
  have k := congrArg (fun w => (T ◁ duplicate x) ≫ w) (h _ _ _ e)
  rw [← Category.assoc,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp,duplicate_test,duplicate_test] at k
  have hz : collect (fun j => if z j then SSet.const x else entry C p j) = 𝟙 _ := rfl
  have hd : collect (fun j => if d j then SSet.const x else entry C p j) =
      select C φ o ≫ restore φ o x := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro t
    funext j
    change (if d j then SSet.const x else entry C p j).app l t =
      (mask x (project φ o j)).app l ((select C φ o).app l t)
    by_cases hj : φ j = some o
    · simp [d,hj,project,mask]
      change t j = t (position φ o (Fintype.equivFin (block φ o) ⟨j,hj⟩))
      simp [position]
    · simp [d,hj,project,mask]
  rw [hz,hd,MonoidalCategory.whiskerLeft_id,Category.id_comp] at k
  exact (factor_iff φ o x f).mpr k

lemma invariant_of_factor (g : T ⊗ power C (arity φ o) ⟶ C) :
    Invariant φ o ((T ◁ select C φ o) ≫ g) := by
  intro r u v e
  rw [same_iff] at e
  have a : reindex C u.pick ≫ select C φ o = reindex C v.pick ≫ select C φ o := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro t
    funext j
    change t (u.pick (position φ o j)) = t (v.pick (position φ o j))
    apply congrArg t
    exact (v.exactFiber _ _).mp ((e _ _ (position_mem φ o j)).mp
      ((u.exactFiber _ _).mpr rfl))
  rw [← Category.assoc,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp,a]

lemma invariant_tuple_iff (x : Vertex C) (f : T ⊗ power C p ⟶ power C q) :
    (∀ o, Invariant φ o (f ≫ entry C q o)) ↔
    (∃ g : ∀ o : Fin q, T ⊗ power C (arity φ o) ⟶ C,
      f = collect (fun o => (T ◁ select C φ o) ≫ g o)) := by
  constructor
  · intro h
    exact tuple_factors φ x f fun j =>
      (factor_iff φ j x _).mp (invariant_factor φ j x (h j))
  · rintro ⟨g,rfl⟩ j
    exact invariant_of_factor φ j (g j)

end Bridge

variable {E : SymmetricMonoidal.{v}} {C : SSet.{v}}

def baseVertex (d : Coordinates E C) : Vertex C :=
  let u : (⟨0⟩ : PointedArity.{v+1}) ⟶ (⟨1⟩ : PointedArity.{v+1}) := fun j => Fin.elim0 j
  let e := (nerve.edgeMk u).map E.val
  let t := (coord d 0).inv ≫ eqToHom (congrArg underlying e.src_eq).symm ≫
    edgeFunctor e.edge ≫ eqToHom (congrArg underlying e.tgt_eq) ≫
    (coord d 1).hom ≫ entry C 1 0
  t.app _ (fun j => Fin.elim0 j)

namespace Bridge
variable {r p q : ℕ} {D : SymmetricMonoidal.{v}} (c : Coordinates D C)
theorem mixedEdge_inert (hc : Strict c) (u : Inert r p) :
    mixedEdge c u.arrow = reindex C u.pick := by
  have h (j : Fin p) : output u.arrow j = inert.{v+1} r (u.pick j) := by
    funext i
    simp [output,inert,u.exactFiber]
  unfold mixedEdge reindex
  apply congrArg collect
  funext j
  rw [h]
  have k := hc r (u.pick j)
  rw [Category.assoc,Category.assoc] at k
  exact k

lemma mixedEdge_select (φ : Fin p → Option (Fin q)) (o : Fin q)
    {u v : Fin r → Option (Fin p)} (h : Same φ o u v) :
    mixedEdge c u ≫ select C φ o = mixedEdge c v ≫ select C φ o := by
  rw [same_iff] at h
  have e (j : Fin (arity φ o)) :
      output u (position φ o j) = output v (position φ o j) := by
    funext x
    unfold output
    simp only [h x _ (position_mem φ o j)]
  change collect (fun j => toOne c (output u (position φ o j))) =
    collect (fun j => toOne c (output v (position φ o j)))
  simp_rw [e]

variable {T : SSet.{v}}

/-- Equality on mixed composition faces for arbitrary partial arrows
is equivalent to factoring the right operation through its live inputs. -/
theorem mixed_cut_iff (hc : Strict c) (φ : Fin p → Option (Fin q)) (o : Fin q)
    (f : T ⊗ power C p ⟶ C) :
    (∀ r (u v : Fin r → Option (Fin p)), Same φ o u v →
      (T ◁ mixedEdge c u) ≫ f = (T ◁ mixedEdge c v) ≫ f) ↔
    (∃ g : T ⊗ power C (arity φ o) ⟶ C, f = (T ◁ select C φ o) ≫ g) := by
  constructor
  · intro h
    apply invariant_factor φ o (baseVertex c)
    intro r u v e
    simpa only [mixedEdge_inert c hc] using h r _ _ e
  · rintro ⟨g,rfl⟩ r u v e
    rw [← Category.assoc,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp,mixedEdge_select c φ o e]

end Bridge
section Inner
variable (ha : a < i) (hb : i < b)
include ha hb

/-- Forget the inserted left vertex in the paired mixed chain.
The subtype consists of flags never using that vertex. -/
def omitting (a b i : Mot.Index n) : (cube.{v} a b).Subcomplex where
  obj _ := {z | ∀ t, i ∉ z.down.val t}
  map _ _ h _t := h _

def otherFaces (a b i : Mot.Index n) : (omitting.{v} a b i).toSSet.Subcomplex where
  obj _ := {z | Known a b i z.val.down.val}
  map f := by
    rintro z ⟨j,l,r,h|⟨e,h⟩⟩
    · exact ⟨j,l,r,Or.inl fun _ => h _⟩
    · exact ⟨j,l,r,Or.inr ⟨e,fun _ => h _⟩⟩

def otherInclusion (a b i : Mot.Index n) :
    (otherFaces.{v} a b i : SSet) ⟶ (box a b i : SSet) where
  app _ := ↾fun z => ⟨z.val.val,z.property⟩
  naturality _ _ _ := rfl

/-- Once the selected input power has been inserted as the last
left vertex, the new comparison and the original mixed action can
be filled together. The latter is read off on the omission face. -/
theorem fillMixed {A B : SSet.{v}} [B.Quasicategory]
    (p : (box a b i : SSet) ⟶ (core (Mapping A B)).toSSet)
    (f : (otherFaces a b i : SSet) ⟶ (core (Mapping A B)).toSSet)
    (agree : otherInclusion a b i ≫ p = f) :
    ∃ (q : cube a b ⟶ (core (Mapping A B)).toSSet)
      (g : (omitting a b i : SSet) ⟶ (core (Mapping A B)).toSSet),
      (box a b i).ι ≫ q = p ∧ (otherFaces a b i).ι ≫ g = f ∧
      (omitting a b i).ι ≫ q = g := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (core (Mapping A B)).toSSet.KanComplex := MotCategoriesQuasi.coreKan
  obtain ⟨q,hq⟩ := extension ha hb p
  refine ⟨q,(omitting a b i).ι ≫ q,hq,?_,rfl⟩
  rw [← agree,← hq,← Category.assoc,← Category.assoc]
  rfl

end Inner
namespace Comparison
open MonoidalClosed MotYonedaFree.Transport Mot.MappingCore


variable {D : SymmetricMonoidal.{v}}
variable (H : Base.{v} ⊗ Δ[1] ⟶ Categories.{v})

lemma endpoint (i : Fin 2) (F : MonoidalDiagram.{v})
    (e : MotKan.endpoint _ i ≫ H = F) :
    (evalAt Monoidal.Ambient 1 i).app _ (Named (curry H)) = Named F := by
  have h : name (curry H) ≫ evalAt Monoidal.Ambient 1 i = SSet.const (Named F) := by
    rw [← MotMappingCore.end_uncurry,← MotMappingCore.prismEnd,
      name,uncurry_curry,uncurry_natural_left,uncurry_curry,← e]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma readOne :
    SSet.yonedaEquiv (unname (Named (curry H)) ≫ Monoidal.ev) = atOne H := by
  have e : unname (Named (curry H)) = curry H := by
    rw [unname,MotMappingCore.constName,uncurry_natural_left,name,uncurry_curry]
    change (ρ_ _).inv ≫ (ρ_ _).hom ≫ curry H = _
    rw [Iso.inv_hom_id_assoc]
  unfold Monoidal.ev Mot.MappingCore.evaluate
  rw [e,← Category.assoc,leftUnitor_inv_naturality,Category.assoc,
    ← Category.assoc (𝟙_ SSet ◁ curry H),whisker_exchange,Category.assoc,
    ← uncurry_natural_left,Category.comp_id,uncurry_curry]
  rfl

theorem strong (c : Coordinates D C) (d : Coordinates E C)
    (l : MotKan.endpoint _ 0 ≫ H = D.val)
    (r : MotKan.endpoint _ 1 ≫ H = E.val)
    (e : Monoidal.Realizes (atOne H) ((coord c 1).hom ≫ (coord d 1).inv)) :
    ∃ (k : Vertex (Day.strong D E)) (a : value D.val 1 ⟶ value E.val 1),
      Day.component (F := D) (G := E) k a ∧ NaturallyEquivalent (single c ≫ a) (single d) := by
  refine ⟨⟨(PUnit.unit,Named (curry H)),Prod.ext (endpoint H 0 _ l).symm
    (endpoint H 1 _ r).symm⟩,(coord c 1).hom ≫ (coord d 1).inv,?_,?_⟩
  · change Monoidal.Realizes (SSet.yonedaEquiv (unname (Named (curry H)) ≫ Monoidal.ev)) _
    rw [readOne]
    exact e
  · unfold single
    rw [Category.assoc,Iso.inv_hom_id_assoc]
    exact ⟨Iso.refl _⟩


/-- The one-coordinate isomorphism also handles the empty product
in the Segal comparison. -/
def unary (C : SSet.{v}) : power C 1 ≅ C where
  hom := entry C 1 0
  inv := collect fun _ => 𝟙 C
  hom_inv_id := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro t
    funext j
    exact congrArg t (Subsingleton.elim _ _)
  inv_hom_id := rfl

lemma tuple_mul {A B L : SSet.{v}} (f : A ⟶ B) (g : B ⟶ L) (r : ℕ) :
    tuple f r ≫ tuple g r = tuple (f ≫ g) r := rfl

theorem segal (G : MonoidalDiagram.{v}) (d : ∀ r, value G r ≅ power C r)
    (hd : ∀ r i, ((d r).inv ≫ Mot.projection G r i ≫ (d 1).hom) ≫
      entry C 1 0 = entry C r i) (r : ℕ) : CategoricalEquivalence (segalMap G r) := by
  let e := d 1 ≪≫ unary C
  have eq : segalMap G r ≫ tuple e.hom r = (d r).hom := by
    have h (i : Fin r) : Mot.projection G r i ≫ e.hom = (d r).hom ≫ entry C r i := by
      apply (cancel_epi (d r).inv).mp
      rw [Iso.inv_hom_id_assoc,← hd r i,Category.assoc,Category.assoc]
      rfl
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    funext i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) l) z
  refine ⟨tuple e.hom r ≫ (d r).inv,?_,?_⟩
  · rw [← Category.assoc,eq,Iso.hom_inv_id]
    exact ⟨Iso.refl _⟩
  · have w : segalMap G r = (d r).hom ≫ tuple e.inv r := by
      rw [← eq,Category.assoc,tuple_mul,Iso.hom_inv_id]
      rfl
    rw [w,Category.assoc,Iso.inv_hom_id_assoc,tuple_mul,Iso.hom_inv_id]
    exact ⟨Iso.refl _⟩


end Comparison
end GeoVolumeTwo.MotDayFiberRectification

namespace GeoVolumeTwo.MotDayFiberRectification
open Mot MotDay.Operations MotDayPowerTransport Comparison SSet
namespace Cone
variable {n m l : SimplexCategory} (x : Chain.{v} n) (a : Mot.Index n)
    {Q : PointedArity.{v+1}} (u : x.obj a ⟶ Q)

lemma extend_pull (f : m ⟶ n) (b : Mot.Index m)
    (hf : ∀ j, f.toOrderHom j ≤ a ↔ j ≤ b) :
    pull (extend x a u) f =
      extend (pull x f) b (x.map (homOfLE ((hf b).mpr le_rfl)) ≫ u) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    change obj x a Q (f.toOrderHom i) = obj (pull x f) b Q i
    simp only [obj,hf]; rfl
  · intro i j g
    change arrow x a u (homOfLE (f.toOrderHom.monotone (leOfHom g))) = _
    by_cases hj : j ≤ b
    · simp only [extend,arrow,dite_eq_left hj,dite_eq_left ((hf j).mpr hj)]
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans]; rfl
    by_cases hi : i ≤ b
    · simp only [extend,arrow,dite_eq_right hj,dite_eq_right (mt (hf j).mp hj),
        dite_eq_left hi,dite_eq_left ((hf i).mpr hi)]
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc,eqToHom_trans,Category.assoc (x.map _) u,← x.map_comp_assoc]; rfl
    · simp [extend,arrow,hj,hi,mt (hf j).mp hj,mt (hf i).mp hi]
      erw [eqToHom_trans,eqToHom_trans]; rfl


lemma pull_left (f : m ⟶ n) (hf : ∀ j, f.toOrderHom j ≤ a) :
    pull (extend x a u) f = pull x f := by
  refine CategoryTheory.Functor.ext (fun i => left x a (hf i)) ?_
  intro i j g
  change arrow x a u (homOfLE (f.toOrderHom.monotone (leOfHom g))) = _
  rw [arrow,dite_eq_left (hf j)]
  rfl

variable {D : SymmetricMonoidal.{v}} {C : SSet.{v}} (c : Coordinates D C)
  {i j k : Mot.Index n} {s t r : Mot.Flag n m}

def readAs {A B : SSet.{v}} (h : Admissible i j s)
    (ei : ((D.val.app _ x).ob i).val = A)
    (ej : ((D.val.app _ x).ob j).val = B) : Family m A B :=
  cast (congrArg₂ (Family m) ei ej) ((D.val.app _ x).act i j _ s h)

lemma readAs_heq {A B : SSet.{v}} (h : Admissible i j s)
    (ei : ((D.val.app _ x).ob i).val = A)
    (ej : ((D.val.app _ x).ob j).val = B) :
    HEq (readAs x h ei ej) ((D.val.app _ x).act i j _ s h) := cast_heq _ _

def normal (h : Admissible i j s) :
    Family m (power C (x.obj i).size) (power C (x.obj j).size) :=
  readAs x h (c _ x i) (c _ x j)

lemma normal_heq (h : Admissible i j s) :
    HEq (normal x c h) ((D.val.app _ x).act i j _ s h) := readAs_heq _ _ _ _

lemma act_pull (D : SymmetricMonoidal.{v}) (f : l ⟶ n)
    {p q : Mot.Index l} {z : Mot.Flag l m} (h : Admissible p q z) :
    HEq ((D.val.app _ (pull x f)).act p q _ z h)
      ((D.val.app _ x).act _ _ _ _ (admissible_image f h)) := by
  change HEq ((D.val.app _ (Base.map f.op x)).act p q _ z h) _
  erw [NatTrans.naturality_apply D.val f.op x]
  rfl

lemma normal_pull (f : l ⟶ n) {p q : Mot.Index l} {z : Mot.Flag l m}
    (h : Admissible p q z) :
    normal (pull x f) c h = normal x c (admissible_image f h) :=
  eq_of_heq ((normal_heq _ _ _).trans ((act_pull x D f h).trans (normal_heq _ _ _).symm))

lemma readAs_comp {A B L : SSet.{v}}
    (ei : ((D.val.app _ x).ob i).val = A) (ej : ((D.val.app _ x).ob j).val = B)
    (ek : ((D.val.app _ x).ob k).val = L)
    (h : Admissible i j s) (g : Admissible j k t) (w : Admissible i k r)
    (e : ∀ d, r d = s d ∪ t d) (z : A.obj (op m)) :
    run (readAs x w ei ek) z =
      run (readAs x g ej ek) (run (readAs x h ei ej) z) := by
  subst A B L
  exact (D.val.app _ x).comp _ _ _ _ _ _ _ h g w e z

lemma readAs_natural {A B : SSet.{v}}
    (ei : ((D.val.app _ x).ob i).val = A) (ej : ((D.val.app _ x).ob j).val = B)
    (h : Admissible i j s) (f : l ⟶ m) (g : Admissible i j (s ∘ f.toOrderHom)) :
    readAs x g ei ej = (stdSimplex.map f ▷ A) ≫ readAs x h ei ej := by
  subst A B
  exact (D.val.app _ x).natural _ _ _ _ h _ f g

lemma readAs_core {A B : SSet.{v}}
    (ei : ((D.val.app _ x).ob i).val = A) (ej : ((D.val.app _ x).ob j).val = B)
    (h : Admissible i j s) : CoreFamily (readAs x h ei ej) := by
  subst A B
  exact (D.val.app _ x).inv _ _ _ _ h rfl


open MotMappingCore.LongHom

lemma act_fixed (D : SymmetricMonoidal.{v}) (f : n ⟶ n)
    (h : Admissible i j s) (hf : Fixes f s) :
    HEq ((D.val.app _ (pull x f)).act i j _ s h) ((D.val.app _ x).act i j _ s h) := by
  refine (act_pull x D f h).trans ?_
  have aux {i' j' : Mot.Index n} {s' : Mot.Flag n m} (g : Admissible i' j' s')
      (p : i' = i) (q : j' = j) (e : s' = s) :
      HEq ((D.val.app _ x).act i' j' _ s' g) ((D.val.app _ x).act i j _ s h) := by
    subst_vars
    rfl
  exact aux _ (hf 0 _ (h.2 0).1) (hf 0 _ (h.2 0).2.1) (fix_image hf)

lemma act_left (D : SymmetricMonoidal.{v}) (hj : j ≤ a) (h : Admissible i j s) :
    HEq ((D.val.app _ (extend x a u)).act i j _ s h)
        ((D.val.app _ x).act i j _ s h) := by
  obtain ⟨f,hf,e⟩ := retractFlag h
  have w : ∀ p, f.toOrderHom p ≤ a := by
    intro p
    obtain ⟨t,ht⟩ := e p
    exact ((h.2 t).2.2 ht).2.trans hj
  refine (act_fixed _ D f h hf).symm.trans ?_
  rw [pull_left x a u f w]
  exact act_fixed _ D f h hf

include c in
lemma srcEq (hi : i ≤ a) :
    ((D.val.app _ (extend x a u)).ob i).val = power C (x.obj i).size :=
  (c _ _ i).trans (congrArg (fun z : PointedArity => power C z.size) (left x a hi))

include c in
lemma tgtEq (hj : a < j) :
    ((D.val.app _ (extend x a u)).ob j).val = power C Q.size :=
  (c _ _ j).trans (congrArg (fun z : PointedArity => power C z.size) (right x a hj.not_ge))

def across (hi : i ≤ a) (hj : a < j) (h : Admissible i j s) :
    Family m (power C (x.obj i).size) (power C Q.size) :=
  readAs (extend x a u) h (srcEq x a u c hi) (tgtEq x a u c hj)

lemma across_comp (hi : i ≤ a) (hj : j ≤ a) (hk : a < k)
    (h : Admissible i j s) (g : Admissible j k t) (w : Admissible i k r)
    (e : ∀ d, r d = s d ∪ t d) (z : (power C (x.obj i).size).obj (op m)) :
    run (across x a u c hi hk w) z =
      run (across x a u c hj hk g) (run (normal x c h) z) := by
  have eq : readAs (extend x a u) h (srcEq x a u c hi) (srcEq x a u c hj) =
      normal x c h :=
    eq_of_heq ((readAs_heq _ _ _ _).trans
      ((act_left x a u D hj h).trans (normal_heq _ _ _).symm))
  rw [← eq]
  exact readAs_comp _ _ _ _ h g w e z

lemma across_pull (f : l ⟶ n) (b : Mot.Index l)
    (hf : ∀ j, f.toOrderHom j ≤ a ↔ j ≤ b)
    {p q : Mot.Index l} {z : Mot.Flag l m} (hp : p ≤ b) (hq : b < q)
    (h : Admissible p q z) :
    across (pull x f) b (x.map (homOfLE ((hf b).mpr le_rfl)) ≫ u) c hp hq h =
    across x a u c ((hf p).mpr hp) (lt_of_not_ge (mt (hf q).mp hq.not_ge))
      (admissible_image f h) := by
  unfold across
  apply eq_of_heq
  refine (readAs_heq _ _ _ _).trans (HEq.trans ?_ (readAs_heq _ _ _ _).symm)
  rw [← extend_pull x a u f b hf]
  exact act_pull _ _ _ _


open MotMappingCore.Pointwise SSet.HomotopyCategory

lemma good_power [C.Quasicategory] {p : ℕ} (e : (power C p) _⦋1⦌)
    (he : ∀ j, Good (C := C) (e j)) : Good (C := power C p) e := by
  have invData (j : Fin p) :
      ∃ d : C.Edge (C.δ 0 (e j)) (C.δ 1 (e j)),
        Nonempty ((Edge.mk' (X := C) (e j)).CompStruct d (.id _)) ∧
        Nonempty (d.CompStruct (Edge.mk' (e j)) (.id _)) := by
    have := he j
    unfold Good at this
    obtain ⟨d,hd⟩ := representative (inv (homMk (Edge.mk' (X := C) (e j))))
    exact ⟨d,triangle _ _ _ (by erw [hd,IsIso.hom_inv_id,homMk_id]),
      triangle _ _ _ (by erw [hd,IsIso.inv_hom_id,homMk_id])⟩
  choose d h g using invData
  let y := Edge.mk (X := power C p) (x₀ := (power C p).δ 0 e) (x₁ := (power C p).δ 1 e)
    (fun j => (d j).edge) (funext fun j => (d j).src_eq) (funext fun j => (d j).tgt_eq)
  refine ⟨homMk y,?_,?_⟩
  · rw [← homMk_id]
    exact homMk_comp_homMk (Edge.CompStruct.mk (fun j => (h j).some.simplex)
      (funext fun j => (h j).some.d₂) (funext fun j => (h j).some.d₀)
      (funext fun j => (h j).some.d₁))
  · rw [← homMk_id]
    exact homMk_comp_homMk (Edge.CompStruct.mk (fun j => (g j).some.simplex)
      (funext fun j => (g j).some.d₂) (funext fun j => (g j).some.d₀)
      (funext fun j => (g j).some.d₁))

def mixed {q : ℕ} (v : Fin (x.obj a).size → Option (Fin q))
    (hi : i ≤ a) (hj : a < j) (h : Admissible i j s) :
    Family m (power C (x.obj i).size) (power C q) :=
  collect fun o => across x a (Q := ⟨1⟩) (Bridge.output v o) c hi hj h ≫ entry C 1 0

variable {q : ℕ} (v : Fin (x.obj a).size → Option (Fin q))

lemma mixed_core [C.Quasicategory] (hi : i ≤ a) (hj : a < j) (h : Admissible i j s) :
    CoreFamily (mixed x a c v hi hj h) := by
  intro f z
  apply good_power
  intro o
  exact good_map (entry C 1 0)
    (readAs_core (extend x a (Q := ⟨1⟩) (Bridge.output v o))
      (srcEq _ _ _ c hi) (tgtEq _ _ _ c hj) h f z)

lemma mixed_natural (hi : i ≤ a) (hj : a < j) (h : Admissible i j s)
    (f : l ⟶ m) (g : Admissible i j (s ∘ f.toOrderHom)) :
    mixed x a c v hi hj g = (stdSimplex.map f ▷ _) ≫ mixed x a c v hi hj h := by
  unfold mixed across
  simp_rw [readAs_natural _ _ _ h f g]
  rfl

lemma mixed_comp (hi : i ≤ a) (hj : j ≤ a) (hk : a < k)
    (h : Admissible i j s) (g : Admissible j k t) (w : Admissible i k r)
    (e : ∀ d, r d = s d ∪ t d) (z : (power C (x.obj i).size).obj (op m)) :
    run (mixed x a c v hi hk w) z =
      run (mixed x a c v hj hk g) (run (normal x c h) z) := by
  funext o
  exact congrArg (fun y : (power C 1).obj (op m) => y 0)
    (across_comp x a (Q := ⟨1⟩) (Bridge.output v o) c hi hj hk h g w e z)

lemma output_comp {p r : ℕ} (w : Fin p → Option (Fin r)) (v : Fin r → Option (Fin q))
    (o : Fin q) :
    Bridge.output (fun z => (w z).bind v) o = fun z => (w z).bind (Bridge.output v o) := by
  funext z
  unfold Bridge.output
  cases e : w z <;> simp [e]

lemma mixed_pull (f : l ⟶ n) (b : Mot.Index l)
    (hf : ∀ j, f.toOrderHom j ≤ a ↔ j ≤ b)
    {p d : Mot.Index l} {z : Mot.Flag l m} (hp : p ≤ b) (hd : b < d)
    (h : Admissible p d z) :
    mixed (pull x f) b c (fun z => (x.map (homOfLE ((hf b).mpr le_rfl)) z).bind v) hp hd h =
    mixed x a c v ((hf p).mpr hp) (lt_of_not_ge (mt (hf d).mp hd.not_ge))
      (admissible_image f h) := by
  unfold mixed
  apply congrArg collect
  funext o
  erw [output_comp (x.map (homOfLE ((hf b).mpr le_rfl))) v o]
  exact congrArg (· ≫ entry C 1 0) (across_pull x a (Q := ⟨1⟩) (Bridge.output v o)
    c f b hf hp hd h)

lemma mixed_select {p : ℕ} (φ : Fin q → Option (Fin p)) (o : Fin p)
    {w : Fin (x.obj a).size → Option (Fin q)} (e : Bridge.Same φ o v w)
    (hi : i ≤ a) (hj : a < j) (h : Admissible i j s) :
    mixed x a c v hi hj h ≫ MotDay.Core.select C φ o =
      mixed x a c w hi hj h ≫ MotDay.Core.select C φ o := by
  rw [Bridge.same_iff] at e
  have eq (d : Fin (MotDay.Core.arity φ o)) :
      Bridge.output v (Bridge.position φ o d) = Bridge.output w (Bridge.position φ o d) := by
    funext z
    simp only [Bridge.output,e z _ (Bridge.position_mem φ o d)]
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  funext d
  change (across x a (Q := ⟨1⟩) (Bridge.output v (Bridge.position φ o d)) c hi hj h).app l z 0 =
    (across x a (Q := ⟨1⟩) (Bridge.output w (Bridge.position φ o d)) c hi hj h).app l z 0
  rw [eq]

lemma edge_extend (x : Chain.{v} ⦋1⦌) (u : x.obj 0 ⟶ Q) :
    extend x 0 u = ComposableArrows.mk₁ u := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change arrow x 0 u (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = _
  rw [arrow,dite_eq_right (by decide),dite_eq_left le_rfl]
  erw [show homOfLE (show (0 : Fin 2) ≤ 0 from le_rfl) = 𝟙 _ from rfl,
    x.map_id,Category.id_comp]

def full : Mot.Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
lemma full_adm : Admissible 0 1 full :=
  ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,
    fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

open CartesianMonoidalCategory
def atVertexZero {A B : SSet.{v}} (f : Family ⦋0⦌ A B) : A ⟶ B :=
  lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫ f

lemma transport_edge {A B U V W Y : SSet.{v}} (a : A = U) (b : B = V)
    (d : U = W) (e : V = Y) {f : Family ⦋0⦌ A B} {g : Family ⦋0⦌ W Y} (h : HEq g f) :
    atVertexZero g =
      (eqToIso d).inv ≫ (eqToHom a.symm ≫ atVertexZero f ≫ eqToHom b) ≫ (eqToIso e).hom := by
  subst U V W Y
  cases h
  simp

lemma across_edge (x : Chain.{v} ⦋1⦌) (u : Fin (x.obj 0).size → Option (Fin 1)) :
    atVertexZero (across x 0 (Q := ⟨1⟩) u c le_rfl (by decide) full_adm) ≫ entry C 1 0 =
      Bridge.toOne c u := by
  let p : x.obj 0 ⟶ (⟨1⟩ : PointedArity.{v+1}) := u
  let e := (nerve.edgeMk p).map D.val
  have h : HEq (across x 0 (Q := ⟨1⟩) u c le_rfl (by decide) full_adm)
      (e.edge.act 0 1 _ _ full_adm) := by
    refine (readAs_heq _ _ _ _).trans ?_
    rw [edge_extend]
    rfl
  have w := transport_edge (congrArg underlying e.src_eq) (congrArg underlying e.tgt_eq)
    (c _ (nerveEquiv.symm (x.obj 0)) 0) (c _ (nerveEquiv.symm ⟨1⟩) 0) h
  erw [w,Category.assoc,Category.assoc]
  rfl

lemma mixed_edge (x : Chain.{v} ⦋1⦌) (u : Fin (x.obj 0).size → Option (Fin q)) :
    atVertexZero (mixed x 0 c u le_rfl (by decide) full_adm) = Bridge.mixedEdge c u := by
  unfold Bridge.mixedEdge
  simp_rw [← across_edge c x]
  rfl


lemma pull_right (f : m ⟶ n) (hf : ∀ j, a < f.toOrderHom j) :
    pull (extend x a u) f = pull (nerveEquiv.symm Q : Chain ⦋0⦌)
      (SimplexCategory.const m ⦋0⦌ 0) := by
  refine CategoryTheory.Functor.ext (fun i => right x a (hf i).not_ge) ?_
  intro i j g
  change arrow x a u (homOfLE (f.toOrderHom.monotone (leOfHom g))) =
    _ ≫ 𝟙 Q ≫ _
  rw [arrow,dite_eq_right (hf j).not_ge,dite_eq_right (hf i).not_ge]
  erw [Category.id_comp,eqToHom_trans]

lemma readAs_unit {A : SSet.{v}} (ei : ((D.val.app _ x).ob i).val = A)
    (h : Admissible i i s) (z : A.obj (op m)) :
    run (readAs x h ei ei) z = z := by
  subst A
  exact (D.val.app _ x).unit _ _ _ h (singletonFlag h) z

lemma right_unit (hi : a < i) (hj : a < j) (h : Admissible i j s)
    (z : (power C Q.size).obj (op m)) :
    run (readAs (extend x a u) h (tgtEq _ _ _ c hi) (tgtEq _ _ _ c hj)) z = z := by
  obtain ⟨f,hf,e⟩ := retractFlag h
  have w : ∀ p, a < f.toOrderHom p := by
    intro p
    obtain ⟨t,ht⟩ := e p
    exact hi.trans_le ((h.2 t).2.2 ht).1
  let y := (nerveEquiv.symm Q : Chain ⦋0⦌)
  let g := SimplexCategory.const n ⦋0⦌ 0
  have eq : readAs (extend x a u) h (tgtEq _ _ _ c hi) (tgtEq _ _ _ c hj) =
      normal y c (admissible_image g h) := by
    apply eq_of_heq
    refine (readAs_heq _ _ _ _).trans ((act_fixed _ D f h hf).symm.trans ?_)
    rw [pull_right x a u f w]
    exact (act_pull y D g h).trans (normal_heq _ _ _).symm
  rw [eq]
  exact readAs_unit y (c _ y 0) (admissible_image g h) z

lemma across_comp_right (hi : i ≤ a) (hj : a < j) (hk : a < k)
    (h : Admissible i j s) (g : Admissible j k t) (w : Admissible i k r)
    (e : ∀ d, r d = s d ∪ t d) (z : (power C (x.obj i).size).obj (op m)) :
    run (across x a u c hi hk w) z = run (across x a u c hi hj h) z := by
  exact (readAs_comp (extend x a u) (srcEq _ _ _ c hi) (tgtEq _ _ _ c hj)
    (tgtEq _ _ _ c hk) h g w e z).trans (right_unit x a u c hj hk g _)

lemma mixed_comp_right (hi : i ≤ a) (hj : a < j) (hk : a < k)
    (h : Admissible i j s) (g : Admissible j k t) (w : Admissible i k r)
    (e : ∀ d, r d = s d ∪ t d) (z : (power C (x.obj i).size).obj (op m)) :
    run (mixed x a c v hi hk w) z = run (mixed x a c v hi hj h) z := by
  funext o
  exact congrArg (fun y : (power C 1).obj (op m) => y 0)
    (across_comp_right x a (Q := ⟨1⟩) (Bridge.output v o) c hi hj hk h g w e z)



def Recipe {A B : SSet.{v}} (h : Admissible i j s) (f : Family m A B) : Prop :=
  (j ≤ a → HEq f (normal x c h)) ∧
  (∀ hi : i ≤ a, ∀ hj : a < j, HEq f (mixed x a c v hi hj h)) ∧
  (a < i → HEq f (snd (stdSimplex.obj m) (power C q)))

lemma ordered (h : Admissible i j s) : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2

lemma Recipe.unique {A B U V : SSet.{v}} {h : Admissible i j s}
    {f : Family m A B} {g : Family m U V}
    (e : Recipe x a c v h f) (d : Recipe x a c v h g) : HEq f g := by
  rcases le_or_gt j a with hj|hj
  · exact (e.1 hj).trans (d.1 hj).symm
  rcases le_or_gt i a with hi|hi
  · exact (e.2.1 hi hj).trans (d.2.1 hi hj).symm
  · exact (e.2.2 hi).trans (d.2.2 hi).symm

section Move
variable {A B L U V W : SSet.{v}}
lemma move_core {f : Family m A B} {g : Family m U V}
    (l : A = U) (r : B = V) (h : HEq f g) (e : CoreFamily g) : CoreFamily f := by
  subst U V; cases h; exact e

lemma move_natural {f : Family m A B} {g : Family m U V}
    {f' : Family l A B} {g' : Family l U V}
    (a : A = U) (b : B = V) (h : HEq f g) (k : HEq f' g') (α : l ⟶ m)
    (e : g' = (stdSimplex.map α ▷ U) ≫ g) :
    f' = (stdSimplex.map α ▷ A) ≫ f := by
  subst U V; cases h; cases k; exact e

lemma move_comp {f : Family m A B} {g : Family m B L} {h : Family m A L}
    {f' : Family m U V} {g' : Family m V W} {h' : Family m U W}
    (a : A = U) (b : B = V) (d : L = W) (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    (e : ∀ z, run h' z = run g' (run f' z)) : ∀ z, run h z = run g (run f z) := by
  subst U V W; cases hf; cases hg; cases hh; exact e

lemma move_unit {f : Family m A A} {g : Family m U U}
    (a : A = U) (h : HEq f g) (e : ∀ z, run g z = z) : ∀ z, run f z = z := by
  subst U; cases h; exact e

lemma asFamily (a : A = U) (b : B = V) (g : Family m U V) :
    ∃ f : Family m A B, HEq f g := by
  subst U V; exact ⟨g,HEq.rfl⟩
end Move

def valAt (C : SSet.{v}) (q : ℕ) (i : Mot.Index n) :=
  power C (if i ≤ a then (x.obj i).size else q)

lemma val_left (hi : i ≤ a) : valAt x a C q i = power C (x.obj i).size := by
  simp [valAt,hi]

lemma val_right (hi : a < i) : valAt x a C q i = power C q := by
  simp [valAt,hi.not_ge]

lemma recipe_exists (h : Admissible i j s) :
    ∃ f : Family m (valAt x a C q i) (valAt x a C q j), Recipe x a c v h f := by
  rcases le_or_gt j a with hj|hj
  · have hi := (ordered h).trans hj
    obtain ⟨f,e⟩ := asFamily (val_left x a (q := q) hi) (val_left x a (q := q) hj)
      (normal x c h)
    exact ⟨f,fun _ => e,fun _ r => (hj.not_gt r).elim,fun l => (hi.not_gt l).elim⟩
  rcases le_or_gt i a with hi|hi
  · obtain ⟨f,e⟩ := asFamily (val_left x a (q := q) hi) (val_right x a (C := C) hj)
      (mixed x a c v hi hj h)
    exact ⟨f,fun l => (hj.not_ge l).elim,fun _ _ => e,fun l => (hi.not_gt l).elim⟩
  · obtain ⟨f,e⟩ := asFamily (val_right x a hi) (val_right x a hj)
      (snd (stdSimplex.obj m) (power C q))
    exact ⟨f,fun l => (hj.not_ge l).elim,fun l => (hi.not_ge l).elim,fun _ => e⟩

def act (h : Admissible i j s) := (recipe_exists x a c v h).choose

lemma spec (h : Admissible i j s) : Recipe x a c v h (act x a c v h) :=
  (recipe_exists x a c v h).choose_spec

lemma act_core [C.Quasicategory] (h : Admissible i j s) : CoreFamily (act x a c v h) := by
  have e := spec x a c v h
  rcases le_or_gt j a with hj|hj
  · exact move_core (val_left x a ((ordered h).trans hj)) (val_left x a hj)
      (e.1 hj) (readAs_core _ _ _ _)
  rcases le_or_gt i a with hi|hi
  · exact move_core (val_left x a hi) (val_right x a hj)
      (e.2.1 hi hj) (mixed_core _ _ _ _ _ _ _)
  · exact move_core (val_right x a hi) (val_right x a hj)
      (e.2.2 hi) (fun _ z => goodConstant _ z)

lemma act_nat (h : Admissible i j s) (f : l ⟶ m)
    (g : Admissible i j (s ∘ f.toOrderHom)) :
    act x a c v g = (stdSimplex.map f ▷ _) ≫ act x a c v h := by
  have e := spec x a c v h
  have d := spec x a c v g
  rcases le_or_gt j a with hj|hj
  · exact move_natural (val_left x a ((ordered h).trans hj)) (val_left x a hj)
      (e.1 hj) (d.1 hj) f (readAs_natural _ _ _ h f g)
  rcases le_or_gt i a with hi|hi
  · exact move_natural (val_left x a hi) (val_right x a hj)
      (e.2.1 hi hj) (d.2.1 hi hj) f (mixed_natural _ _ _ _ _ _ h f g)
  · exact move_natural (val_right x a hi) (val_right x a hj)
      (e.2.2 hi) (d.2.2 hi) f rfl

lemma act_unit (h : Admissible i i s) : ∀ z, run (act x a c v h) z = z := by
  have e := spec x a c v h
  rcases le_or_gt i a with hi|hi
  · exact move_unit (val_left x a hi) (e.1 hi) (readAs_unit _ _ h)
  · exact move_unit (val_right x a hi) (e.2.2 hi) (fun _ => rfl)

lemma act_comp (h : Admissible i j s) (g : Admissible j k t) (w : Admissible i k r)
    (e : ∀ d, r d = s d ∪ t d) :
    ∀ z, run (act x a c v w) z = run (act x a c v g) (run (act x a c v h) z) := by
  have p := spec x a c v h
  have d := spec x a c v g
  have b := spec x a c v w
  rcases le_or_gt k a with hk|hk
  · have hj := (ordered g).trans hk
    exact move_comp (val_left x a ((ordered w).trans hk)) (val_left x a hj)
      (val_left x a hk) (p.1 hj) (d.1 hk) (b.1 hk) (readAs_comp _ _ _ _ h g w e)
  rcases le_or_gt j a with hj|hj
  · have hi := (ordered h).trans hj
    exact move_comp (val_left x a hi) (val_left x a hj) (val_right x a hk)
      (p.1 hj) (d.2.1 hj hk) (b.2.1 hi hk) (mixed_comp _ _ _ _ _ _ _ h g w e)
  rcases le_or_gt i a with hi|hi
  · exact move_comp (val_left x a hi) (val_right x a hj) (val_right x a hk)
      (p.2.1 hi hj) (d.2.2 hj) (b.2.1 hi hk) (mixed_comp_right _ _ _ _ _ _ _ h g w e)
  · exact move_comp (val_right x a hi) (val_right x a hj) (val_right x a hk)
      (p.2.2 hi) (d.2.2 hj) (b.2.2 hi) (fun _ => rfl)

variable [C.Quasicategory]

/-- Comparison on a left string followed by a constant right string. -/
def simplex : Simplex.{v} n where
  ob i := ⟨valAt x a C q i, MotDay.Core.powerQuasi C _⟩
  act _ _ _ _ h := act x a c v h
  inv _ _ _ _ h _ := act_core x a c v h
  natural _ _ _ _ h _ f g := act_nat x a c v h f g
  unit _ _ _ h _ := act_unit x a c v h
  comp _ _ _ _ _ _ _ h g w e := act_comp x a c v h g w e

lemma ext {X Y : Simplex.{v} n}
    (ob : ∀ i, (X.ob i).val = (Y.ob i).val)
    (actions : ∀ i j m s h, HEq (X.act i j m s h) (Y.act i j m s h)) :
    X = Y := by
  have eq := funext fun i => Subtype.ext (ob i)
  cases X
  cases Y
  dsimp only at eq
  cases eq
  refine CoherentSimplex.ext_act rfl ?_
  exact heq_of_eq (funext fun i => funext fun j => funext fun m => funext fun s =>
    funext fun h => eq_of_heq (actions i j m s h))

lemma simplex_left (f : l ⟶ n) (hf : ∀ p, f.toOrderHom p ≤ a) :
    (simplex x a c v).restrict f = D.val.app _ (pull x f) := by
  apply ext
  · intro p
    exact (val_left x a (hf p)).trans (c _ (pull x f) p).symm
  intro i j m s h
  exact ((spec x a c v (admissible_image f h)).1 (hf j)).trans
    ((normal_heq _ _ _).trans (act_pull x D f h).symm)

lemma simplex_pull (f : l ⟶ n) (b : Mot.Index l)
    (hf : ∀ j, f.toOrderHom j ≤ a ↔ j ≤ b) :
    (simplex x a c v).restrict f =
      simplex (pull x f) b c (fun z => (x.map (homOfLE ((hf b).mpr le_rfl)) z).bind v) := by
  let w : Fin ((pull x f).obj b).size → Option (Fin q) :=
    fun z => (x.map (homOfLE ((hf b).mpr le_rfl)) z).bind v
  apply ext
  · intro p
    change valAt x a C q (f.toOrderHom p) = valAt (pull x f) b C q p
    simp only [valAt,hf]; rfl
  intro i j m s h
  have d := spec x a c v (admissible_image f h)
  have e := spec (pull x f) b c w h
  rcases le_or_gt j b with hj|hj
  · exact (d.1 ((hf j).mpr hj)).trans
      ((heq_of_eq (normal_pull x c f h).symm).trans (e.1 hj).symm)
  rcases le_or_gt i b with hi|hi
  · exact (d.2.1 ((hf i).mpr hi) (lt_of_not_ge (mt (hf j).mp hj.not_ge))).trans
      ((heq_of_eq (mixed_pull x a c v f b hf hi hj h).symm).trans (e.2.1 hi hj).symm)
  · exact (d.2.2 (lt_of_not_ge (mt (hf i).mp hi.not_ge))).trans (e.2.2 hi).symm


def constant (C : SSet.{v}) [C.Quasicategory] (q : ℕ) (n : SimplexCategory) :
    Simplex.{v} n where
  ob _ := ⟨power C q,MotDay.Core.powerQuasi C q⟩
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ _ _ z := goodConstant _ z
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

lemma simplex_right (f : l ⟶ n) (hf : ∀ p, a < f.toOrderHom p) :
    (simplex x a c v).restrict f = constant C q l := by
  apply ext
  · exact fun p => val_right x a (hf p)
  exact fun i j m s h => (spec x a c v (admissible_image f h)).2.2 (hf i)

lemma simplex_edge (x : Chain.{v} ⦋1⦌) (u : Fin (x.obj 0).size → Option (Fin q)) :
    HEq (edgeFunctor (simplex x 0 c u)) (Bridge.mixedEdge c u) := by
  have e := (spec x 0 c u full_adm).2.1 le_rfl (by decide)
  have aux {A B U V : SSet.{v}} (a : A = U) (b : B = V)
      {f : Family ⦋0⦌ A B} {g : Family ⦋0⦌ U V} (h : HEq f g) :
      HEq (atVertexZero f) (atVertexZero g) := by
    subst U V; cases h; rfl
  exact (aux (val_left x 0 le_rfl) (val_right x 0 (by decide)) e).trans
    (heq_of_eq (mixed_edge c x u))

def identity (r : ℕ) : Bridge.Inert r r where
  arrow := some
  pick := id
  exactFiber _ _ := Option.some.injEq _ _ |>.to_iff

lemma simplex_component (hc : Strict c) (x : Chain.{v} ⦋1⦌)
    (hx : (x.obj 0).size = 1) :
    HEq (edgeFunctor (simplex x 0 c (identity _).arrow)) (𝟙 (power C 1)) := by
  refine (simplex_edge _ _ _).trans ?_
  rw [Bridge.mixedEdge_inert c hc]
  exact heq_of_eq (show reindex C (identity (x.obj 0).size).pick = 𝟙 _ from rfl) |>.trans
    (by rw [hx])

end Cone

namespace Initial
open Cone
variable {n m : SimplexCategory} (x : Chain.{v} n) (t : Color n)
def domain : Prism.{v}.Subcomplex where
  obj _ := {z | Flat z.1 (stdSimplex.asOrderHom z.2)}
  map f _ h := flat_pull _ _ h f.unop


lemma after {a j : Mot.Index n} (ha : Cut t a) (hj : t j = 1) : a < j := by
  apply lt_of_not_ge
  intro l
  have k := (ha j).mpr l
  rw [hj] at k
  contradiction

lemma find_cut (h : ∃ i, t i = 0) : ∃ a, Cut t a := by
  let S := Finset.univ.filter (fun i => t i = 0)
  have hn : S.Nonempty := by
    obtain ⟨i,e⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  refine ⟨S.max' hn,fun i => ⟨fun e => Finset.le_max' S _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e⟩),?_⟩⟩
  intro l
  have e := (Finset.mem_filter.mp (S.max'_mem hn)).2
  exact le_antisymm ((t.monotone l).trans e.le) (Fin.zero_le _)

lemma cut_unique {a b : Mot.Index n} (ha : Cut t a) (hb : Cut t b) : a = b :=
  le_antisymm ((hb a).mp ((ha a).mpr le_rfl)) ((ha b).mp ((hb b).mpr le_rfl))

variable {D : SymmetricMonoidal.{v}} {C : SSet.{v}} [C.Quasicategory] (c : Coordinates D C)

def chart (a j : Mot.Index n) (h : a ≤ j) : Cone.Simplex.{v} n :=
  simplex x a c (q := (x.obj j).size) (x.map (homOfLE h))

lemma chart_eq_of_comp (a : Mot.Index n) {P Q : PointedArity.{v+1}}
    (u : x.obj a ⟶ P) (v : x.obj a ⟶ Q) (e : P = Q) (h : v = u ≫ eqToHom e) :
    simplex x a c (q := P.size) u = simplex x a c (q := Q.size) v := by
  subst Q
  rw [eqToHom_refl,Category.comp_id] at h
  rw [h]

lemma chart_eq (hx : Flat x t) (a : Mot.Index n) (j k : Mot.Index n)
    (hj : t j = 1) (hk : t k = 1) (l : a ≤ j) (r : a ≤ k) :
    chart x c a j l = chart x c a k r := by
  rcases le_total j k with e|e
  · obtain ⟨d,w⟩ := hx j k e hj
    apply chart_eq_of_comp x c a (x.map (homOfLE l)) (x.map (homOfLE r)) d
    rw [← w,← x.map_comp]
    rfl
  · obtain ⟨d,w⟩ := hx k j e hk
    symm
    apply chart_eq_of_comp x c a (x.map (homOfLE r)) (x.map (homOfLE l)) d
    rw [← w,← x.map_comp]
    rfl

structure Gives (Z : Cone.Simplex.{v} n) : Prop where
  left : (∀ i, t i = 0) → Z = D.val.app _ x
  right : (∀ i, t i = 1) → ∀ j, Z = constant C (x.obj j).size n
  mixed : ∀ a j (ha : Cut t a) (hj : t j = 1), Z = chart x c a j (after t ha hj).le

lemma classify :
    (∀ i, t i = 0) ∨ (∀ i, t i = 1) ∨ ∃ a j, Cut t a ∧ t j = 1 := by
  by_cases h : ∃ i, t i = 0
  · obtain ⟨a,ha⟩ := find_cut t h
    by_cases k : ∃ j, t j = 1
    · obtain ⟨j,hj⟩ := k
      exact Or.inr (Or.inr ⟨a,j,ha,hj⟩)
    · push Not at k
      exact Or.inl fun i => by specialize k i; omega
  · push Not at h
    exact Or.inr (Or.inl fun i => by specialize h i; omega)

lemma exists_simplex (hx : Flat x t) : ∃ Z, Gives x t c Z := by
  rcases classify t with hl|hr|⟨a,j,ha,hj⟩
  · refine ⟨D.val.app _ x,fun _ => rfl,?_,?_⟩
    · intro e
      have k := (hl 0).symm.trans (e 0)
      contradiction
    · intro a j ha hj
      rw [hl] at hj
      contradiction
  · refine ⟨constant C (x.obj 0).size n,?_,?_,?_⟩
    · intro e
      have k := (e 0).symm.trans (hr 0)
      contradiction
    · intro _ j
      obtain ⟨e,_⟩ := hx 0 j (Fin.zero_le _) (hr 0)
      rw [e]
    · intro a j ha hj
      exact ((after t ha (hr a)).false).elim
  · refine ⟨chart x c a j (after t ha hj).le,?_,?_,?_⟩
    · intro e
      rw [e] at hj
      contradiction
    · intro e
      exact ((after t ha (e a)).false).elim
    · intro b k hb hk
      obtain rfl := cut_unique t ha hb
      exact chart_eq x t c hx _ _ _ hj hk _ _

lemma unique {Z W : Cone.Simplex.{v} n} (h : Gives x t c Z) (k : Gives x t c W) :
    Z = W := by
  rcases classify t with l|r|⟨a,j,e,f⟩
  · rw [h.left l,k.left l]
  · rw [h.right r 0,k.right r 0]
  · rw [h.mixed a j e f,k.mixed a j e f]

lemma chart_pull (f : m ⟶ n) (a : Mot.Index n) (b j : Mot.Index m)
    (hf : ∀ i, f.toOrderHom i ≤ a ↔ i ≤ b) (hj : a ≤ f.toOrderHom j) (l : b ≤ j) :
    (chart x c a (f.toOrderHom j) hj).restrict f =
      chart (pull x f) c b j l := by
  unfold chart
  rw [simplex_pull x a c _ f b hf]
  have w : (fun z => (x.map (homOfLE ((hf b).mpr le_rfl)) z).bind (x.map (homOfLE hj))) =
      (pull x f).map (homOfLE l) := by
    change x.map (homOfLE ((hf b).mpr le_rfl)) ≫ x.map (homOfLE hj) = _
    rw [← x.map_comp]
    rfl
  erw [w]; rfl

lemma gives_pull {Z : Cone.Simplex.{v} n} (h : Gives x t c Z) (f : m ⟶ n) :
    Gives (pull x f) (t.comp f.toOrderHom) c (Z.restrict f) := by
  constructor
  · intro e
    rcases classify t with l|r|⟨a,j,ha,hj⟩
    · rw [h.left l]
      exact (NatTrans.naturality_apply D.val f.op x).symm
    · have w := (r (f.toOrderHom 0)).symm.trans (e 0)
      contradiction
    · rw [h.mixed a j ha hj]
      exact simplex_left _ _ _ _ f (fun i => (ha _).mp (e i))
  · intro e j
    rcases classify t with l|r|⟨a,k,ha,hk⟩
    · have w := (l (f.toOrderHom 0)).symm.trans (e 0)
      contradiction
    · rw [h.right r (f.toOrderHom j)]
      rfl
    · rw [h.mixed a (f.toOrderHom j) ha (e j)]
      exact simplex_right _ _ _ _ f (fun i => after t ha (e i))
  · intro b j hb hj
    obtain ⟨a,ha⟩ := find_cut t ⟨f.toOrderHom b,(hb b).mpr le_rfl⟩
    rw [h.mixed a (f.toOrderHom j) ha hj]
    exact chart_pull x c f a b j (fun i => (ha _).symm.trans (hb i)) _ _

def diagram : domain.{v}.toSSet ⟶ Categories.{v} where
  app _ := ↾fun z => (exists_simplex z.val.1 (stdSimplex.asOrderHom z.val.2) c z.property).choose
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro z
    exact unique _ _ c (exists_simplex _ _ c (flat_pull _ _ z.property f.unop)).choose_spec
      (gives_pull _ _ c (exists_simplex _ _ c z.property).choose_spec f.unop)

lemma diagram_gives (z : domain.{v}.toSSet.obj (op n)) :
    Gives z.val.1 (stdSimplex.asOrderHom z.val.2) c ((diagram c).app _ z) :=
  (exists_simplex _ _ c z.property).choose_spec

variable (H : Prism.{v} ⟶ Categories.{v}) (e : domain.ι ≫ H = diagram c)
include e

lemma extends_gives (z : Prism.{v}.obj (op n)) (h : Flat z.1 (stdSimplex.asOrderHom z.2)) :
    Gives z.1 (stdSimplex.asOrderHom z.2) c (H.app _ z) := by
  let y : domain.toSSet.obj (op n) := ⟨z,h⟩
  have w : H.app _ z = (diagram c).app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e _) y
  rw [w]
  exact diagram_gives c y

theorem left : MotKan.endpoint _ 0 ≫ H = D.val := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro y
  let z := (MotKan.endpoint Base 0).app m y
  have hz : ∀ i, stdSimplex.asOrderHom z.2 i = 0 := fun _ => rfl
  have flat : Flat z.1 (stdSimplex.asOrderHom z.2) := by
    intro i j l h
    rw [hz] at h
    contradiction
  exact (extends_gives c H e z flat).left hz


abbrev target (H : Prism.{v} ⟶ Categories.{v}) : MonoidalDiagram.{v} :=
  MotKan.endpoint _ 1 ≫ H

lemma right_vertex (y : Chain.{v} ⦋0⦌) :
    (target H).app _ y = constant C (y.obj 0).size ⦋0⦌ := by
  let z := (MotKan.endpoint Base 1).app _ y
  have flat : Flat z.1 (stdSimplex.asOrderHom z.2) := by
    intro i j l _
    have eq : i = j := Subsingleton.elim (α := Fin 1) i j
    subst j
    refine ⟨rfl,?_⟩
    exact y.map_id i
  exact (extends_gives c H e z flat).right (fun _ => rfl) 0

lemma objects (y : Chain.{v} n) (i : Mot.Index n) :
    (((target H).app _ y).ob i).val = power C (y.obj i).size := by
  let f := SimplexCategory.const ⦋0⦌ n i
  have w := (NatTrans.naturality_apply (target H) f.op y).symm.trans
    (right_vertex c H e (pull y f))
  exact congrArg underlying w

def onePoint : Prism.{v}.obj (op ⦋1⦌) :=
  ((SSet.const (X := 𝟙_ SSet) (nerveEquiv.symm (⟨1⟩ : PointedArity.{v+1}))).app _ PUnit.unit,
    stdSimplex.objEquiv.symm (𝟙 _))

lemma atOne_id (hc : Strict c) : HEq (edgeFunctor (atOne H)) (𝟙 (power C 1)) := by
  let z := onePoint.{v}
  have flat : Flat z.1 (stdSimplex.asOrderHom z.2) := by
    intro i j l _
    exact ⟨rfl,rfl⟩
  have ha : Cut (stdSimplex.asOrderHom z.2) 0 := by
    intro i
    change i = 0 ↔ i ≤ 0
    exact le_bot_iff.symm
  have w := (extends_gives c H e z flat).mixed 0 1 ha rfl
  change HEq (edgeFunctor (H.app _ z)) _
  rw [w]
  exact simplex_component c hc z.1 rfl

omit e in
lemma realizes_identity {A B W : SSet.{v}} {z : Relations.Arrow Categories.{v}}
    (l : (z.ob 0).val = A) (r : (z.ob 1).val = B) (a : A = W) (b : B = W)
    (h : HEq (edgeFunctor z) (𝟙 W)) :
    Monoidal.Realizes z ((eqToIso a).hom ≫ (eqToIso b).inv) := by
  subst A B W
  refine ⟨rfl,rfl,?_⟩
  have aux {X Y : SSet.{v}} (f : X ⟶ Y) (e : Y = X) (hf : HEq f (𝟙 X)) :
      eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y) =
        (eqToIso (rfl : X = X)).hom ≫ (eqToIso e).inv := by
    subst Y
    rw [eq_of_heq hf]
    simp
  exact aux _ _ h

lemma edge (hc : Strict c) :
    Monoidal.Realizes (atOne H) ((coord c 1).hom ≫
      (eqToIso (objects c H e (nerveEquiv.symm ⟨1⟩) 0)).inv) := by
  apply realizes_identity _ _ _ _ (atOne_id c H e hc)
  · let g := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
    have w := (NatTrans.naturality_apply H g.op onePoint).symm
    have l : underlying (H.app _ (Prism.map g.op onePoint)) = value D.val 1 := by
      rw [← left c H e]
      rfl
    exact (congrArg underlying w).trans l
  · let g := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
    exact congrArg underlying (NatTrans.naturality_apply H g.op onePoint).symm

end Initial

namespace Tests
open Cone Initial
variable {n m : SimplexCategory} {i j k : Mot.Index n} {s t : Mot.Flag n m}

def merge (s t : Mot.Flag n m) : Mot.Flag n m := fun z => s z ∪ t z

lemma merge_ok (h : Admissible i j s) (g : Admissible j k t) :
    Admissible i k (merge s t) := by
  refine ⟨fun _ _ l => Set.union_subset_union (h.1 l) (g.1 l),fun z =>
    ⟨Or.inl (h.2 z).1,Or.inr (g.2 z).2.1,?_⟩⟩
  rintro a (ha|ha)
  · obtain ⟨l,r⟩ := (h.2 z).2.2 ha
    exact ⟨l,r.trans (ordered g)⟩
  · obtain ⟨l,r⟩ := (g.2 z).2.2 ha
    exact ⟨(ordered h).trans l,r⟩

def first (n : SimplexCategory) : ⦋1⦌ ⟶ ⦋n.len+1⦌ :=
  SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)

def shift (n : SimplexCategory) : n ⟶ ⦋n.len+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.succ,fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

def toZero (m : SimplexCategory) : m ⟶ ⦋0⦌ := SimplexCategory.const m ⦋0⦌ 0

def firstFlag (n m : SimplexCategory) : Mot.Flag ⦋n.len+1⦌ m :=
  imageFlag (first n) (full ∘ (toZero m).toOrderHom)

lemma first_ok (n m : SimplexCategory) :
    Admissible (0 : Mot.Index ⦋n.len+1⦌) 1 (firstFlag n m) :=
  admissible_image (first n) (show Admissible 0 1 (full ∘ (toZero m).toOrderHom) from
    ⟨monotone_const,fun _ => full_adm.2 0⟩)

lemma test_ok (h : Admissible 0 j s) :
    Admissible (0 : Mot.Index ⦋n.len+1⦌) j.succ
      (merge (firstFlag n m) (imageFlag (shift n) s)) :=
  merge_ok (first_ok n m) (admissible_image (shift n) h)

lemma first_act (Z : Cone.Simplex.{v} ⦋n.len+1⦌) :
    Z.act 0 1 m _ (first_ok n m) =
      CartesianMonoidalCategory.snd _ _ ≫ edgeFunctor (Z.restrict (first n)) := by
  let W := Z.restrict (first n)
  have w : Admissible 0 1 (full ∘ (toZero m).toOrderHom) :=
    ⟨monotone_const,fun _ => full_adm.2 0⟩
  refine (W.natural _ _ _ _ full_adm _ (toZero m) w).trans ?_
  unfold edgeFunctor
  rw [← Category.assoc]
  congr 1

lemma long_act (Z : Cone.Simplex.{v} ⦋n.len+1⦌) (h : Admissible 0 j s) :
    Z.act 0 j.succ m _ (test_ok h) =
      (stdSimplex.obj m ◁ edgeFunctor (Z.restrict (first n))) ≫
        (Z.restrict (shift n)).act 0 j m s h := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro y
  let α := stdSimplex.objEquiv y.1
  have g : Admissible 0 j (s ∘ α.toOrderHom) :=
    ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
  have w := Z.comp 0 1 j.succ l.unop _ _ _ (first_ok n l.unop)
    (admissible_image (shift n) g) (test_ok g) (fun _ => rfl) y.2
  rw [first_act] at w
  have d := Z.natural _ _ _ _ (test_ok h) _ α (test_ok g)
  have b := (Z.restrict (shift n)).natural _ _ _ _ h _ α g
  change run (Z.act _ _ _ _ (test_ok g)) y.2 =
    run ((Z.restrict (shift n)).act _ _ _ _ g)
      ((edgeFunctor (Z.restrict (first n))).app l y.2) at w
  erw [d,b] at w
  have z : stdSimplex.objEquiv.{v}.symm (𝟙 _ ≫ α) = y.1 := by
    rw [Category.id_comp]
    exact stdSimplex.objEquiv.symm_apply_apply _
  change (Z.act _ _ _ _ (test_ok h)).app l
    (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),y.2) =
    ((Z.restrict (shift n)).act _ _ _ _ h).app l
      (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),(edgeFunctor (Z.restrict (first n))).app l y.2) at w
  rw [z] at w
  exact w

variable (x : Chain.{v} n) {r : ℕ} (u : Fin r → Option (Fin (x.obj 0).size))
lemma shift_prepend : Initial.Prism.map (shift n).op (prepend x u) =
    (MotKan.endpoint Base 1).app _ x := by
  apply Prod.ext
  · rfl
  · rfl

variable {D : SymmetricMonoidal.{v}} {C : SSet.{v}} [C.Quasicategory] (c : Coordinates D C)
    (H : Initial.Prism.{v} ⟶ Categories.{v}) (e : domain.ι ≫ H = diagram c)

abbrev probe := H.app _ (prepend x u)

lemma probe_right : (probe x u H).restrict (shift n) = (target H).app _ x := by
  have w := (NatTrans.naturality_apply H (shift n).op (prepend x u)).symm
  rw [shift_prepend] at w
  exact w

include e in
lemma probe_left :
    (probe x u H).restrict (first n) =
      simplex (Initial.Prism.map (first n).op (prepend x u)).1 0 c u := by
  let z := Initial.Prism.map (first n).op (prepend x u)
  have flat : Flat z.1 (stdSimplex.asOrderHom z.2) := by
    intro i j l h
    have w : i = 1 := by
      fin_cases i
      · exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) h)
      · rfl
    have d : j = i := le_antisymm (by rw [w]; exact Fin.le_last _) l
    subst j
    exact ⟨rfl,z.1.map_id i⟩
  have ha : Initial.Cut (stdSimplex.asOrderHom z.2) 0 := by
    intro i
    fin_cases i
    · exact iff_of_true rfl le_rfl
    · exact iff_of_false (show (1 : Fin 2) ≠ 0 by decide) (show ¬(1 : Fin 2) ≤ 0 by decide)
  have h := (extends_gives c H e z flat).mixed 0 1 ha rfl
  exact (NatTrans.naturality_apply H (first n).op (prepend x u)).symm.trans h

include e in
lemma probe_edge :
    HEq (edgeFunctor ((probe x u H).restrict (first n))) (Bridge.mixedEdge c u) := by
  rw [probe_left x u c H e]
  exact simplex_edge _ _ _

lemma transport_comp {A B L A' B' L' : SSet.{v}} (a : A = A') (b : B = B') (d : L = L')
    {f : A ⟶ B} {g : Family m B L} {f' : A' ⟶ B'} {g' : Family m B' L'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq ((stdSimplex.obj m ◁ f) ≫ g) ((stdSimplex.obj m ◁ f') ≫ g') := by
  subst A' B' L'
  cases hf; cases hg; rfl

include e in
lemma probe_comp (h : Admissible 0 j s)
    {f : Family m (power C (x.obj 0).size) (power C (x.obj j).size)}
    (hf : HEq (((target H).app _ x).act 0 j m s h) f) :
    HEq ((probe x u H).act _ _ _ _ (test_ok h))
      ((stdSimplex.obj m ◁ Bridge.mixedEdge c u) ≫ f) := by
  have a : ((probe x u H).ob 0).val = power C r := by
    change (((probe x u H).restrict (first n)).ob 0).val = _
    rw [probe_left x u c H e]
    rfl
  have b (p : Mot.Index n) :
      (((probe x u H).restrict (shift n)).ob p).val = power C (x.obj p).size := by
    rw [probe_right]
    exact objects c H e x p
  refine (heq_of_eq (long_act (probe x u H) h)).trans ?_
  refine transport_comp a (b 0) (b j) (probe_edge x u c H e) ?_
  rw [probe_right]
  exact hf


/-- Test pairs of mixed chains, on flags which cut at the first right vertex.
The comparison can be tested without mentioning right-hand operations. -/
def Stable (C : SSet.{v}) (H : Initial.Prism.{v} ⟶ Categories.{v}) : Prop :=
  ∀ n (x : Chain.{v} n) j (l : 0 ≤ j) m (s : Mot.Flag n m) (h : Admissible 0 j s)
    (o : Fin (x.obj j).size) r (u v : Bridge.Inert r (x.obj 0).size),
    Bridge.Same (x.map (homOfLE l)) o u.arrow v.arrow →
    ∃ f g : Family m (power C r) (power C (x.obj j).size),
      HEq ((probe x u.arrow H).act _ _ _ _ (test_ok h)) f ∧
      HEq ((probe x v.arrow H).act _ _ _ _ (test_ok h)) g ∧
      f ≫ entry C _ o = g ≫ entry C _ o

def Respects (i j : Mot.Index n) (l : i ≤ j) (h : Admissible i j s) : Prop :=
  ∃ f : Family m (power C (x.obj i).size) (power C (x.obj j).size),
    HEq (((target H).app _ x).act i j m s h) f ∧
    ∀ o r (u v : Bridge.Inert r (x.obj i).size),
      Bridge.Same (x.map (homOfLE l)) o u.arrow v.arrow →
      (stdSimplex.obj m ◁ Bridge.mixedEdge c u.arrow) ≫ f ≫ entry C _ o =
      (stdSimplex.obj m ◁ Bridge.mixedEdge c v.arrow) ≫ f ≫ entry C _ o

include e in
lemma respects_zero (hs : Stable C H) (h : Admissible 0 j s) :
    Respects x c H 0 j (Fin.zero_le _) h := by
  obtain ⟨f,hf⟩ := asFamily (objects c H e x 0).symm (objects c H e x j).symm
    (((target H).app _ x).act 0 j m s h)
  refine ⟨f,hf.symm,?_⟩
  intro o r u v hu
  obtain ⟨p,q,hp,hq,eq⟩ := hs _ x j _ m s h o r u v hu
  have a := eq_of_heq (hp.symm.trans (probe_comp x u.arrow c H e h hf.symm))
  have b := eq_of_heq (hq.symm.trans (probe_comp x v.arrow c H e h hf.symm))
  rw [a,b,Category.assoc,Category.assoc] at eq
  exact eq

def clamp (i : Mot.Index n) : n ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun p => max i p,fun _ _ e => max_le_max le_rfl e⟩

lemma clamp_image (h : Admissible i j s) :
    imageFlag (clamp i) (fun z => insert 0 (s z)) = s := by
  funext z
  apply Set.ext
  intro p
  have fix (q) (hq : q ∈ s z) : (clamp i).toOrderHom q = q :=
    max_eq_right ((h.2 z).2.2 hq).1
  constructor
  · rintro ⟨q,rfl|hq,rfl⟩
    · change max i 0 ∈ s z
      rw [max_eq_left (Fin.zero_le _)]
      exact (h.2 z).1
    · rw [fix q hq]
      exact hq
  · exact fun hp => ⟨p,Or.inr hp,fix p hp⟩

omit [C.Quasicategory] in
lemma respects_pull (f : n ⟶ n) {p q : Mot.Index n} (l : p ≤ q)
    (h : Admissible p q s) (e : Respects (pull x f) c H p q l h) :
    Respects x c H _ _ (f.toOrderHom.monotone l) (admissible_image f h) := by
  obtain ⟨g,hg,w⟩ := e
  refine ⟨g,?_,w⟩
  refine HEq.trans ?_ hg
  change HEq _ (((target H).app _ (Base.map f.op x)).act p q m s h)
  erw [NatTrans.naturality_apply (target H) f.op x]
  rfl

include e in
lemma respects (hs : Stable C H) (l : i ≤ j) (h : Admissible i j s) :
    Respects x c H i j l h := by
  have g : Admissible 0 j (fun z => insert 0 (s z)) := by
    refine ⟨fun _ _ e => Set.insert_subset_insert (h.1 e),fun z =>
      ⟨Or.inl rfl,Or.inr (h.2 z).2.1,?_⟩⟩
    rintro p (rfl|hp)
    · exact ⟨le_rfl,Fin.zero_le _⟩
    · exact ⟨Fin.zero_le _,((h.2 z).2.2 hp).2⟩
  have w := respects_pull x c H (clamp i) _ g (respects_zero _ c H e hs g)
  have aux {a b : Mot.Index n} {t : Mot.Flag n m} (k : a ≤ b) (u : Admissible a b t)
      (d : Respects x c H a b k u) (da : a = i) (db : b = j) (dt : t = s) :
      Respects x c H i j l h := by
    subst a b t
    exact d
  exact aux _ _ w (max_eq_left (Fin.zero_le _)) (max_eq_right l) (clamp_image h)


/-- Prescribed values on the right projection edges. -/
def Projects (C : SSet.{v}) (H : Initial.Prism.{v} ⟶ Categories.{v}) : Prop :=
  ∀ r (i : Fin r), HEq (edgeFunctor (Mot.arrow (target H) r i))
    (collect fun _ : Fin 1 => entry C r i)

lemma normalize {A B U V W Y : SSet.{v}} (a : A = U) (b : B = V)
    (d : U = W) (e : V = Y) {f : A ⟶ B} {g : W ⟶ Y} (h : HEq f g) :
    (eqToIso d).inv ≫ (eqToHom a.symm ≫ f ≫ eqToHom b) ≫ (eqToIso e).hom = g := by
  subst U V W Y
  cases h
  simp

include e in
def model (hc : Strict c) (hp : Projects C H) (hs : Stable C H) :
    Comparison.Model D c where
  G := target H
  H := H
  left := Initial.left c H e
  right := rfl
  objects _ y := Initial.objects c H e y
  projections r i := by
    let p := (nerve.edgeMk (inert.{v+1} r i)).map (target H)
    have w := normalize (congrArg underlying p.src_eq) (congrArg underlying p.tgt_eq)
      (objects c H e (nerveEquiv.symm ⟨r⟩) 0) (objects c H e (nerveEquiv.symm ⟨1⟩) 0)
      (hp r i)
    exact congrArg (· ≫ entry C 1 0) w
  edge := Initial.edge c H e hc
  cuts _ y _ _ l _ _ w := respects y c H e hs l w

theorem of_extension (build :
    ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
      Strict c → ∃ H : Initial.Prism.{v} ⟶ Categories.{v},
        domain.ι ≫ H = diagram c ∧ Projects C H ∧ Stable C H) :
    (∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v})
      (c : Coordinates D C), Strict c → Nonempty (Comparison.Model D c)) := by
  intro C _ D c hc
  obtain ⟨H,e,hp,hs⟩ := build C D c hc
  exact ⟨model c H e hc hp hs⟩

end Tests
end GeoVolumeTwo.MotDayFiberRectification

namespace GeoVolumeTwo.MotDayFiberRectification.Bridge
open Mot MotDay.Core MotDay.Operations MotDayPowerTransport Mot.SmallCategories
open MonoidalClosed MotMappingCore.LongHom

variable {p q : ℕ} (φ : Fin p → Option (Fin q)) (o : Fin q)
  {C : SSet.{v}} {D : SymmetricMonoidal.{v}} (c : Coordinates D C)


lemma position_injective : Function.Injective (position φ o) := by
  intro i j e
  exact Option.some.inj ((project_position φ o i).symm.trans
    ((congrArg (project φ o) e).trans (project_position φ o j)))

lemma output_inclusion (j : Fin (arity φ o)) :
    output (inclusion φ o) (position φ o j) = inert.{v+1} (arity φ o) j := by
  funext i
  simp [output,inclusion,inert,(position_injective φ o).eq_iff]

def sectionMap := mixedEdge c (inclusion φ o)

lemma section_entry (hc : Strict c) (j : Fin (arity φ o)) :
    sectionMap φ o c ≫ entry C p (position φ o j) = entry C _ j := by
  change toOne c (output (inclusion φ o) (position φ o j)) = _
  rw [output_inclusion]
  have h := hc _ j
  rw [Category.assoc,Category.assoc] at h
  exact h

lemma map_collect {A B L : SSet.{v}} (f : A ⟶ B) (g : Fin p → (B ⟶ L)) :
    f ≫ collect g = collect (fun i => f ≫ g i) := rfl

lemma section_select (hc : Strict c) : sectionMap φ o c ≫ select C φ o = 𝟙 _ := by
  change sectionMap φ o c ≫ collect (fun j => entry C p (position φ o j)) = _
  rw [map_collect,funext (section_entry φ o c hc)]
  rfl

lemma inert_slot (i : Fin p) :
    toOne c (output (fun j => (inclusion (inert.{v+1} p i) 0 j).bind
      (inert.{v+1} p i)) 0) =
    sectionMap (inert.{v+1} p i) 0 c ≫ entry C p i := by
  have e : output (fun j => (inclusion (inert.{v+1} p i) 0 j).bind
      (inert.{v+1} p i)) 0 = output (inclusion (inert.{v+1} p i) 0) i := by
    funext j
    simp [output,inclusion,inert]
  rw [e]
  rfl

variable {A B T : SSet.{v}} {m : SimplexCategory}
abbrev Ops (A B : SSet.{v}) := (core (Mapping A B)).toSSet

def pre (f : A ⟶ B) (C : SSet.{v}) : Ops B C ⟶ Ops A C :=
  induced ((MonoidalClosed.pre f).app C)

lemma family_pre (f : A ⟶ B) (z : (Ops B C).obj (op m)) :
    family ((pre f C).app _ z).val = (SSet.stdSimplex.obj m ◁ f) ≫ family z.val := by
  have e : SSet.yonedaEquiv.symm (((MonoidalClosed.pre f).app C).app _ z.val) =
      SSet.yonedaEquiv.symm z.val ≫ (MonoidalClosed.pre f).app C := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change family (((MonoidalClosed.pre f).app C).app _ z.val) = _
  rw [family,family,e,uncurry_pre_app,← Category.assoc,← Category.assoc,
    BraidedCategory.braiding_naturality_right]

def Local (f : T ⟶ Ops (power C p) C) : Prop :=
  ∀ m (z : T.obj (op m)), Invariant φ o (family (f.app _ z).val)

lemma pre_local (g : T ⟶ Ops (power C (arity φ o)) C) :
    Local φ o (g ≫ pre (select C φ o) C) := by
  intro m z
  exact (family_pre (select C φ o) (g.app _ z)).symm ▸
    invariant_of_factor φ o (family (g.app _ z).val)

lemma pre_cancel (f : A ⟶ B) (g : B ⟶ A) (e : f ≫ g = 𝟙 _) :
    pre g C ≫ pre f C = 𝟙 _ := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Function.LeftInverse.injective (@encode_family A C l.unop)
  change family ((pre f C).app _ ((pre g C).app _ z)).val = family z.val
  rw [family_pre,family_pre,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,e,
    MonoidalCategory.whiskerLeft_id,Category.id_comp]

lemma recover (hc : Strict c) (f : T ⟶ Ops (power C p) C) (hf : Local φ o f) :
    f ≫ pre (sectionMap φ o c) C ≫ pre (select C φ o) C = f := by
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Function.LeftInverse.injective (@encode_family (power C p) C l.unop)
  change family ((pre (select C φ o) C).app _ ((pre (sectionMap φ o c) C).app _
    (f.app _ z))).val = family (f.app _ z).val
  obtain ⟨g,e⟩ := invariant_factor φ o (baseVertex c) (hf l.unop z)
  rw [family_pre,family_pre,e,← Category.assoc (SSet.stdSimplex.obj _ ◁ sectionMap φ o c),
    ← MonoidalCategory.whiskerLeft_comp,section_select φ o c hc,
    MonoidalCategory.whiskerLeft_id,Category.id_comp]


variable {n : SimplexCategory} {a i b : Mot.Index n}

/-- Extension with uncompressed right boundary data. The section is the
actual mixed edge into the first right object, including on empty fibers. -/
theorem fillOperation [C.Quasicategory] (hc : Strict c) (ha : a < i) (hb : i < b)
    (z : (outerBox a b i : SSet) ⟶ Ops (power C (arity φ o)) C)
    (f : (boundary i b : SSet) ⟶ Ops (power C p) C)
    (hf : Local φ o f)
    (agree : prefixBoundary ha ≫ z = f ≫ pre (sectionMap φ o c) C) :
    ∃ (w : cube a b ⟶ Ops (power C (arity φ o)) C)
      (g : cube i b ⟶ Ops (power C p) C),
      (outerBox a b i).ι ≫ w = z ∧ (boundary i b).ι ≫ g = f ∧
      addLeft ha ≫ w = g ≫ pre (sectionMap φ o c) C ∧ Local φ o g := by
  obtain ⟨w,d,hw,hd,he⟩ := fillSlot ha hb z _ agree
  refine ⟨w,d ≫ pre (select C φ o) C,hw,?_,?_,pre_local φ o d⟩
  · rw [← Category.assoc,hd,Category.assoc,recover φ o c hc f hf]
  · rw [he,Category.assoc,pre_cancel _ _ (section_select φ o c hc),Category.comp_id]

end GeoVolumeTwo.MotDayFiberRectification.Bridge

namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Comparison Cone Initial Tests MotDayPowerTransport MotDay.Operations SSet
variable {n m l : SimplexCategory}
variable {x : Chain.{v} n} {z : Piece.{v} m} {α : m ⟶ n}
lemma Fits.post (f : n ⟶ l) (y : Chain.{v} l) (h : Fits (pull y f) z α) :
    Fits y z (α ≫ f) :=
  fun k g hg => h k g hg

lemma fits_id (z : Piece.{v} m) : Fits z.1 z (𝟙 m) := fun _ _ _ => rfl

lemma fits_agree {β : m ⟶ n} (h : Fits x z α) (d : Agree z α β) : Fits x z β := by
  intro k g hg
  have w : g ≫ α = g ≫ β := by
    ext i
    exact congrArg Fin.val (d _ (hg i))
  rw [← w]
  exact h _ _ hg

def Frame.restrict (F : Frame x) (f : l ⟶ n) : Frame (pull x f) where
  get _ z α h := F.get _ z (α ≫ f) (Fits.post f x h)
  labels _ _ _ _ _ _ e := F.labels _ _ _ _ _ _ fun j hj => congrArg f.toOrderHom (e j hj)
  nat k z α h m g := F.nat k z (α ≫ f) (Fits.post f x h) m g

lemma Frame.ext {a b : Frame x} (e : ∀ m z α h, a.get m z α h = b.get m z α h) : a = b := by
  have w : a.get = b.get := funext fun m => funext fun z => funext fun α => funext fun h => e m z α h
  cases a; cases b; dsimp only at w; cases w; rfl

abbrev Total (n : SimplexCategory) := Σ x : Chain.{v} n, Frame x

def space : SSet.{v+1} where
  obj n := Total.{v} n.unop
  map f := ↾fun z => ⟨pull z.1 f.unop,z.2.restrict f.unop⟩
  map_id := by
    intro k
    apply ConcreteCategory.hom_ext
    rintro ⟨y,F⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    change F.restrict (𝟙 _) = F
    refine Frame.ext ?_
    intro m z α h
    exact F.labels m z (α ≫ 𝟙 _) α _ h (fun _ _ => rfl)
  map_comp := by intros; rfl

def forget : space.{v} ⟶ Base.{v} where
  app _ := ↾fun z => z.1
  naturality _ _ _ := rfl

variable {C : SSet.{v}} [C.Quasicategory] {D : SymmetricMonoidal.{v}} (c : Coordinates D C)

/-- Conditions on one frame which global evaluation must retain. -/
structure Valid (x : Chain.{v} n) (F : Frame x) : Prop where
  fixed : ∀ m (z : Piece.{v} m) α h (hz : Flat z.1 (stdSimplex.asOrderHom z.2)),
    F.get m z α h = (diagram c).app _ ⟨z,hz⟩
  projections : ∀ p (i : Fin p) (α : ⦋1⦌ ⟶ n) h,
    HEq (edgeFunctor (F.get _ ((MotKan.endpoint Base 1).app _
      (nerve.edgeMk (inert.{v+1} p i)).edge) α h))
      (collect fun _ : Fin 1 => entry C p i)
  stable : ∀ k (y : Chain.{v} k) j (l : 0 ≤ j) m (s : Mot.Flag k m) (h : Admissible 0 j s)
    (o : Fin (y.obj j).size) r (u v : Bridge.Inert r (y.obj 0).size)
    (α : ⦋k.len+1⦌ ⟶ n) (hu : Fits x (prepend y u.arrow) α) (hv : Fits x (prepend y v.arrow) α),
    Bridge.Same (y.map (homOfLE l)) o u.arrow v.arrow →
    ∃ f g : Family m (power C r) (power C (y.obj j).size),
      HEq ((F.get _ _ α hu).act _ _ _ _ (test_ok h)) f ∧
      HEq ((F.get _ _ α hv).act _ _ _ _ (test_ok h)) g ∧
      f ≫ entry C _ o = g ≫ entry C _ o

lemma Valid.restrict {F : Frame x} (h : Valid c x F) (f : l ⟶ n) :
    Valid c (pull x f) (F.restrict f) where
  fixed m z α d hz := h.fixed m z (α ≫ f) (Fits.post f x d) hz
  projections p i α d := h.projections p i (α ≫ f) (Fits.post f x d)
  stable k y j l m s w o r u v α hu hv := h.stable k y j l m s w o r u v (α ≫ f)
    (Fits.post f x hu) (Fits.post f x hv)

def valid : space.{v}.Subcomplex where
  obj _ := {z | Valid c z.1 z.2}
  map f _ h := Valid.restrict c h f.unop

structure Choice where
  frame : ∀ n (x : Chain.{v} n), Frame x
  ok : ∀ n x, Valid c x (frame n x)
  nat : ∀ n (x : Chain.{v} n) m (f : m ⟶ n),
    frame m (pull x f) = (frame n x).restrict f

lemma choose_of_section (d : Base.{v} ⟶ space.{v}) (hd : d ≫ forget = 𝟙 _)
    (ok : ∀ n y, d.app (op n) y ∈ (valid c).obj (op n)) : Nonempty (Choice c) := by
  have aux (n) (x : Chain.{v} n) : ∃ F : Frame x, d.app (op n) x = (⟨x,F⟩ : Total n) := by
    have e : (d.app (op n) x).1 = x := congrArg (fun p : Base ⟶ Base => p.app (op n) x) hd
    generalize d.app (op n) x = z at *
    obtain ⟨y,f⟩ := z
    change y = x at e
    subst y
    exact ⟨f,rfl⟩
  choose F h using aux
  refine ⟨F,?_,?_⟩
  · intro n x
    have e := ok n x
    rw [h] at e
    exact e
  intro n x m f
  have eq : d.app _ (pull x f) = space.map f.op (d.app _ x) :=
    NatTrans.naturality_apply d f.op x
  rw [h,h] at eq
  exact eq_of_heq (Sigma.mk.inj eq).2

variable (d : Choice c)

def evaluate : Initial.Prism.{v} ⟶ Categories.{v} where
  app m := ↾fun z => (d.frame m.unop z.1).get _ z (𝟙 _) (fits_id z)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro z
    let w := Initial.Prism.map f z
    change (d.frame _ (pull z.1 f.unop)).get _ w (𝟙 _) (fits_id w) = _
    have e := d.nat _ z.1 _ f.unop
    erw [e]
    exact (d.frame _ z.1).nat _ z (𝟙 _) (fits_id z) _ f.unop

lemma evaluate_fixed : domain.ι ≫ evaluate c d = diagram c := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  exact (d.ok _ z.val.1).fixed _ z.val (𝟙 _) (fits_id _) z.property

lemma evaluate_projects : Projects C (evaluate c d) := by
  intro p i
  let z := (MotKan.endpoint Base 1).app _ (nerve.edgeMk (inert.{v+1} p i)).edge
  exact (d.ok _ z.1).projections p i (𝟙 _) (fits_id z)



variable (y : Chain.{v} n) {r : ℕ} (u : Fin r → Option (Fin (y.obj 0).size))

lemma agree_prepend : Agree (prepend y u) (𝟙 _) (lower n ≫ shift n) := by
  intro j hj
  have e : j ≠ 0 := by
    rintro rfl
    exact (show (0 : Fin 2) ≠ 1 by decide) hj
  apply Fin.ext
  change j.val = j.val - 1 + 1
  have h : j.val ≠ 0 := fun eq => e (Fin.ext eq)
  omega

lemma fits_prepend : Fits y (prepend y u) (lower n) := by
  have h := fits_agree (fits_id _) (agree_prepend y u)
  intro l g hg
  exact h l g hg

lemma read_prepend :
    probe y u (evaluate c d) =
      (d.frame _ y).get _ (prepend y u) (lower n) (fits_prepend y u) := by
  let z := prepend y u
  have w := (d.frame _ z.1).labels _ z (𝟙 _) (lower n ≫ shift n) (fits_id _)
    (fits_agree (fits_id _) (agree_prepend y u)) (agree_prepend y u)
  refine w.trans ?_
  have eq : d.frame _ y = (d.frame _ z.1).restrict (shift n) :=
    d.nat _ z.1 _ (shift n)
  rw [eq]
  rfl

lemma evaluate_stable : Stable C (evaluate c d) := by
  intro k y j l m s h o r u v w
  rw [read_prepend,read_prepend]
  exact (d.ok k y).stable _ y j l m s h o r u v (lower k)
    (fits_prepend y u.arrow) (fits_prepend y v.arrow) w

open HomotopicalAlgebra

/-- A strengthening of frame validity may be used to keep extra
induction invariants on the prescribed boundary. -/
theorem section_of_boundary (R : space.{v}.Subcomplex) (good : R ≤ valid c)
    (fill : Mot.Kan.BoundaryTest (R.ι ≫ forget)) :
    Nonempty (Choice c) := by
  have h := (MotKan.boundary _).mp fill
  have : HasLiftingProperty (initial.to Base) (R.ι ≫ forget) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to R.toSSet) (initial.to Base) (R.ι ≫ forget) (𝟙 Base) :=
    ⟨by simp⟩
  apply choose_of_section c (sq.lift ≫ R.ι) (by rw [Category.assoc,sq.fac_right])
  intro n z
  exact good _ (sq.lift.app (op n) z).property

theorem of_boundary (build :
    ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
      Strict c → ∃ R : space.{v}.Subcomplex, R ≤ valid c ∧
        Mot.Kan.BoundaryTest (R.ι ≫ forget)) :
    (∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v})
      (c : Coordinates D C), Strict c → Nonempty (Comparison.Model D c)) := by
  apply of_extension
  intro C _ D c hc
  obtain ⟨R,hR,h⟩ := build C D c hc
  obtain ⟨d⟩ := section_of_boundary c R hR h
  exact ⟨evaluate c d,evaluate_fixed c d,evaluate_projects c d,evaluate_stable c d⟩


namespace Constant

variable {P : PointedArity.{v+1}} {k : SimplexCategory}

lemma flat (h : Fits (chain P n) z α) :
    Flat z.1 (stdSimplex.asOrderHom z.2) := by
  intro i j l hi
  let f : ⦋1⦌ ⟶ m := SimplexCategory.mkOfLe i j l
  have right : ∀ p, OnRight z (f.toOrderHom p) := by
    intro p
    fin_cases p
    · exact hi
    · have w := (stdSimplex.asOrderHom z.2).monotone l
      rw [hi] at w
      exact le_antisymm (Fin.le_last _) w
  have w : pull z.1 f = chain P ⦋1⦌ := h _ f right
  have aux (y : Chain.{v} ⦋1⦌) (e : y = chain P ⦋1⦌) :
      ∃ d : y.obj 0 = y.obj 1, y.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
        eqToHom d := by
    subst y
    exact ⟨rfl,rfl⟩
  exact aux _ w

def frame (P : PointedArity.{v+1}) (n : SimplexCategory) : Frame (chain P n) where
  get _ z _ h := (diagram c).app _ ⟨z,flat h⟩
  labels _ _ _ _ _ _ _ := rfl
  nat m z α h l f := by
    let w : domain.{v}.toSSet.obj (op m) := ⟨z,flat h⟩
    exact NatTrans.naturality_apply (diagram c) f.op w

lemma right_chain (h : Fits (chain P n) z α) (d : ∀ i, OnRight z i) :
    z.1 = chain P m := h _ (𝟙 m) d

lemma prepend_chain (y : Chain.{v} k) {r : ℕ} (u : Fin r → Option (Fin (y.obj 0).size))
    (α : ⦋k.len+1⦌ ⟶ n) (h : Fits (chain P n) (prepend y u) α) : y = chain P k :=
  h k (shift k) (fun _ => rfl)

lemma projected (p : ℕ) (i : Fin p) (α : ⦋1⦌ ⟶ n)
    (h : Fits (chain P n) ((MotKan.endpoint Base 1).app _
      (nerve.edgeMk (inert.{v+1} p i)).edge) α) :
    HEq (edgeFunctor ((frame c P n).get _ _ _ h))
      (collect fun _ : Fin 1 => entry C p i) := by
  have hp : p = 1 := by
    obtain ⟨d,_⟩ := flat h 0 1 (by decide) rfl
    exact congrArg PointedArity.size d
  subst p
  have w := (diagram_gives c ⟨_,flat h⟩).right (fun _ => rfl) 0
  unfold frame
  dsimp only
  erw [w]
  apply heq_of_eq
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro b
  funext j
  exact congrArg b (Subsingleton.elim (α := Fin 1) j i)

lemma probe_eq (r : ℕ) (u : Fin r → Option (Fin P.size))
    (α : ⦋k.len+1⦌ ⟶ n) (h : Fits (chain P n) (prepend (chain P k) u) α) :
    (frame c P n).get _ _ _ h =
      simplex (prepend (chain P k) u).1 0 c u := by
  let w := prepend (chain P k) u
  have l : Initial.Cut (stdSimplex.asOrderHom w.2) 0 := by
    intro i
    change (if i.val ≤ 0 then (0 : Fin 2) else 1) = 0 ↔ i ≤ 0
    simp
  exact (diagram_gives c ⟨_,flat h⟩).mixed 0 1 l rfl

lemma probe_value (r : ℕ) (u : Fin r → Option (Fin P.size))
    (α : ⦋k.len+1⦌ ⟶ n) (h : Fits (chain P n) (prepend (chain P k) u) α)
    {j : Mot.Index k} {s : Mot.Flag k m} (g : Admissible 0 j s) :
    HEq (((frame c P n).get _ _ _ h).act _ _ _ _ (test_ok g))
      (CartesianMonoidalCategory.snd (stdSimplex.obj m) _ ≫ Bridge.mixedEdge c u) := by
  let Z := (frame c P n).get _ _ _ h
  have l : Z.restrict (first k) =
      simplex (pull (prepend (chain P k) u).1 (first k)) 0 c u := by
    unfold Z
    rw [probe_eq c r u α h]
    have hf : ∀ j, (first k).toOrderHom j ≤ 0 ↔ j ≤ 0 := by
      intro j
      fin_cases j
      · exact iff_of_true le_rfl le_rfl
      · exact iff_of_false (Nat.not_succ_le_zero _) (Nat.not_succ_le_zero _)
    exact simplex_pull (prepend (chain P k) u).1 0 c u (first k) 0 hf
  have d : Z.restrict (shift k) = constant C P.size k := by
    unfold Z
    rw [probe_eq c r u α h]
    exact simplex_right _ _ _ _ _ fun _ => Fin.succ_pos _
  have a : (Z.ob 0).val = power C r := by rw [show Z = _ from probe_eq c r u α h]; rfl
  have b (p : Mot.Index k) : ((Z.restrict (shift k)).ob p).val = power C P.size := by
    rw [d]; rfl
  refine (heq_of_eq (long_act Z g)).trans ?_
  have e : HEq (edgeFunctor (Z.restrict (first k))) (Bridge.mixedEdge c u) := by
    rw [l]
    exact simplex_edge _ _ _
  have w : HEq ((Z.restrict (shift k)).act _ _ _ _ g)
      (CartesianMonoidalCategory.snd (stdSimplex.obj m) (power C P.size)) := by
    rw [d]; rfl
  exact transport_comp a (b 0) (b j) e w

lemma valid_frame (P : PointedArity.{v+1}) (n : SimplexCategory) :
    Valid c (chain P n) (frame c P n) := by
  refine ⟨fun _ _ _ _ _ => rfl,projected c,?_⟩
  intro k y j l m s h o r u v α hu hv e
  obtain rfl := (prepend_chain y u.arrow α hu).symm
  refine ⟨_,_,probe_value c r u.arrow α hu h,probe_value c r v.arrow α hv h,?_⟩
  have eq : Bridge.output u.arrow o = Bridge.output v.arrow o := by
    funext b
    have w := (Bridge.same_iff _ _ _ _).mp e b o rfl
    simp only [Bridge.output,w]
  exact congrArg (fun t => CartesianMonoidalCategory.snd (stdSimplex.obj m) (power C r) ≫
    Bridge.toOne c t) eq

lemma unique_frame {F : Frame (chain P n)} (h : Valid c _ F) : F = frame c P n := by
  apply Frame.ext
  intro m z α hz
  exact h.fixed m z α hz (flat hz)


lemma over_unique (a b : Total.{v} n) (ha : Valid c a.1 a.2) (hb : Valid c b.1 b.2)
    (pa : a.1 = chain P n) (pb : b.1 = chain P n) : a = b := by
  obtain ⟨x,F⟩ := a
  obtain ⟨y,G⟩ := b
  change x = _ at pa
  change y = _ at pb
  subst x y
  exact congrArg (fun Q => (⟨chain P n,Q⟩ : Total n)) ((unique_frame c ha).trans (unique_frame c hb).symm)

lemma chain_zero (x : Chain.{v} ⦋0⦌) : x = chain (x.obj 0) ⦋0⦌ :=
  ComposableArrows.ext₀ rfl

end Constant
open Constant
variable (R : space.{v}.Subcomplex)

abbrev projection := R.ι ≫ forget

def ContainsConstants : Prop :=
  ∀ P : PointedArity.{v+1}, (⟨chain P ⦋0⦌,frame c P ⦋0⦌⟩ : Total ⦋0⦌) ∈ R.obj (op ⦋0⦌)

lemma constants (h : ContainsConstants c R) (P : PointedArity.{v+1}) (n : SimplexCategory) :
    (⟨chain P n,frame c P n⟩ : Total n) ∈ R.obj (op n) := by
  have e : (frame c P ⦋0⦌).restrict (SimplexCategory.const n ⦋0⦌ 0) = frame c P n := by
    apply Frame.ext
    intros; rfl
  rw [← e]
  exact R.map (SimplexCategory.const n ⦋0⦌ 0).op (h P)

/-- A compatible frame on every proper face, including all degeneracies
of each face. -/
structure Matching (x : Chain.{v} n) where
  face : ∀ m (α : m ⟶ n), (¬ Function.Surjective α.toOrderHom) → Frame (pull x α)
  mem : ∀ m α h, (⟨pull x α,face m α h⟩ : Total m) ∈ R.obj (op m)
  comp : ∀ m α h l (g : l ⟶ m) k,
    face l (g ≫ α) k = (face m α h).restrict g

def Completes (b : Matching R x) (F : Frame x) : Prop :=
  (⟨x,F⟩ : Total n) ∈ R.obj (op n) ∧
    ∀ m α h, F.restrict α = b.face m α h

lemma complete_constant (good : R ≤ valid c) (base : ContainsConstants c R)
    (P : PointedArity.{v+1}) (b : Matching R (chain P n)) :
    Completes R b (frame c P n) := by
  refine ⟨constants c R base P n,?_⟩
  intro m α h
  have k : Valid c (chain P m) (b.face m α h) := good _ (b.mem _ α h)
  rw [unique_frame c k]
  apply Frame.ext
  intros; rfl

variable {k : ℕ}

def bdPoint (α : m ⟶ ⦋k⦌) (h : ¬Function.Surjective α.toOrderHom) :
    (∂Δ[k] : SSet.{v+1}).obj (op m) := ⟨stdSimplex.objEquiv.symm α,h⟩

lemma match_square (a : (∂Δ[k] : SSet) ⟶ R.toSSet) (b : Δ[k] ⟶ Base)
    (sq : a ≫ projection R = ∂Δ[k].ι ≫ b) :
    ∃ B : Matching R (SSet.yonedaEquiv b), ∀ m (α : m ⟶ ⦋k⦌) h,
      (a.app _ (bdPoint α h)).val = (⟨_,B.face m α h⟩ : Total m) := by
  let x := SSet.yonedaEquiv b
  have aux (m) (α : m ⟶ ⦋k⦌) (h : ¬Function.Surjective α.toOrderHom) :
      ∃ F : Frame (pull x α), (a.app _ (bdPoint α h)).val = (⟨_,F⟩ : Total m) := by
    have w : (a.app _ (bdPoint α h)).val.1 = b.app _ (stdSimplex.objEquiv.symm α) :=
      congrArg (fun f : (∂Δ[k] : SSet) ⟶ Base => f.app (op m) (bdPoint α h)) sq
    have l : b.app _ (stdSimplex.objEquiv.symm α) = pull x α := by
      have t : b = SSet.yonedaEquiv.symm x := (Equiv.symm_apply_apply _ _).symm
      exact congrArg (fun f : Δ[k] ⟶ Base => f.app (op m) (stdSimplex.objEquiv.symm α)) t
    have gen (z : Total.{v} m) (y : Chain.{v} m) (e : z.1 = y) :
        ∃ F : Frame y, z = ⟨y,F⟩ := by
      subst y
      exact ⟨_,rfl⟩
    exact gen _ _ (w.trans l)
  choose F e using aux
  have mem (m) (α : m ⟶ ⦋k⦌) h :
      (⟨_,F m α h⟩ : Total m) ∈ R.obj (op m) := by
    rw [← e]
    exact (a.app _ _).property
  refine ⟨⟨F,mem,?_⟩,e⟩
  intro m α h l g d
  have t : (a.app _ (bdPoint (g ≫ α) d)).val =
      space.map g.op (a.app _ (bdPoint α h)).val :=
    congrArg Subtype.val (NatTrans.naturality_apply a g.op (bdPoint α h))
  rw [e,e] at t
  exact eq_of_heq (Sigma.mk.inj t).2

lemma boundary_of_matching
    (fill : ∀ k (x : Chain.{v} ⦋k⦌) (b : Matching R x), ∃ F, Completes R b F) :
    Mot.Kan.BoundaryTest (projection R) := by
  intro k
  constructor
  intro a b sq
  obtain ⟨B,hB⟩ := match_square R a b sq.w
  obtain ⟨F,hF,e⟩ := fill _ _ B
  let z : R.toSSet _⦋k⦌ := ⟨⟨_,F⟩,hF⟩
  let g := SSet.yonedaEquiv.symm z
  have eg : g ≫ projection R = b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    unfold g
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨⟨g,?_,eg⟩⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro y
  let α := stdSimplex.objEquiv y.val
  have hy : ¬ Function.Surjective α.toOrderHom := y.property
  have w : bdPoint α hy = y := by
    apply Subtype.ext
    exact stdSimplex.objEquiv.symm_apply_apply y.val
  rw [← w]
  apply Subtype.ext
  refine Eq.trans ?_ (hB _ α hy).symm
  change (⟨_,F.restrict α⟩ : Total m.unop) = _
  rw [e _ α hy]

theorem of_nonconstant (build :
    ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
      Strict c → ∃ R : space.{v}.Subcomplex, R ≤ valid c ∧ ContainsConstants c R ∧
        ∀ k (x : Chain.{v} ⦋k⦌), (∀ P, x ≠ chain P ⦋k⦌) →
        ∀ b : Matching R x, ∃ F, Completes R b F) :
    (∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v})
      (c : Coordinates D C), Strict c → Nonempty (Comparison.Model D c)) := by
  apply of_boundary
  intro C _ D c hc
  obtain ⟨R,hR,h0,h⟩ := build C D c hc
  refine ⟨R,hR,boundary_of_matching R ?_⟩
  intro k x b
  by_cases e : ∃ P, x = chain P ⦋k⦌
  · obtain ⟨P,rfl⟩ := e
    exact ⟨_,complete_constant c R hR h0 P b⟩
  · exact h _ x (not_exists.mp e) b

namespace Matching
variable {R} (b : Matching R x)

def read (z : Piece.{v} m) (α : m ⟶ n) (h : Fits x z α)
    (d : ¬Function.Surjective α.toOrderHom) : Cone.Simplex.{v} m :=
  (b.face m α d).get _ z (𝟙 _) (fun _ g hg => h _ g hg)

lemma restrict_read (z : Piece.{v} l) (α : m ⟶ n)
    (d : ¬Function.Surjective α.toOrderHom) (f : l ⟶ m)
    (h : Fits (pull x α) z f) (k : ¬Function.Surjective (f ≫ α).toOrderHom) :
    b.read z (f ≫ α) (Fits.post α x h) k = (b.face m α d).get _ z f h := by
  unfold read
  rw [b.comp m α d l f k]
  exact (b.face m α d).labels _ _ (𝟙 _ ≫ f) f _ h (fun _ _ => rfl)

lemma read_nat (h : Fits x z α) (d : ¬Function.Surjective α.toOrderHom) (g : l ⟶ m) :
    b.read (Initial.Prism.map g.op z) (g ≫ α) (h.pre g)
      (fun h => d (Function.Surjective.of_comp h)) =
      (b.read z α h d).restrict g := by
  have w : Fits (pull x α) z (𝟙 _) := fun _ t e => h _ t e
  refine (b.restrict_read _ α d g (w.pre g) _).trans ?_
  exact ((b.face m α d).labels _ _ g (g ≫ 𝟙 _) _ (w.pre g) (fun _ _ => rfl)).trans
    ((b.face m α d).nat _ _ _ w _ g)

lemma read_fixed (good : R ≤ valid c) (h : Fits x z α)
    (d : ¬Function.Surjective α.toOrderHom)
    (hz : Flat z.1 (stdSimplex.asOrderHom z.2)) :
    b.read z α h d = (diagram c).app _ ⟨z,hz⟩ := by
  have w : Valid c _ (b.face m α d) := good _ (b.mem _ α d)
  exact w.fixed m z (𝟙 _) _ hz

lemma read_trim (h : Fits x z α) (d : ¬ Function.Surjective α.toOrderHom)
    (g : m ⟶ m) (fix : Agree z (𝟙 _) g)
    (k : ¬ Function.Surjective (g ≫ α).toOrderHom) :
    b.read z α h d = b.read z (g ≫ α)
      (fits_agree h fun j hj => congrArg α.toOrderHom (fix j hj)) k := by
  have w : Fits (pull x α) z (𝟙 _) := fun _ t e => h _ t e
  exact ((b.face m α d).labels _ _ _ _ w (fits_agree w fix) fix).trans
    (b.restrict_read _ α d g (fits_agree w fix) k).symm

lemma trim (hr : ∃ i, OnRight z i) :
    ∃ g : m ⟶ m, Agree z (𝟙 _) g ∧ ∀ i, OnRight z (g.toOrderHom i) := by
  classical
  let S := Finset.univ.filter (OnRight z)
  have ne : S.Nonempty := by
    obtain ⟨i,hi⟩ := hr
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.min' ne
  have hj : OnRight z j := (Finset.mem_filter.mp (S.min'_mem ne)).2
  refine ⟨Tests.clamp j,fun i hi => (max_eq_right
    (show j ≤ i from Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).symm,?_⟩
  intro i
  have w := (stdSimplex.asOrderHom z.2).monotone (le_max_left j i)
  exact le_antisymm (Fin.le_last _) (hj.ge.trans w)

lemma read_agree (good : R ≤ valid c) {β : m ⟶ n}
    (h : Fits x z α) (g : Fits x z β) (d : ¬ Function.Surjective α.toOrderHom)
    (e : ¬ Function.Surjective β.toOrderHom) (w : Agree z α β) :
    b.read z α h d = b.read z β g e := by
  by_cases hr : ∃ i, OnRight z i
  · obtain ⟨f,hf,hfr⟩ := trim hr
    have eq : f ≫ α = f ≫ β := by
      ext i
      exact congrArg Fin.val (w _ (hfr i))
    have p : ¬ Function.Surjective (f ≫ α).toOrderHom :=
      fun l => d (Function.Surjective.of_comp l)
    have q : ¬ Function.Surjective (f ≫ β).toOrderHom :=
      fun l => e (Function.Surjective.of_comp l)
    rw [b.read_trim h d f hf p,b.read_trim g e f hf q]
    congr 1
  · have hz : Flat z.1 (stdSimplex.asOrderHom z.2) :=
      fun i _ _ hi => (hr ⟨i,hi⟩).elim
    rw [read_fixed c b good h d hz,read_fixed c b good g e hz]



lemma unknown_covers (k : ¬ Known z α) (i : Mot.Index n) :
    ∃ j, OnRight z j ∧ α.toOrderHom j = i := by
  have hr : ∃ j, OnRight z j := by
    by_contra e
    exact k (Or.inl fun j _ _ hj => (e ⟨j,hj⟩).elim)
  obtain ⟨g,w,q⟩ := trim hr
  have e : Function.Surjective (g ≫ α).toOrderHom := by
    by_contra h
    exact k (Or.inr ⟨g ≫ α,fun j e => congrArg α.toOrderHom (w j e),h⟩)
  obtain ⟨j,hj⟩ := e i
  exact ⟨_,q j,hj⟩

structure Prescribed (z : Piece.{v} m) (α : m ⟶ n) (Z : Cone.Simplex.{v} m) : Prop where
  fixed : ∀ hz : Flat z.1 (stdSimplex.asOrderHom z.2), Z = (diagram c).app _ ⟨z,hz⟩
  face : ∀ β (h : Fits x z β) (d : ¬ Function.Surjective β.toOrderHom),
    Agree z α β → Z = b.read z β h d

variable (good : R ≤ valid c)
include good in
lemma prescribed_exists (h : Fits x z α) (k : Known z α) :
    ∃ Z, Prescribed c b z α Z := by
  rcases k with e|⟨β,w,e⟩
  · refine ⟨(diagram c).app _ ⟨z,e⟩,fun _ => rfl,?_⟩
    exact fun γ g d _ => (read_fixed c b good g d e).symm
  · have g := fits_agree h w
    refine ⟨b.read z β g e,fun hz => read_fixed c b good g e hz,?_⟩
    intro γ t d a
    exact read_agree c b good g t e d fun j hj => (w j hj).symm.trans (a j hj)

lemma prescribed_unique {Z W : Cone.Simplex.{v} m} {β : m ⟶ n}
    (h : Fits x z α) (k : Known z α) (w : Agree z α β)
    (p : Prescribed c b z α Z) (q : Prescribed c b z β W) : Z = W := by
  rcases k with e|⟨γ,d,e⟩
  · exact (p.fixed e).trans (q.fixed e).symm
  · have t := fits_agree h d
    exact (p.face γ t e d).trans
      (q.face γ t e (fun j hj => (w j hj).symm.trans (d j hj))).symm

include good in
lemma prescribed_pre {Z : Cone.Simplex.{v} m} (h : Fits x z α) (k : Known z α)
    (p : Prescribed c b z α Z) (f : l ⟶ m) :
    Prescribed c b (Initial.Prism.map f.op z) (f ≫ α) (Z.restrict f) := by
  rcases k with e|⟨β,w,e⟩
  · have d := flat_pull _ _ e f
    have t : Z.restrict f = (diagram c).app _ ⟨Initial.Prism.map f.op z,d⟩ := by
      rw [p.fixed e]
      exact (NatTrans.naturality_apply (diagram c) f.op
        (⟨z,e⟩ : domain.{v}.toSSet.obj (op m))).symm
    exact ⟨fun _ => t,fun γ g l _ => t.trans (read_fixed c b good g l d).symm⟩
  · have g := fits_agree h w
    rw [p.face β g e w,← b.read_nat g e f]
    refine ⟨fun hz => read_fixed c b good _ _ hz,?_⟩
    intro γ t d a
    exact read_agree c b good _ t _ d fun j hj => (w _ hj).symm.trans (a j hj)

def partialValue (h : Fits x z α) (k : Known z α) (good : R ≤ valid c) :=
  (prescribed_exists c b good h k).choose

lemma partial_nat (h : Fits x z α) (k : Known z α) (f : l ⟶ m) :
    partialValue c b (h.pre f) (k.pre f) good = (partialValue c b h k good).restrict f :=
  prescribed_unique c b (h.pre f) (k.pre f) (fun _ _ => rfl)
    (prescribed_exists c b good (h.pre f) (k.pre f)).choose_spec
    (prescribed_pre c b good h k (prescribed_exists c b good h k).choose_spec f)

lemma completes_iff (F : Frame x) (hF : (⟨x,F⟩ : Total n) ∈ R.obj (op n)) :
    Completes R b F ↔ ∀ m (z : Piece.{v} m) α (h : Fits x z α) (k : Known z α),
      F.get m z α h = partialValue c b h k good := by
  constructor
  · intro e m z α h k
    have ok : Valid c x F := good _ hF
    refine prescribed_unique c b h k (fun _ _ => rfl) ?_
      (prescribed_exists c b good h k).choose_spec
    refine ⟨ok.fixed m z α h,?_⟩
    intro β g d w
    rw [F.labels _ _ α β h g w]
    unfold read
    rw [← e.2 m β d]
    exact F.labels _ _ β (𝟙 _ ≫ β) _ _ fun _ _ => rfl
  · intro e
    refine ⟨hF,?_⟩
    intro m α d
    apply Frame.ext
    intro l z f h
    have k : ¬ Function.Surjective (f ≫ α).toOrderHom :=
      fun t => d (Function.Surjective.of_comp t)
    have p : Known z (f ≫ α) := Or.inr ⟨_,fun _ _ => rfl,k⟩
    have q := (prescribed_exists c b good (Fits.post α x h) p).choose_spec
    exact (e _ _ _ (Fits.post α x h) p).trans
      ((q.face _ (Fits.post α x h) k (fun _ _ => rfl)).trans
        (b.restrict_read z α d f h k))

end Matching
namespace Live
variable {i a j : Mot.Index m} {w : Piece.{v} m}
lemma Linked.last {o : Fin (z.1.obj j).size} {p : Fin (w.1.obj j).size}
    (e : Linked z w a j o p) (l : a < j) :
    screen z.1 l o = screen w.1 l p := by
  apply e.2 j l le_rfl o p e.1
  · exact congrFun (show z.1.map (𝟙 j) = (some : Fin _ → _) from z.1.map_id j) o
  · exact congrFun (show w.1.map (𝟙 j) = (some : Fin _ → _) from w.1.map_id j) p


lemma is_right (d : Initial.Cut (stdSimplex.asOrderHom z.2) a) (l : a < j) :
    OnRight z j := by
  have e := mt (d j).mp l.not_ge
  unfold OnRight
  exact (show ∀ i : Fin 2, i ≠ 0 → i = 1 by intro i h; omega) _ e

omit [C.Quasicategory] in
lemma across_congr (x y : Chain.{v} m)
    (u : Fin (x.obj a).size → Option (Fin 1)) (v : Fin (y.obj a).size → Option (Fin 1))
    (e : extend x a (Q := ⟨1⟩) u = extend y a (Q := ⟨1⟩) v)
    (hi : i ≤ a) (hj : a < j) {s : Mot.Flag m l} (h : Admissible i j s) :
    HEq (across x a (Q := ⟨1⟩) u c hi hj h ≫ entry C 1 0)
      (across y a (Q := ⟨1⟩) v c hi hj h ≫ entry C 1 0) := by
  have e₁ := srcEq x a (Q := ⟨1⟩) u c hi
  have e₂ := srcEq y a (Q := ⟨1⟩) v c hi
  rw [e] at e₁
  have hh : HEq (across x a (Q := ⟨1⟩) u c hi hj h)
      (across y a (Q := ⟨1⟩) v c hi hj h) := by
    unfold across
    refine (readAs_heq _ _ _ _).trans (HEq.trans ?_ (readAs_heq _ _ _ _).symm)
    rw [e]
  have aux {A B : SSet.{v}} (r : A = B) {f : Family l A (power C 1)}
      {g : Family l B (power C 1)} (d : HEq f g) :
      HEq (f ≫ entry C 1 0) (g ≫ entry C 1 0) := by subst B; cases d; rfl
  exact aux (e₁.symm.trans e₂) hh

lemma fixed_compare (hz : Flat z.1 (stdSimplex.asOrderHom z.2))
    (hw : Flat w.1 (stdSimplex.asOrderHom w.2)) :
    Compare C z w ((diagram c).app _ ⟨z,hz⟩) ((diagram c).app _ ⟨w,hw⟩) := by
  intro a h k i j hi hj o p e l s g
  rw [(diagram_gives c ⟨z,hz⟩).mixed a j h (is_right h hj),
      (diagram_gives c ⟨w,hw⟩).mixed a j k (is_right k hj)]
  refine ⟨_,_,(spec z.1 a c (q := (z.1.obj j).size) (z.1.map (homOfLE hj.le)) g).2.1 hi hj,
    (spec w.1 a c (q := (w.1.obj j).size) (w.1.map (homOfLE hj.le)) g).2.1 hi hj,?_⟩
  exact across_congr c z.1 w.1 (Bridge.output (z.1.map (homOfLE hj.le)) o)
    (Bridge.output (w.1.map (homOfLE hj.le)) p) (e.last hj) hi hj g

def coherent : space.{v}.Subcomplex where
  obj _ := {z | Valid c z.1 z.2 ∧ Compatible C z.1 z.2}
  map f z h := ⟨Valid.restrict c h.1 f.unop,fun m u v α p q =>
    h.2 m u v (α ≫ f.unop) (Fits.post f.unop z.1 p) (Fits.post f.unop z.1 q)⟩

lemma coherent_le : coherent c ≤ valid c := fun _ _ h => h.1

lemma coherent_constants : ContainsConstants c (coherent c) :=
  fun P => ⟨valid_frame c P _,fun _ _ _ _ h k => fixed_compare c (flat h) (flat k)⟩

lemma agree_cut {β : m ⟶ n} (h : Initial.Cut (stdSimplex.asOrderHom z.2) a)
    (k : Initial.Cut (stdSimplex.asOrderHom w.2) a) (e : Agree z α β) :
    Agree w α β :=
  fun i hi => e i (is_right h (after _ k hi))

open Matching
variable (b : Matching (coherent c) x)
lemma face_compare (h : Fits x z α) (k : Fits x w α)
    (d : ¬Function.Surjective α.toOrderHom) :
    Compare C z w (b.read z α h d) (b.read w α k d) := by
  have e : Compatible C _ (b.face m α d) := (b.mem m α d).2
  exact e m z w (𝟙 _) (fun _ g hg => h _ g hg) (fun _ g hg => k _ g hg)

lemma partial_compare (h : Fits x z α) (k : Fits x w α)
    (p : Known z α) (q : Known w α) :
    Compare C z w (partialValue c b h p (coherent_le c))
      (partialValue c b k q (coherent_le c)) := by
  have hp : Prescribed c b z α (partialValue c b h p (coherent_le c)) :=
    (prescribed_exists c b (coherent_le c) h p).choose_spec
  have hq : Prescribed c b w α (partialValue c b k q (coherent_le c)) :=
    (prescribed_exists c b (coherent_le c) k q).choose_spec
  intro a hz hw
  have aux (β : m ⟶ n) (e : Agree z α β) (d : ¬Function.Surjective β.toOrderHom) :
      Compare C z w (partialValue c b h p (coherent_le c))
        (partialValue c b k q (coherent_le c)) := by
    have l := agree_cut hz hw e
    rw [hp.face β (fits_agree h e) d e,hq.face β (fits_agree k l) d l]
    exact face_compare c b _ _ _
  have ep : Known z α := p
  have eq : Known w α := q
  rcases ep with l|⟨β,e,d⟩
  · rcases eq with r|⟨β,e,d⟩
    · rw [hp.fixed l,hq.fixed r]
      exact fixed_compare c l r a hz hw
    · exact aux β (agree_cut hw hz e) d a hz hw
  · exact aux β e d a hz hw

/-- Remaining local extension problem over a single nonconstant right simplex. -/
def Extend (x : Chain.{v} n) (b : Matching (coherent c) x) : Prop :=
  ∃ F : Frame x, Valid c x F ∧ Compatible C x F ∧
    ∀ m (z : Piece.{v} m) α (h : Fits x z α) (k : Known z α),
      F.get m z α h = partialValue c b h k (coherent_le c)

theorem of_local (build :
    ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
      Strict c → ∀ k (x : Chain.{v} ⦋k⦌), (∀ P, x ≠ chain P ⦋k⦌) →
        ∀ b : Matching (coherent c) x, Extend c x b) :
    (∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v})
      (c : Coordinates D C), Strict c → Nonempty (Comparison.Model D c)) := by
  apply of_nonconstant
  intro C _ D c hc
  refine ⟨coherent c,coherent_le c,coherent_constants c,?_⟩
  intro k x hx b
  obtain ⟨F,v,e,r⟩ := build C D c hc k x hx b
  exact ⟨F,(completes_iff c b (coherent_le c) F ⟨v,e⟩).mpr r⟩


lemma extend_zero (y : Chain.{v} n) {Q : PointedArity.{v+1}} (u : y.obj 0 ⟶ Q) :
    extend y 0 u = extend (chain (y.obj 0) n) 0 (Q := Q) u := by
  have e (i : Mot.Index n) :
      Cone.obj y 0 Q i = Cone.obj (chain (y.obj 0) n) 0 Q i := by
    by_cases h : i ≤ 0
    · obtain rfl := le_antisymm h (Fin.zero_le _)
      rfl
    · exact (Cone.right y 0 h).trans (Cone.right _ _ h).symm
  refine CategoryTheory.Functor.ext e ?_
  intro i j f
  change Cone.arrow y 0 u f = _ ≫ Cone.arrow (chain (y.obj 0) n) 0 (Q := Q) u f ≫ _
  by_cases hj : j ≤ 0
  · have hi := (leOfHom f).trans hj
    have hi' := le_antisymm hi (Fin.zero_le _)
    have hj' := le_antisymm hj (Fin.zero_le _)
    subst i j
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    change (extend y 0 u).map f = _ ≫ (extend (chain (y.obj 0) n) 0 (Q := Q) u).map f ≫ _
    rw [hf]
    simp
    erw [eqToHom_trans,eqToHom_refl]
  by_cases hi : i ≤ 0
  · have hi' := le_antisymm hi (Fin.zero_le _)
    subst i
    simp only [Cone.arrow,dite_eq_right hj,dite_eq_left le_rfl]
    erw [show homOfLE (le_refl (0 : Mot.Index n)) = 𝟙 _ from rfl,
      y.map_id,Category.id_comp,Category.assoc (eqToHom _) (u ≫ _),Category.assoc u,eqToHom_trans]
    rfl
  · simp [Cone.arrow,hi,hj]
    erw [eqToHom_trans,eqToHom_trans]

variable {r : ℕ} (y : Chain.{v} n) (u v : Fin r → Option (Fin (y.obj 0).size))

lemma prepend_output (b : Mot.Index n) (s : Fin (y.obj b).size) :
    Bridge.output ((prepend y u).1.map (homOfLE (Fin.zero_le b.succ))) s =
      Bridge.output (fun z => (u z).bind (y.map (homOfLE (Fin.zero_le b)))) s := by
  let F := (prepend y u).1
  have eq : F.map (homOfLE (Fin.zero_le b.succ)) =
      F.map (homOfLE (Fin.zero_le (0 : Mot.Index n).succ)) ≫
      F.map (homOfLE (Fin.succ_le_succ_iff.mpr (Fin.zero_le b))) := by
    rw [← F.map_comp]
    rfl
  exact congrArg (fun t : F.obj 0 ⟶ F.obj b.succ => Bridge.output t s) eq

lemma prepend_screen (b : Mot.Index n) (s : Fin (y.obj b).size)
    (h : Bridge.Same (y.map (homOfLE (Fin.zero_le b))) s u v) :
    screen (prepend y u).1 (Fin.succ_pos b) s =
      screen (prepend y v).1 (Fin.succ_pos b) s := by
  have eq : Bridge.output (fun z => (u z).bind (y.map (homOfLE (Fin.zero_le b)))) s =
      Bridge.output (fun z => (v z).bind (y.map (homOfLE (Fin.zero_le b)))) s := by
    rw [Bridge.same_iff] at h
    funext z
    have w : (u z).bind (y.map (homOfLE (Fin.zero_le b))) = some s ↔
        (v z).bind (y.map (homOfLE (Fin.zero_le b))) = some s := by
      simp only [Option.bind_eq_some_iff]
      exact exists_congr fun t => and_congr_left fun ht => h z t ht
    simp only [Bridge.output,w]
  unfold screen
  erw [extend_zero,extend_zero (prepend y v).1]
  exact congrArg (fun t : Fin r → Option (Fin 1) =>
    extend (chain (⟨r⟩ : PointedArity.{v+1}) ⦋n.len+1⦌) 0 (Q := ⟨1⟩) t)
    ((prepend_output y u b s).trans (eq.trans (prepend_output y v b s).symm))

lemma prepend_linked {j : Mot.Index n} {o : Fin (y.obj j).size}
    (h : Bridge.Same (y.map (homOfLE (Fin.zero_le j))) o u v) :
    Linked (prepend y u) (prepend y v) 0 j.succ o o := by
  refine ⟨rfl,?_⟩
  intro b
  refine Fin.cases ?_ (fun b => ?_) b
  · intro hb; exact hb.false.elim
  intro l e s t d hs ht
  have w : (s : Fin (y.obj b).size) = t := Fin.ext d
  subst t
  have k : b ≤ j := Fin.succ_le_succ_iff.mp e
  have comp : y.map (homOfLE (Fin.zero_le j)) =
      y.map (homOfLE (Fin.zero_le b)) ≫ y.map (homOfLE k) := by
    rw [← y.map_comp]
    rfl
  apply prepend_screen
  rw [comp] at h
  exact Bridge.cut (y.map (homOfLE k)) o _ s hs h

lemma prepend_cut : Initial.Cut (stdSimplex.asOrderHom (prepend y u).2) 0 := by
  intro i
  change (if i.val ≤ 0 then (0 : Fin 2) else 1) = 0 ↔ i ≤ 0
  simp

theorem valid_of_compatible {F : Frame x} (h : Compatible C x F)
    (fixed : ∀ m (z : Piece.{v} m) α h (hz : Flat z.1 (stdSimplex.asOrderHom z.2)),
      F.get m z α h = (diagram c).app _ ⟨z,hz⟩)
    (projections : ∀ p (i : Fin p) (α : ⦋1⦌ ⟶ n) h,
      HEq (edgeFunctor (F.get _ ((MotKan.endpoint Base 1).app _
        (nerve.edgeMk (inert.{v+1} p i)).edge) α h))
        (collect fun _ : Fin 1 => entry C p i)) :
    Valid c x F := by
  refine ⟨fixed,projections,?_⟩
  intro k y j l m s w o r u v α hu hv e
  obtain ⟨f,g,hf,hg,eq⟩ := h _ _ _ α hu hv 0 (prepend_cut y u.arrow)
    (prepend_cut y v.arrow) 0 j.succ le_rfl (Fin.succ_pos _) o o
    (prepend_linked y u.arrow v.arrow e) m _ (test_ok w)
  exact ⟨f,g,hf,hg,eq_of_heq eq⟩


lemma extend_of_frame (hx : ∀ P, x ≠ chain P n) (F : Frame x) (hc : Compatible C x F)
    (hp : NewProjections C x F)
    (e : ∀ m z α (h : Fits x z α) (k : Known z α),
      F.get m z α h = partialValue c b h k (coherent_le c)) :
    Extend c x b := by
  refine ⟨F,valid_of_compatible c hc ?_ ?_,hc,e⟩
  · intro m z α h hz
    have w := (prescribed_exists c b (coherent_le c) h (Or.inl hz)).choose_spec
    exact (e m z α h (Or.inl hz)).trans (w.fixed hz)
  intro p i α h
  by_cases d : Function.Surjective α.toOrderHom
  · have w := Fintype.card_le_of_surjective _ d
    simp only [Fintype.card_fin] at w
    have pos : n.len ≠ 0 := by
      intro h0
      cases n with
      | mk r =>
        change r = 0 at h0
        subst r
        exact hx _ (chain_zero x)
    exact hp (by change n.len + 1 ≤ 2 at w; omega) p i α d h
  let z := (MotKan.endpoint Base 1).app _ (nerve.edgeMk (inert.{v+1} p i)).edge
  have k : Known z α := Or.inr ⟨α,fun _ _ => rfl,d⟩
  have w := (prescribed_exists c b (coherent_le c) h k).choose_spec
  have eq : F.get _ z α h = b.read z α h d :=
    (e _ z α h k).trans (w.face α h d (fun _ _ => rfl))
  rw [eq]
  have q : Valid c _ (b.face ⦋1⦌ α d) := (b.mem _ α d).1
  exact q.projections p i (𝟙 _) (fun _ g hg => h _ g hg)

end Live
end GeoVolumeTwo.MotDayFiberRectification.Frames

namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Comparison Cone Initial Tests MotDayPowerTransport MotDay.Operations SSet
open MotMappingCore.LongHom
variable {n m l : SimplexCategory} {x : Chain.{v} n}
  {D : SymmetricMonoidal.{v}} {C : SSet.{v}} [C.Quasicategory] {c : Coordinates D C}
  {i j : Mot.Index n} {s : Mot.Flag n m}

def Frame.right (F : Frame x) : Cone.Simplex.{v} n :=
  F.get _ ((MotKan.endpoint Base 1).app _ x) (𝟙 _) (fun _ _ _ => rfl)

lemma Frame.right_restrict (F : Frame x) (f : l ⟶ n) :
    (F.restrict f).right = F.right.restrict f :=
  F.nat _ ((MotKan.endpoint Base 1).app _ x) (𝟙 _) (fun _ _ _ => rfl) _ f

namespace Valid
variable {F : Frame x} (V : Valid c x F)
include V

lemma right_ob (i : Mot.Index n) : (F.right.ob i).val = power C (x.obj i).size := by
  let f := SimplexCategory.const ⦋0⦌ n i
  let z := (MotKan.endpoint Base 1).app _ (pull x f)
  have d : Flat z.1 (stdSimplex.asOrderHom z.2) := by
    intro a b l _
    have eq : a = b := Subsingleton.elim (α := Fin 1) a b
    subst b
    exact ⟨rfl,z.1.map_id a⟩
  have eq : (F.restrict f).right = constant C (x.obj i).size ⦋0⦌ :=
    ((V.restrict c f).fixed _ z (𝟙 _) (fun _ _ _ => rfl) d).trans
      ((diagram_gives c ⟨z,d⟩).right (fun _ => rfl) 0)
  rw [Frame.right_restrict] at eq
  exact congrArg underlying eq

variable {r : ℕ} (u : Fin r → Option (Fin (x.obj 0).size))

lemma test_comp (h : Admissible 0 j s)
    {f : Family m (power C (x.obj 0).size) (power C (x.obj j).size)}
    (hf : HEq (F.right.act 0 j m s h) f) :
    HEq ((F.get _ _ _ (fits_prepend x u)).act _ _ _ _ (test_ok h))
      ((stdSimplex.obj m ◁ Bridge.mixedEdge c u) ≫ f) := by
  let Z := F.get _ _ _ (fits_prepend x u)
  have right : Z.restrict (shift n) = F.right :=
    (F.nat _ _ _ (fits_prepend x u) _ (shift n)).symm
  let z := Initial.Prism.map (first n).op (prepend x u)
  have flat : Flat z.1 (stdSimplex.asOrderHom z.2) := by
    intro i j l h
    have w : i = 1 := by
      fin_cases i
      · exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) h)
      · rfl
    have d : j = i := le_antisymm (by rw [w]; exact Fin.le_last _) l
    subst j
    exact ⟨rfl,z.1.map_id i⟩
  have ha : Initial.Cut (stdSimplex.asOrderHom z.2) 0 := by
    intro i
    fin_cases i
    · exact iff_of_true rfl le_rfl
    · exact iff_of_false (show (1 : Fin 2) ≠ 0 by decide) (show ¬(1 : Fin 2) ≤ 0 by decide)
  have left : Z.restrict (first n) = simplex z.1 0 c u :=
    (F.nat _ _ _ (fits_prepend x u) _ (first n)).symm.trans
      ((V.fixed _ z _ ((fits_prepend x u).pre _) flat).trans
        ((diagram_gives c ⟨z,flat⟩).mixed 0 1 ha rfl))
  have a : (Z.ob 0).val = power C r := by
    change ((Z.restrict (first n)).ob 0).val = _
    rw [left]; rfl
  have b (p : Mot.Index n) :
      ((Z.restrict (shift n)).ob p).val = power C (x.obj p).size := by
    rw [right]; exact V.right_ob p
  have edge : HEq (edgeFunctor (Z.restrict (first n))) (Bridge.mixedEdge c u) := by
    rw [left]; exact simplex_edge _ _ _
  refine (heq_of_eq (long_act Z h)).trans (transport_comp a (b 0) (b j) edge ?_)
  rw [right]; exact hf

omit V [C.Quasicategory] in
def LocalAction (C : SSet.{v}) (F : Frame x) (l : i ≤ j) (h : Admissible i j s) : Prop :=
  ∃ f : Family m (power C (x.obj i).size) (power C (x.obj j).size),
    HEq (F.right.act i j m s h) f ∧
    ∀ o, Bridge.Invariant (x.map (homOfLE l)) o (f ≫ entry C _ o)

lemma local_zero (hc : Strict c) (h : Admissible 0 j s) :
    LocalAction C F (Fin.zero_le _) h := by
  obtain ⟨f,hf⟩ := asFamily (V.right_ob 0).symm (V.right_ob j).symm
    (F.right.act 0 j m s h)
  refine ⟨f,hf.symm,?_⟩
  intro o r u v hu
  obtain ⟨p,q,hp,hq,eq⟩ := V.stable _ x j _ m s h o r u v (lower n)
    (fits_prepend x _) (fits_prepend x _) hu
  have a := eq_of_heq (hp.symm.trans (V.test_comp u.arrow h hf.symm))
  have b := eq_of_heq (hq.symm.trans (V.test_comp v.arrow h hf.symm))
  rw [a,b,Category.assoc,Category.assoc,Bridge.mixedEdge_inert c hc,
    Bridge.mixedEdge_inert c hc] at eq
  exact eq

omit V [C.Quasicategory] in
lemma local_image (f : l ⟶ n) {p q : Mot.Index l} {t : Mot.Flag l m}
    (d : p ≤ q) (h : Admissible p q t) (e : LocalAction C (F.restrict f) d h) :
    LocalAction C F (f.toOrderHom.monotone d) (admissible_image f h) := by
  obtain ⟨g,hg,w⟩ := e
  rw [Frame.right_restrict] at hg
  exact ⟨g,hg,w⟩

lemma local_action (hc : Strict c) (l : i ≤ j) (h : Admissible i j s) :
    LocalAction C F l h := by
  have g : Admissible 0 j (fun z => insert 0 (s z)) := by
    refine ⟨fun _ _ e => Set.insert_subset_insert (h.1 e),fun z =>
      ⟨Or.inl rfl,Or.inr (h.2 z).2.1,?_⟩⟩
    rintro p (rfl|hp)
    · exact ⟨le_rfl,Fin.zero_le _⟩
    · exact ⟨Fin.zero_le _,((h.2 z).2.2 hp).2⟩
  have w := local_image (clamp i) _ g ((V.restrict c (clamp i)).local_zero hc g)
  have aux {a b : Mot.Index n} {t : Mot.Flag n m} (k : a ≤ b) (u : Admissible a b t)
      (d : LocalAction C F k u) (da : a = i) (db : b = j) (dt : t = s) :
      LocalAction C F l h := by
    subst a b t
    exact d
  exact aux _ _ w (max_eq_left (Fin.zero_le _)) (max_eq_right l) (clamp_image h)

end Valid
end GeoVolumeTwo.MotDayFiberRectification.Frames

namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Comparison Cone Initial MotDayPowerTransport MotDay.Operations SSet
open Constant Matching Live
variable {n m : SimplexCategory} {x : Chain.{v} n}
  {D : SymmetricMonoidal.{v}} {C : SSet.{v}} [C.Quasicategory] (c : Coordinates D C)
  (b : Matching (coherent c) x) {z : Piece.{v} m} {α : m ⟶ n}

lemma known_gives (h : Fits x z α) (k : Known z α)
    (d : Flat z.1 (stdSimplex.asOrderHom z.2)) :
    Gives z.1 (stdSimplex.asOrderHom z.2) c (partialValue c b h k (coherent_le c)) := by
  have e : Prescribed c b z α (partialValue c b h k (coherent_le c)) :=
    (prescribed_exists c b (coherent_le c) h k).choose_spec
  rw [e.fixed d]
  exact diagram_gives c ⟨z,d⟩

lemma known_objects (h : Fits x z α) (k : Known z α) (i : Mot.Index m) :
    ((partialValue c b h k (coherent_le c)).ob i).val = power C (z.1.obj i).size := by
  let f := SimplexCategory.const ⦋0⦌ m i
  let w := Initial.Prism.map f.op z
  have d : Flat w.1 (stdSimplex.asOrderHom w.2) := by
    intro a b l _
    have e : a = b := Subsingleton.elim (α := Fin 1) a b
    subst b
    exact ⟨rfl,w.1.map_id a⟩
  have g := known_gives c b (h.pre f) (k.pre f) d
  rw [partial_nat c b (coherent_le c) h k f] at g
  have color (j : Mot.Index ⦋0⦌) : stdSimplex.asOrderHom w.2 j =
      stdSimplex.asOrderHom w.2 0 :=
    congrArg _ (Subsingleton.elim (α := Fin 1) j 0)
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.asOrderHom w.2 0) with l|r
  · exact (congrArg underlying (g.left (fun j => (color j).trans l))).trans (c _ w.1 0)
  · exact congrArg underlying (g.right (fun j => (color j).trans r) 0)

/-- On the right the prescribed simplex comes from a valid frame on
its own chain, including when the chain is constant. -/
lemma known_right (h : Fits x z α) (k : Known z α) (hr : ∀ i, OnRight z i) :
    ∃ F : Frame z.1, Valid c z.1 F ∧ partialValue c b h k (coherent_le c) = F.right := by
  have ez : z = (MotKan.endpoint Base 1).app _ z.1 := by
    refine Prod.ext ?_ ?_
    · rfl
    cases m
    exact stdSimplex.ext _ _ hr
  have aux (y : Chain.{v} m) (e : z.1 = y) (F : Frame y) (V : Valid c y F)
      (t : Fits y z (𝟙 m))
      (p : partialValue c b h k (coherent_le c) = F.get m z (𝟙 m) t) :
      ∃ G : Frame z.1, Valid c z.1 G ∧ partialValue c b h k (coherent_le c) = G.right := by
    subst y
    refine ⟨F,V,p.trans ?_⟩
    exact congrArg (fun w : {w : Piece.{v} m // Fits z.1 w (𝟙 m)} =>
      F.get m w.val (𝟙 m) w.property) (show (⟨z,t⟩ : {w : Piece.{v} m // Fits z.1 w (𝟙 m)}) =
        ⟨(MotKan.endpoint Base 1).app _ z.1,fun _ _ _ => rfl⟩ from Subtype.ext ez)
  have p : Prescribed c b z α (partialValue c b h k (coherent_le c)) :=
    (prescribed_exists c b (coherent_le c) h k).choose_spec
  rcases (show Known z α from k) with d|⟨β,a,d⟩
  · have e : z.1 = chain (z.1.obj 0) m := by
      refine CategoryTheory.Functor.ext (fun i => (d 0 i (Fin.zero_le _) (hr 0)).choose.symm) ?_
      intro i j f
      obtain ⟨u,v⟩ := d i j (leOfHom f) (hr i)
      change z.1.map (homOfLE (leOfHom f)) = _ ≫ 𝟙 _ ≫ _
      erw [v,Category.id_comp,eqToHom_trans]
    exact aux _ e _ (valid_frame c _ _) (by rw [← e]; exact fits_id z) (p.fixed d)
  · have g := fits_agree h a
    exact aux _ (g m (𝟙 m) hr) (b.face m β d) (b.mem m β d).1
      (fun _ f hf => g _ f hf) (p.face β g d a)

def fromMatching (hc : Strict c) : Partial c x where
  get _ _ _ h k := partialValue c b h k (coherent_le c)
  nat _ _ _ h k _ f := partial_nat c b (coherent_le c) h k f
  labels _ _ _ _ h g k d a := prescribed_unique c b h k a
    (prescribed_exists c b (coherent_le c) h k).choose_spec
    (prescribed_exists c b (coherent_le c) g d).choose_spec
  compare _ _ _ _ h g k d := partial_compare c b h g k d
  objects _ _ _ h k i := known_objects c b h k i
  left _ _ _ h k l := (known_gives c b h k (fun i _ _ e =>
    False.elim ((show (0 : Fin 2) ≠ 1 by decide) ((l i).symm.trans e)))).left l
  mixed := by
    intro z α h k l r
    have d : Flat z.1 (stdSimplex.asOrderHom z.2) := by
      intro i j u hi
      have w : i = 1 := by
        fin_cases i
        · exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) (l.symm.trans hi))
        · rfl
      have e : j = i := le_antisymm (by rw [w]; exact Fin.le_last _) u
      subst j
      exact ⟨rfl,z.1.map_id i⟩
    have a : Cut (stdSimplex.asOrderHom z.2) 0 := by
      intro i
      fin_cases i
      · exact iff_of_true l le_rfl
      · exact iff_of_false (fun e => (show (1 : Fin 2) ≠ 0 by decide)
          (Eq.trans (Eq.symm r) e)) (show ¬(1 : Fin 2) ≤ 0 by decide)
    rw [(known_gives c b h k d).mixed 0 1 a r]
    exact simplex_edge _ _ _
  projections := by
    intro p i α h k
    obtain ⟨F,V,e⟩ := known_right c b h k (fun _ => rfl)
    rw [e]
    exact V.projections p i (𝟙 _) (fun _ _ _ => rfl)
  local_action := by
    intro m z α h k r i j l t s w
    obtain ⟨F,V,e⟩ := known_right c b h k r
    rw [e]
    exact V.local_action hc l w

theorem glue : Expected.glue.{v} := by
  intro build
  apply Live.of_local
  intro C _ D c hc k x hx b
  obtain ⟨F,v,p,e⟩ := build C D c hc k x hx (fromMatching c b hc)
  exact Live.extend_of_frame c b hx F v p e

end GeoVolumeTwo.MotDayFiberRectification.Frames
