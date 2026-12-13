import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayConstruction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberRectification
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayPowerTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMonoidal
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDayConstruction

/-!
The source is first put in power coordinates on the full image of Yoneda.
For each simplex of the nerve of finite pointed sets, we prescribe the
operations on its boundary and on flags that split as composites. The
relative extension theorem then gives a lift on the whole simplex.
A section of the resulting trivial fibration makes the lifts compatible
with all simplicial operators. The comparison with the source gives the
strong Yoneda functor, and the unary operations over inert maps give the
Segal equivalences.
-/

open Mot Mot.Day MotDay MotDay.Core MotDay.Operations

variable {n k l : ℕ} {P B E T : SSet.{v}}

abbrev composite (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)) :=
  fun i => (φ i).bind ψ

def index (φ : Fin n → Option (Fin k)) (j : Fin k) (a : Fin (arity φ j)) :=
  ((Fintype.equivFin (block φ j)).symm a).val

lemma index_spec (φ : Fin n → Option (Fin k)) (j : Fin k) (a : Fin (arity φ j)) :
    φ (index φ j a) = some j :=
  ((Fintype.equivFin (block φ j)).symm a).property

lemma index_inj (φ : Fin n → Option (Fin k)) (j : Fin k) :
    Function.Injective (index φ j) :=
  fun _ _ h => (Fintype.equivFin (block φ j)).symm.injective (Subtype.ext h)

lemma index_exists (φ : Fin n → Option (Fin k)) (j : Fin k) (i : Fin n)
    (h : φ i = some j) : ∃ a, index φ j a = i := by
  exact ⟨Fintype.equivFin (block φ j) ⟨i,h⟩, by simp [index]⟩

variable (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)) (o : Fin l)

/-- The input positions of the inner operation within one output fiber. -/
def insert (j : Fin (arity ψ o)) (a : Fin (arity φ (index ψ o j))) :
    Fin (arity (composite φ ψ) o) :=
  Fintype.equivFin (block (composite φ ψ) o)
    ⟨index φ (index ψ o j) a, by
      unfold composite
      rw [index_spec φ]
      exact index_spec ψ o j⟩

lemma index_insert (j : Fin (arity ψ o)) (a : Fin (arity φ (index ψ o j))) :
    index (composite φ ψ) o (insert φ ψ o j a) = index φ (index ψ o j) a := by
  simp [index,insert]

lemma insert_injective (j : Fin (arity ψ o)) : Function.Injective (insert φ ψ o j) := by
  intro a b e
  apply index_inj φ (index ψ o j)
  rw [← index_insert, ← index_insert, e]

lemma insert_disjoint (j j' : Fin (arity ψ o)) (h : j ≠ j') (a b) :
    insert φ ψ o j a ≠ insert φ ψ o j' b := by
  intro e
  have t := congrArg (index (composite φ ψ) o) e
  rw [index_insert, index_insert] at t
  have w := congrArg φ t
  rw [index_spec φ, index_spec φ] at w
  exact h (index_inj ψ o (Option.some.inj w))

lemma insert_cover (i : Fin (arity (composite φ ψ) o)) :
    ∃ j a, insert φ ψ o j a = i := by
  have h := index_spec (composite φ ψ) o i
  unfold composite at h
  cases e : φ (index (composite φ ψ) o i) with
  | none => rw [e] at h; contradiction
  | some b =>
    rw [e] at h
    obtain ⟨j,rfl⟩ := index_exists ψ o b h
    obtain ⟨a,ha⟩ := index_exists φ _ _ e
    exact ⟨j,a,index_inj _ _ ((index_insert φ ψ o j a).trans ha)⟩

def substitute (f : ∀ j, power P (arity φ j) ⟶ B)
    (g : ∀ j, power B (arity ψ j) ⟶ E) :
    power P (arity (composite φ ψ) o) ⟶ E :=
  collect (fun j => reindex P (insert φ ψ o j) ≫ f (index ψ o j)) ≫ g o

theorem substitute_linear (hs : MotDay.Expected.linear_substitution.{u,v})
    {f : ∀ j, power P (arity φ j) ⟶ B} {g : ∀ j, power B (arity ψ j) ⟶ E}
    (hf : ∀ j, Linear.{u,v} (f j)) (hg : ∀ j, Linear.{u,v} (g j)) :
    Linear.{u,v} (substitute φ ψ o f g) :=
  hs _ (insert φ ψ o) (insert_injective φ ψ o) (insert_disjoint φ ψ o)
    (insert_cover φ ψ o) (fun j => hf (index ψ o j)) (hg o)

def transition (f : ∀ j, power P (arity φ j) ⟶ B) : power P n ⟶ power B k :=
  collect fun j => select P φ j ≫ f j

lemma select_insert (j : Fin (arity ψ o)) :
    select P (composite φ ψ) o ≫ reindex P (insert φ ψ o j) =
      select P φ (index ψ o j) := by
  ext m x
  funext a
  exact congrArg x (index_insert φ ψ o j a)

lemma transition_comp (f : ∀ j, power P (arity φ j) ⟶ B)
    (g : ∀ j, power B (arity ψ j) ⟶ E) :
    transition φ f ≫ transition ψ g =
      transition (composite φ ψ) (fun i => substitute φ ψ i f g) := by
  ext m x
  funext i
  apply congrArg ((g i).app m)
  funext j
  apply congrArg ((f (index ψ i j)).app m)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (select_insert (P := P) φ ψ i j) m) x).symm

/-- An inert map has exactly one live input over each output. -/
def Inert : Prop := ∀ j, ∃! i, φ i = some j

theorem inert_transition (h : Inert φ) (P : SSet.{v}) :
    ∃ f : ∀ j, power P (arity φ j) ⟶ P, (∀ j, Linear.{u,v} (f j)) ∧
      ∀ j i, φ i = some j → transition φ f ≫ entry P k j = entry P n i := by
  choose ι e uniq using h
  choose a ha using fun j => index_exists φ j (ι j) (e j)
  refine ⟨fun j => entry P _ (a j),?_,?_⟩
  · intro j i t ht _
    have eq := index_inj φ j ((uniq j _ (index_spec φ j i)).trans (ha j).symm)
    subst i
    rw [ht]
    intro J _ b c hc
    exact ⟨c,⟨rfl,rfl⟩,hc⟩
  · intro j i hi
    change entry P n (index φ j (a j)) = _
    rw [ha,uniq j i hi]

theorem unit_transition (P : SSet.{v}) (n : ℕ) :
    ∃ f : ∀ j : Fin n, power P (arity some j) ⟶ P, (∀ j, Linear.{u,v} (f j)) ∧
      transition some f = 𝟙 (power P n) := by
  obtain ⟨f,hf,h⟩ := inert_transition (some : Fin n → Option (Fin n))
    (fun j => ⟨j,rfl,fun i hi => Option.some.inj hi⟩) P
  refine ⟨f,hf,?_⟩
  ext m x
  funext j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j j rfl) m) x

theorem projection_transition (P : SSet.{v}) (i : Fin n) :
    ∃ f : ∀ j : Fin 1, power P (arity (inert n i) j) ⟶ P, (∀ j, Linear.{u,v} (f j)) ∧
      transition (inert n i) f ≫ entry P 1 0 = entry P n i := by
  have h : Inert (inert n i) := by
    intro j
    have e : j = 0 := Subsingleton.elim _ _
    subst j
    refine ⟨i,by simp [inert],?_⟩
    intro a ha
    by_contra ne
    simp [inert,ne] at ha
  obtain ⟨f,hf,t⟩ := inert_transition _ h P
  exact ⟨f,hf,t 0 i (by simp [inert])⟩

/-- Simultaneous substitution with the same parameter in both families. -/
def composeFamily (f : T ⊗ P ⟶ B) (g : T ⊗ B ⟶ E) : T ⊗ P ⟶ E :=
  lift (fst T P) f ≫ g

def familyTransition (f : ∀ j, T ⊗ power P (arity φ j) ⟶ B) :
    T ⊗ power P n ⟶ power B k :=
  collect fun j => (T ◁ select P φ j) ≫ f j

def familySubstitute (f : ∀ j, T ⊗ power P (arity φ j) ⟶ B)
    (g : ∀ j, T ⊗ power B (arity ψ j) ⟶ E) :
    T ⊗ power P (arity (composite φ ψ) o) ⟶ E :=
  composeFamily (collect fun j =>
    (T ◁ reindex P (insert φ ψ o j)) ≫ f (index ψ o j)) (g o)

theorem familyTransition_comp (f : ∀ j, T ⊗ power P (arity φ j) ⟶ B)
    (g : ∀ j, T ⊗ power B (arity ψ j) ⟶ E) :
    composeFamily (familyTransition φ f) (familyTransition ψ g) =
      familyTransition (composite φ ψ) (fun i => familySubstitute φ ψ i f g) := by
  ext m x
  funext i
  apply congrArg ((g i).app m)
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  apply congrArg ((f (index ψ i j)).app m)
  refine Prod.ext ?_ ?_
  · rfl
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (select_insert (P := P) φ ψ i j) m) x.2).symm

def atParameter (t : Vertex T) (f : T ⊗ P ⟶ B) : P ⟶ B :=
  lift (SSet.const t) (𝟙 _) ≫ f

theorem familySubstitute_linear (hs : MotDay.Expected.linear_substitution.{u,v})
    {f : ∀ j, T ⊗ power P (arity φ j) ⟶ B} {g : ∀ j, T ⊗ power B (arity ψ j) ⟶ E}
    (hf : ∀ j t, Linear.{u,v} (atParameter t (f j)))
    (hg : ∀ j t, Linear.{u,v} (atParameter t (g j))) (t : Vertex T) :
    Linear.{u,v} (atParameter t (familySubstitute φ ψ o f g)) :=
  substitute_linear φ ψ o hs (f := fun j => atParameter t (f j))
    (g := fun j => atParameter t (g j)) (fun j => hf j t) (fun j => hg j t)

def binary (A : SSet.{v}) : A ⊗ A ⟶ power A 2 :=
  collect (Fin.cons (α := fun _ => A ⊗ A ⟶ A) (fst A A) (fun _ => snd A A))

lemma binary_separate {d : power P 2 ⟶ E} (hd : Linear.{u,v} d) :
    Separately.{u,v} (binary P ≫ d) := by
  intro x
  constructor
  · rw [← Category.assoc]
    apply hd 1
    · exact rfl
    intro j hj
    have e : j = 0 := by omega
    subst j
    exact ⟨x,rfl⟩
  · rw [← Category.assoc]
    apply hd 0
    · exact rfl
    intro j hj
    have e : j = 1 := by omega
    subst j
    exact ⟨x,rfl⟩

/-- In coordinates where the inert projections are the coordinate maps,
the comparison is the given isomorphism, including in arity zero. -/
theorem strictSegal (D : MonoidalDiagram.{v})
    (c : ∀ r, value D r ≅ power (value D 1) r)
    (hc : ∀ r i, (c r).hom ≫ entry _ r i = projection D r i) (r : ℕ) :
    CategoricalEquivalence (segalMap D r) := by
  have eq : segalMap D r = (c r).hom := by
    ext m x
    funext i
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hc r i) m) x).symm
  rw [eq]
  refine ⟨(c r).inv,?_,?_⟩
  · rw [Iso.hom_inv_id]; exact ⟨Iso.refl _⟩
  · rw [Iso.inv_hom_id]; exact ⟨Iso.refl _⟩

theorem strictCompatible (G : SymmetricMonoidal.{v})
    (c : value G.val 2 ≅ power (value G.val 1) 2)
    (hc : ∀ i, c.hom ≫ entry _ 2 i = projection G.val 2 i)
    (hd : Linear.{u,v} (c.inv ≫ Monoidal.fold G.val)) : Compatible.{u,v} G := by
  refine ⟨_,⟨binary _ ≫ c.inv,?_,?_,?_⟩,binary_separate hd⟩
  · rw [← hc,Category.assoc,Iso.inv_hom_id_assoc]
    exact ⟨Iso.refl _⟩
  · rw [← hc,Category.assoc,Iso.inv_hom_id_assoc]
    exact ⟨Iso.refl _⟩
  · rw [Category.assoc]
    exact ⟨Iso.refl _⟩

open MonoidalClosed MotYonedaFree.Transport

lemma endpoint {A : SSet.{v}} (p : Δ[1] ⟶ A) (i : Fin 2) :
    (evalAt A 1 i).app _ (Named p) = p.app _ (SSet.stdSimplex.const 1 i _) := by
  have h : name p ≫ evalAt A 1 i = atVertex 1 i ≫ p := by
    rw [evalAt, ← Category.assoc, leftUnitor_inv_naturality,
      Category.assoc, ← Category.assoc (𝟙_ SSet ◁ name p),
      whisker_exchange, Category.assoc, ← uncurry_natural_left, Category.comp_id,
      name, uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

variable {F G : SymmetricMonoidal.{v}}

theorem strongOfPath (p : Δ[1] ⟶ Monoidal.Ambient.{v})
    (l : p.app _ (SSet.stdSimplex.const 1 0 _) = Named F.val)
    (r : p.app _ (SSet.stdSimplex.const 1 1 _) = Named G.val)
    {f : value F.val 1 ⟶ value G.val 1}
    (h : Monoidal.Realizes (SSet.yonedaEquiv (p ≫ Monoidal.ev)) f) :
    ∃ j : Vertex (strong F G), component (F := F) (G := G) j f := by
  have e : unname (Named p) = p := by
    have c : SSet.const (X := 𝟙_ SSet) (Named p) = name p := by
      ext m x
      exact (NatTrans.naturality_apply (name p) (SimplexCategory.const m.unop ⦋0⦌ 0).op
        PUnit.unit).symm
    rw [unname,c,name,uncurry_curry,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  refine ⟨⟨(PUnit.unit,Named p),Prod.ext ?_ ?_⟩,?_⟩
  · exact (endpoint p 0 |>.trans l).symm
  · exact (endpoint p 1 |>.trans r).symm
  · change Monoidal.Realizes (SSet.yonedaEquiv (unname (Named p) ≫ Monoidal.ev)) f
    rwa [e]

section Boundary
open SSet
variable {d : ℕ} {m n : SimplexCategory}

/-- On a proper face even a nonconstant flag is already fixed. -/
lemma fixed_image (a : m ⟶ n) (ha : ∃ k, k ∉ Set.range a.toOrderHom)
    (i j : Index m) {l : SimplexCategory} (s : Flag m l) :
    Fixed (a.toOrderHom i) (a.toOrderHom j) (imageFlag a s) := by
  obtain ⟨k,hk⟩ := ha
  have hi : k ≠ a.toOrderHom i := fun e => hk ⟨i,e.symm⟩
  have hj : k ≠ a.toOrderHom j := fun e => hk ⟨j,e.symm⟩
  rcases lt_or_gt_of_ne hi with h|h
  · exact Or.inr (Or.inl ⟨k,h⟩)
  rcases lt_or_gt_of_ne hj with g|g
  · exact Or.inr (Or.inr (Or.inr ⟨k,h,g,Or.inl fun _ ⟨x,_,e⟩ => hk ⟨x,e⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨k,g⟩))

abbrev Simplex (n : SimplexCategory) := CoherentSimplex SSet.Quasicategory true n

variable {ob : Index n → { X : SSet.{v} // X.Quasicategory }}

/-- Boundary values specified on every restriction, before choosing the
remaining flags. Object equality also treats restrictions to vertices. -/
def Agrees (p : Partial ob) (a : m ⟶ n) (Y : Simplex.{v} m)
    (ha : ∃ k, k ∉ Set.range a.toOrderHom) : Prop :=
  Y.ob = (fun i => ob (a.toOrderHom i)) ∧
  ∀ i j l (s : Flag m l) (h : Admissible i j s),
    HEq (Y.act i j l s h) (fixedAction (p.f _ _) (admissible_image a h)
      (fixed_image a ha i j s))

def Extends (p : Partial ob) (Z : Simplex.{v} n) : Prop :=
  Z.ob = ob ∧ ∀ i j l (s : Flag n l) (h : Admissible i j s) (w : Fixed i j s),
    HEq (Z.act i j l s h) (fixedAction (p.f i j) h w)

theorem restrict_eq {p : Partial ob} {Z : Simplex.{v} n} (hz : Extends p Z)
    (a : m ⟶ n) (Y : Simplex.{v} m) (ha : ∃ k, k ∉ Set.range a.toOrderHom)
    (hy : Agrees p a Y ha) : CoherentSimplex.restrict a Z = Y := by
  have e : (CoherentSimplex.restrict a Z).ob = Y.ob :=
    (congrArg (fun o : Index n → { X : SSet.{v} // X.Quasicategory } =>
      fun i => o (a.toOrderHom i)) hz.1).trans hy.1.symm
  have w : ∀ i j l s h, HEq ((CoherentSimplex.restrict a Z).act i j l s h)
      (Y.act i j l s h) := fun i j l s h =>
    (hz.2 _ _ _ _ (admissible_image a h) (fixed_image a ha i j s)).trans (hy.2 i j l s h).symm
  generalize CoherentSimplex.restrict a Z = W at *
  cases W
  cases Y
  dsimp only at e
  cases e
  refine CoherentSimplex.ext_act rfl ?_
  apply heq_of_eq
  funext i j l s h
  exact eq_of_heq (w i j l s h)

theorem boundary_eq {ob : Index ⦋d⦌ → { X : SSet.{v} // X.Quasicategory }}
    {p : Partial ob} {Z : Simplex.{v} ⦋d⦌} (hz : Extends p Z)
    (b : (∂Δ[d] : SSet) ⟶ Categories.{v})
    (hb : ∀ m (x : (∂Δ[d] : SSet).obj m),
      Agrees p (stdSimplex.objEquiv x.val) (b.app m x)
        ((mem_boundary_iff_notMem_range x.val).mp x.property)) :
    ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm Z = b := by
  ext m x
  exact restrict_eq hz (stdSimplex.objEquiv x.val) (b.app m x) _ (hb m x)

open Mot.SmallCategories
variable {A : SSet.{v}} [A.Quasicategory] {r : Index n → ℕ}

omit [A.Quasicategory] in
lemma realize_pre {k l : ℕ} (φ : Fin k → Option (Fin l))
    (t : B ⟶ T) (d : ∀ o, T ⟶ slots.{u,v} A A φ o) :
    t ≫ realizeMap φ d = realizeMap φ (fun o => t ≫ d o) := by
  ext m x
  rfl

lemma fixed_of_eq {i j : Index n} {C D : SSet.{v}}
    (f : flags i j ⟶ Mapping C D)
    (g : (fixedFlags i j).toSSet ⟶ (core (Mapping C D)).toSSet)
    (e : (fixedFlags i j).ι ≫ f = g ≫ (core _).ι)
    {m : SimplexCategory} {s : Flag n m} (h : Admissible i j s) (w : Fixed i j s) :
    actionMap f h = fixedAction g h w := by
  unfold actionMap fixedAction
  apply congrArg family
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op m)) ⟨ULift.up ⟨s,h⟩,w⟩

theorem realizes_fixed (p : Partial (powers A r))
    (φ : ∀ i j, Fin (r i) → Option (Fin (r j)))
    (a : ∀ i j o, (fixedFlags i j).toSSet ⟶ slots.{u,v} A A (φ i j) o)
    (d : ∀ i j o, flags i j ⟶ slots.{u,v} A A (φ i j) o)
    (ha : ∀ i j, realizeMap (φ i j) (a i j) = p.f i j ≫ (core _).ι)
    (hd : ∀ i j o, (fixedFlags i j).ι ≫ d i j o = a i j o)
    {Z : Simplex.{v} n} (hz : Z.ob = powers A r)
    (hz' : ∀ i j m (s : Flag n m) (h : Admissible i j s),
        HEq (Z.act i j m s h) (actionMap (realizeMap (φ i j) (d i j)) h)) :
    Extends p Z := by
  refine ⟨hz,fun i j m s h w => (hz' i j m s h).trans (heq_of_eq ?_)⟩
  apply fixed_of_eq
  rw [realize_pre,show (fun o => (fixedFlags i j).ι ≫ d i j o) = a i j from funext (hd i j)]
  exact ha i j

end Boundary

section Global
open SSet Limits Mot.SmallCategories
variable {S : SSet.{v+1}} (R : (S ⊗ Categories.{v}).Subcomplex)

abbrev baseMap := R.ι ≫ fst S Categories
abbrev targetMap := R.ι ≫ snd S Categories

/-- A condition on simplex pairs stable under all operators can be
solved globally once it can be solved relative to the boundary. -/
theorem globalize (fill : ∀ (n : ℕ) (b : (∂Δ[n] : SSet) ⟶ R.toSSet)
    (x : Δ[n] ⟶ S), b ≫ baseMap R = ∂Δ[n].ι ≫ x →
    ∃ Z : Simplex.{v} ⦋n⦌, (SSet.yonedaEquiv x,Z) ∈ R.obj (op ⦋n⦌) ∧
      ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm Z = b ≫ targetMap R) :
    ∃ D : S ⟶ Categories.{v}, ∀ m (x : S.obj m), (x,D.app m x) ∈ R.obj m := by
  have h : Mot.Kan.Trivial (baseMap R) := by
    apply (MotKan.boundary _).mp
    intro n
    constructor
    intro b x sq
    obtain ⟨Z,hZ,e⟩ := fill n b x sq.w
    let y : R.toSSet _⦋n⦌ := ⟨(SSet.yonedaEquiv x,Z),hZ⟩
    let z := SSet.yonedaEquiv.symm y
    have l : z ≫ baseMap R = x := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      unfold z
      rw [Equiv.apply_symm_apply]
      rfl
    have r : z ≫ targetMap R = SSet.yonedaEquiv.symm Z := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      unfold z
      erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      rfl
    refine ⟨⟨z,?_,l⟩⟩
    ext m a
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · have t : (∂Δ[n].ι ≫ z) ≫ baseMap R = b ≫ baseMap R := by
        rw [Category.assoc,l,sq.w]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app t m) a
    · have t : (∂Δ[n].ι ≫ z) ≫ targetMap R = b ≫ targetMap R := by
        rw [Category.assoc,r,e]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app t m) a
  have : HasLiftingProperty (initial.to S) (baseMap R) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let q : CommSq (initial.to R.toSSet) (initial.to S) (baseMap R) (𝟙 S) := ⟨by simp⟩
  refine ⟨q.lift ≫ targetMap R,fun m x => ?_⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_right m) x
  change (q.lift.app m x).val.1 = x at e
  have a := (q.lift.app m x).property
  change ((q.lift.app m x).val.1,(q.lift.app m x).val.2) ∈ R.obj m at a
  rw [e] at a
  exact a

variable {X A : SSet.{v}} [A.Quasicategory]

/-- Local data that must be constructed from the source and the boundary.
Only the fixed flags carry presheaf operations. The maps on whole cubes
have inputs in the source. -/
structure BoundaryData (y : X ⟶ A) {n : ℕ} (x : Δ[n] ⟶ S)
    (b : (∂Δ[n] : SSet) ⟶ R.toSSet) where
  r : Index ⦋n⦌ → ℕ
  φ : ∀ i j, Fin (r i) → Option (Fin (r j))
  p : Partial (powers A r)
  fixed : ∀ i j o, (fixedFlags i j).toSSet ⟶ slots.{u,v} A A (φ i j) o
  source : ∀ i j o, flags i j ⟶ (core (Mapping (power X (arity (φ i j) o)) A)).toSSet
  realizes : ∀ i j, realizeMap (φ i j) (fixed i j) = p.f i j ≫ (core _).ι
  square : ∀ i j o, CommSq (fixed i j o) (fixedFlags i j).ι
      (induced (restriction.{u,v} y A (arity (φ i j) o))) (source i j o)
  agrees : ∀ m (t : (∂Δ[n] : SSet).obj m),
      Agrees p (stdSimplex.objEquiv t.val) ((b ≫ targetMap R).app m t)
        ((mem_boundary_iff_notMem_range t.val).mp t.property)
  accepts : ∀ (d : ∀ i j o, flags i j ⟶ slots.{u,v} A A (φ i j) o)
      (Z : Simplex.{v} ⦋n⦌), Z.ob = powers A r →
      (∀ i j o, d i j o ≫ induced (restriction.{u,v} y A (arity (φ i j) o)) = source i j o) →
      (∀ i j, realizeMap (φ i j) (d i j) ≫
        (MonoidalClosed.pre (tuple y (r i))).app (power A (r j)) =
        bundleMap (φ i j) (source i j)) →
      (∀ i j m (s : Flag ⦋n⦌ m) (h : Admissible i j s),
        HEq (Z.act i j m s h) (actionMap (realizeMap (φ i j) (d i j)) h)) →
      (SSet.yonedaEquiv x,Z) ∈ R.obj (op ⦋n⦌)

theorem globalTransitions (he : MotDay.Expected.extendTransitions.{u,v})
    (hc : HasSmallColimits.{v,u} A) (y : X ⟶ A) (hd : Yoneda.dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (MotDay.restrict.{u,v} y D))
    (prepare : ∀ n (b : (∂Δ[n] : SSet) ⟶ R.toSSet) (x : Δ[n] ⟶ S),
      b ≫ baseMap R = ∂Δ[n].ι ≫ x → Nonempty (BoundaryData.{u,v} R y x b)) :
    ∃ D : S ⟶ Categories.{v}, ∀ m (x : S.obj m), (x,D.app m x) ∈ R.obj m := by
  apply globalize
  intro n b x w
  obtain ⟨a⟩ := prepare n b x w
  obtain ⟨d,Z,hz,hfix,hsrc,hres,hact⟩ :=
    he hc y hd ht a.r a.φ a.p a.fixed a.source a.realizes a.square
  have h := realizes_fixed a.p a.φ a.fixed d a.realizes hfix hz hact
  exact ⟨Z,a.accepts d Z hz hsrc hres hact,boundary_eq h _ a.agrees⟩

end Global

section Relation
open Mot.SmallCategories SSet
variable {m n : SimplexCategory} {X A : SSet.{v}} [A.Quasicategory]

def flagMap (a : m ⟶ n) (i j : Index m) :
    flags.{v} i j ⟶ flags (a.toOrderHom i) (a.toOrderHom j) where
  app _ := ↾fun t => ⟨⟨imageFlag a t.down.val, admissible_image a t.down.property⟩⟩
  naturality _ _ _ := rfl

abbrev Base := MotDayPowerTransport.Base.{v}

def sizes (x : Base.{v}.obj (op n)) (i : Index n) : ℕ :=
  (x.obj i).size

def pointed (x : Base.{v}.obj (op n)) (i j : Index n) (h : i ≤ j) :
    Fin (sizes x i) → Option (Fin (sizes x j)) :=
  x.map (homOfLE h)

variable (F : MonoidalDiagram.{v}) (y : X ⟶ A)

/-- A target operation on the specified input block for each output.
The restriction is compared with the original action on the entire tuple.
The comparison uses heterogeneous equality to avoid choices of transports. -/
def Related (x : Base.{v}.obj (op n)) (Z : Simplex.{v} n) : Prop :=
  Z.ob = powers A (sizes x) ∧
  ∀ i j (e : i ≤ j),
    ∃ d : ∀ o, flags i j ⟶ slots.{u,v} A A (pointed x i j e) o,
    ∀ l (s : Flag n l) (h : Admissible i j s),
      HEq (Z.act i j l s h) (actionMap (realizeMap (pointed x i j e) d) h) ∧
      ∃ b : Family l (power X (sizes x i)) (power X (sizes x j)),
        HEq ((F.app _ x).act i j l s h) b ∧
        actionMap (realizeMap (pointed x i j e) d ≫
          (MonoidalClosed.pre (tuple y (sizes x i))).app (power A (sizes x j))) h =
          b ≫ tuple y (sizes x j)

lemma related_restrict (a : m ⟶ n) (x : Base.{v}.obj (op n)) (Z : Simplex.{v} n)
    (hz : Related.{u,v} F y x Z) :
    Related.{u,v} F y (Base.map a.op x) (CoherentSimplex.restrict a Z) := by
  refine ⟨?_,?_⟩
  · exact congrArg (fun o : Index n → { C : SSet.{v} // C.Quasicategory } =>
      fun i => o (a.toOrderHom i)) hz.1
  intro i j e
  obtain ⟨d,hd⟩ := hz.2 _ _ (a.toOrderHom.monotone e)
  refine ⟨fun o => flagMap a i j ≫ d o,?_⟩
  intro l s h
  obtain ⟨eq,b,hb,ht⟩ := hd l _ (admissible_image a h)
  refine ⟨eq,b,?_,ht⟩
  rw [NatTrans.naturality_apply]
  exact hb

def relation : (Base.{v} ⊗ Categories.{v}).Subcomplex where
  obj m := {p | Related.{u,v} F y (n := m.unop) p.1 p.2}
  map := by
    intro m l a p h
    exact related_restrict F y a.unop p.1 p.2 h

end Relation

section Application
open Mot.SmallCategories SSet MotYonedaFree
variable {n : SimplexCategory} {X A : SSet.{v}} [A.Quasicategory]

def transitionIndex (x : Base.{v}.obj (op n)) (i j : Index n) :
    Fin (sizes x i) → Option (Fin (sizes x j)) :=
  if h : i ≤ j then pointed x i j h else fun _ => none

/-- The only data over an entire cube are the source operations. -/
structure Preparation (F : MonoidalDiagram.{v}) (y : X ⟶ A)
    {k : ℕ} (x : Base.{v} _⦋k⦌) (b : (∂Δ[k] : SSet) ⟶ Categories.{v}) where
  p : Partial (powers A (sizes x))
  fixed : ∀ i j o, (fixedFlags i j).toSSet ⟶ slots.{u,v} A A (transitionIndex x i j) o
  source : ∀ i j o, flags i j ⟶
    (core (Mapping (power X (arity (transitionIndex x i j) o)) A)).toSSet
  realizes : ∀ i j, realizeMap (transitionIndex x i j) (fixed i j) = p.f i j ≫ (core _).ι
  square : ∀ i j o, CommSq (fixed i j o) (fixedFlags i j).ι
      (induced (restriction.{u,v} y A (arity (transitionIndex x i j) o))) (source i j o)
  agrees : ∀ m (t : (∂Δ[k] : SSet).obj m),
      Agrees p (stdSimplex.objEquiv t.val) (b.app m t)
        ((mem_boundary_iff_notMem_range t.val).mp t.property)
  compares : ∀ i j l (s : Flag ⦋k⦌ l) (h : Admissible i j s),
      ∃ f : Family l (power X (sizes x i)) (power X (sizes x j)),
        HEq ((F.app _ x).act i j l s h) f ∧
        actionMap (bundleMap (transitionIndex x i j) (source i j)) h = f ≫ tuple y (sizes x j)

variable {F : MonoidalDiagram.{v}} {y : X ⟶ A}

def Preparation.data {k : ℕ} (x : Δ[k] ⟶ Base.{v})
    (b : (∂Δ[k] : SSet) ⟶ (relation.{u,v} F y).toSSet)
    (p : Preparation.{u,v} F y (SSet.yonedaEquiv x) (b ≫ targetMap (relation.{u,v} F y))) :
    BoundaryData.{u,v} (relation.{u,v} F y) y x b where
  r := sizes (SSet.yonedaEquiv x)
  φ := transitionIndex (SSet.yonedaEquiv x)
  p := p.p
  fixed := p.fixed
  source := p.source
  realizes := p.realizes
  square := p.square
  agrees := p.agrees
  accepts := by
    intro d Z hz _ hr ha
    refine ⟨hz,fun i j e => ?_⟩
    rw [show pointed (SSet.yonedaEquiv x) i j e = transitionIndex (SSet.yonedaEquiv x) i j
      from (dite_eq_left e).symm]
    refine ⟨d i j,fun l s h => ⟨ha i j l s h,?_⟩⟩
    rw [hr]
    exact p.compares i j l s h

def CanPrepare (F : MonoidalDiagram.{v}) (y : X ⟶ A) : Prop :=
  ∀ k (b : (∂Δ[k] : SSet) ⟶ (relation.{u,v} F y).toSSet) (x : Δ[k] ⟶ Base.{v}),
    b ≫ baseMap (relation.{u,v} F y) = ∂Δ[k].ι ≫ x →
    Nonempty (Preparation.{u,v} F y (SSet.yonedaEquiv x) (b ≫ targetMap (relation.{u,v} F y)))

theorem extendDiagram (he : MotDay.Expected.extendTransitions.{u,v})
    (hc : HasSmallColimits.{v,u} A) (hd : Yoneda.dense.{u,v} y)
    (ht : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      Mot.Kan.Trivial (MotDay.restrict.{u,v} y D))
    (hp : CanPrepare.{u,v} F y) :
    ∃ D : MonoidalDiagram.{v}, ∀ m (x : Base.obj (op m)), Related.{u,v} F y x (D.app _ x) := by
  obtain ⟨D,hD⟩ := globalTransitions (relation.{u,v} F y) he hc y hd ht
    (fun k b x w => ⟨Preparation.data x b (hp k b x w).some⟩)
  exact ⟨D,fun m x => hD (op m) x⟩

end Application

section Presheaves
open MotYonedaFree Mot.Yoneda

theorem valueEquiv {A : SSet.{v}} [A.Quasicategory] {X : SSet.{v}} {y : X ⟶ A}
    {F D : MonoidalDiagram.{v}}
    (h : ∀ m (x : Base.obj (op m)), Related.{u,v} F y x (D.app _ x)) :
    ∃ q : A ⟶ value D 1, CategoricalEquivalence q := by
  have eq : value D 1 = power A 1 :=
    congrArg (fun o : Index ⦋0⦌ → { C : SSet.{v} // C.Quasicategory } => (o 0).val)
      (h ⦋0⦌ (nerveEquiv.symm ⟨1⟩)).1
  rw [eq]
  refine ⟨(MotDayPowerTransport.singleton A).hom,(MotDayPowerTransport.singleton A).inv,?_,?_⟩
  · rw [Iso.hom_inv_id]; exact ⟨Iso.refl _⟩
  · rw [Iso.inv_hom_id]; exact ⟨Iso.refl _⟩

/-- Apply the global lifting argument along the inclusion of the raised
full image. Here F₀ denotes a diagram in power coordinates on that image. -/
theorem presheafDiagram (he : MotDay.Expected.extendTransitions.{u,max (u+1) v})
    (hp : MotDay.Expected.presheafHypotheses.{u,v})
    {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    (F₀ : MonoidalDiagram.{max (u+1) v})
    (prep : ∀ [_h : (raised.{u,v} (presheaves X)).Quasicategory],
      CanPrepare.{u,_} F₀ (inclusion.{u,v} y)) :
    ∃ (_ : (raised.{u,v} (presheaves X)).Quasicategory),
      HasSmallColimits.{_,u} (raised.{u,v} (presheaves X)) ∧
      ∃ (D : MonoidalDiagram.{max (u+1) v})
        (q : raised.{u,v} (presheaves X) ⟶ value D 1),
        CategoricalEquivalence q ∧ ∀ m (x : Base.obj (op m)),
          Related.{u,_} F₀ (inclusion.{u,v} y) x (D.app _ x) := by
  obtain ⟨hA,hc,hden,ht⟩ := hp hs y hr hf hd
  obtain ⟨D,hD⟩ := extendDiagram he hc hden ht prep
  obtain ⟨q,hq⟩ := valueEquiv hD
  exact ⟨hA,hc,D,q,hq,hD⟩

end Presheaves
section Extra
namespace Prism

variable {n m : SimplexCategory} {X Y : Simplex.{v} n}

structure Square (X Y : Simplex.{v} n) where
  app : ∀ i, (X.ob i).val ⟶ (Y.ob i).val
  comm : ∀ i j m s h, X.act i j m s h ≫ app j =
    (SSet.stdSimplex.obj m ◁ app i) ≫ Y.act i j m s h

def Square.restrict (p : Square X Y) (a : m ⟶ n) :
    Square (X.restrict a) (Y.restrict a) where
  app i := p.app (a.toOrderHom i)
  comm _ _ _ _ h := p.comm _ _ _ _ (admissible_image a h)

def side (X Y : Simplex.{v} n) (i : Index n) : Bool → { A : SSet.{v} // A.Quasicategory }
  | false => X.ob i
  | true => Y.ob i

def step (p : Square X Y) (i j : Index n) (m : SimplexCategory) (s : Flag n m)
    (h : Admissible i j s) : ∀ a b : Bool, a ≤ b →
    Family m (side X Y i a).val (side X Y j b).val
  | false, false, _ => X.act i j m s h
  | false, true, _ => X.act i j m s h ≫ p.app j
  | true, false, e => False.elim (by contradiction)
  | true, true, _ => Y.act i j m s h

lemma core_post {A B C : SSet.{v}} {f : Family m A B} (hf : CoreFamily f) (g : B ⟶ C) :
    CoreFamily (f ≫ g) := by
  intro e x
  let a := SSet.Edge.mk' (f.app _ (SSet.stdSimplex.objEquiv.symm e,A.σ 0 x))
  have : IsIso (SSet.HomotopyCategory.homMk a) := hf e x
  have aux {x y : Vertex C} (b : C.Edge x y) (h : IsIso (SSet.HomotopyCategory.homMk b)) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' b.edge)) := by
    obtain ⟨z,r,t⟩ := b
    subst x y
    exact h
  apply aux (a.map g)
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact (SSet.mapHomotopyCategory g).map_isIso _

variable (p : Square X Y)
lemma step_core (i j : Index n) (s : Flag n m) (h : Admissible i j s)
    (a b : Bool) (e : a ≤ b) : CoreFamily (step p i j m s h a b e) := by
  cases a <;> cases b
  · exact X.inv _ _ _ _ _ rfl
  · exact core_post (X.inv _ _ _ _ _ rfl) _
  · contradiction
  · exact Y.inv _ _ _ _ _ rfl

lemma step_comp (i j k : Index n) (s t r : Flag n m) (h : Admissible i j s)
    (g : Admissible j k t) (d : Admissible i k r) (w : ∀ z, r z = s z ∪ t z)
    (a b c : Bool) (e : a ≤ b) (f : b ≤ c) (x) :
    run (step p i k m r d a c (le_trans e f)) x =
      run (step p j k m t g b c f) (run (step p i j m s h a b e) x) := by
  cases a <;> cases b <;> cases c <;> try contradiction
  · exact X.comp _ _ _ _ _ _ _ h g d w x
  · exact congrArg ((p.app k).app _) (X.comp _ _ _ _ _ _ _ h g d w x)
  · have u := congrArg ((p.app k).app _) (X.comp _ _ _ _ _ _ _ h g d w x)
    exact u.trans (congrArg (fun z => run z (run (X.act i j m s h) x)) (p.comm j k m t g))
  · exact Y.comp _ _ _ _ _ _ _ h g d w x

lemma step_natural (i j : Index n) (s : Flag n m) (h : Admissible i j s)
    (a b : Bool) (e : a ≤ b) {l : SimplexCategory} (f : l ⟶ m)
    (g : Admissible i j (s ∘ f.toOrderHom)) :
    step p i j l _ g a b e = (SSet.stdSimplex.map f ▷ _) ≫ step p i j m s h a b e := by
  cases a <;> cases b
  · exact X.natural _ _ _ _ _ _ _ _
  · exact (congrArg (fun z => z ≫ p.app j) (X.natural i j m s h l f g)).trans
      (Category.assoc _ _ _)
  · contradiction
  · exact Y.natural _ _ _ _ _ _ _ _

lemma ordered {i j : Index n} {s : Flag n m} (h : Admissible i j s) : i ≤ j :=
  ((h.2 0).2.2 (h.2 0).1).2

def mixed (c : Index n →o Bool) : Simplex.{v} n where
  ob i := side X Y i (c i)
  act i j m s h := step p i j m s h _ _ (c.monotone (ordered h))
  inv i j m s h _ := step_core p i j s h _ _ _
  natural i j m s h l a g := step_natural p i j s h _ _ _ a g
  unit i m s h w := by
    suffices ∀ a : Bool, ∀ x, run (step p i i m s h a a le_rfl) x = x from this (c i)
    intro a
    cases a
    · exact X.unit i m s h w
    · exact Y.unit i m s h w
  comp i j k m s t r h g d w := step_comp p i j k s t r h g d w _ _ _
    (c.monotone (ordered h)) (c.monotone (ordered g))

lemma mixed_left : mixed p (OrderHom.const _ false) = X := by
  refine CoherentSimplex.ext_act rfl ?_
  exact HEq.rfl

lemma mixed_right : mixed p (OrderHom.const _ true) = Y := by
  refine CoherentSimplex.ext_act rfl ?_
  exact HEq.rfl

lemma mixed_restrict (c : Index n →o Bool) (a : m ⟶ n) :
    (mixed p c).restrict a = mixed (p.restrict a) (c.comp a.toOrderHom) := by
  refine CoherentSimplex.ext_act rfl ?_
  apply heq_of_eq
  funext i j l s h
  suffices ∀ b d (e : b ≤ d), step p _ _ _ _ (admissible_image a h) b d e =
      step (p.restrict a) i j l s h b d e from
    this _ _ (c.monotone (a.toOrderHom.monotone (ordered h)))
  intro b d e
  cases b <;> cases d <;> rfl

lemma mixed_eq {X' Y' : Simplex.{v} n} (q : Square X' Y')
    (ex : X = X') (ey : Y = Y') (eq : ∀ i, HEq (p.app i) (q.app i))
    (c : Index n →o Bool) : mixed p c = mixed q c := by
  subst X' Y'
  have e : p.app = q.app := funext fun i => eq_of_heq (eq i)
  cases p
  cases q
  dsimp only at e
  cases e
  rfl

def cut (t : (Δ[1] : SSet.{v+1}).obj (op n)) : Index n →o Bool where
  toFun i := decide ((SSet.stdSimplex.objEquiv t).toOrderHom i = 1)
  monotone' := by
    intro i j e
    have h := (SSet.stdSimplex.objEquiv t).toOrderHom.monotone e
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    intro a
    rw [a] at h
    exact le_antisymm (show _ ≤ (1 : Fin 2) from Fin.le_last _) h

variable {S : SSet.{v+1}} {D E : S ⟶ Categories.{v}}

structure Transformation (D E : S ⟶ Categories.{v}) where
  sq : ∀ n (x : S.obj (op n)), Square (D.app _ x) (E.app _ x)
  natural : ∀ n (x : S.obj (op n)) m (a : m ⟶ n) i,
    HEq ((sq m (S.map a.op x)).app i) ((sq n x).app (a.toOrderHom i))

variable (t : Transformation D E)
def homotopy : S ⊗ Δ[1] ⟶ Categories.{v} where
  app m := ↾fun z => mixed (t.sq m.unop z.1) (cut z.2)
  naturality := by
    intro m l f
    ext z
    change mixed (t.sq l.unop (S.map f z.1)) (cut ((Δ[1] : SSet.{v+1}).map f z.2)) =
      (mixed (t.sq m.unop z.1) (cut z.2)).restrict f.unop
    erw [mixed_restrict]
    exact mixed_eq (t.sq l.unop (S.map f z.1)) ((t.sq m.unop z.1).restrict f.unop) (NatTrans.naturality_apply D f z.1)
      (NatTrans.naturality_apply E f z.1) (t.natural _ z.1 _ f.unop) _

def path := curry (homotopy t)

lemma path_left : (path t).app _ (SSet.stdSimplex.const 1 0 _) = Named D := by
  have h : atVertex 1 0 ≫ path t = name D := by
    apply uncurry_injective
    rw [path,uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    ext m z
    exact mixed_left (t.sq m.unop z.1)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma path_right : (path t).app _ (SSet.stdSimplex.const 1 1 _) = Named E := by
  have h : atVertex 1 1 ≫ path t = name E := by
    apply uncurry_injective
    rw [path,uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    ext m z
    exact mixed_right (t.sq m.unop z.1)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma evaluate_path (x : Vertex S) :
    path t ≫ MappingCore.evaluate Categories x =
    (λ_ _).inv ≫ (SSet.const x ▷ _) ≫ homotopy t := by
  rw [MappingCore.evaluate,← Category.assoc,leftUnitor_inv_naturality,Category.assoc,
    ← Category.assoc (𝟙_ SSet ◁ path t),whisker_exchange,Category.assoc,
    ← uncurry_natural_left,Category.comp_id,path,uncurry_curry]

local instance : Subsingleton (Index ⦋0⦌) := inferInstanceAs (Subsingleton (Fin 1))
lemma unit_family (U : Simplex.{v} ⦋0⦌) (i j : Index ⦋0⦌)
    (s : Flag ⦋0⦌ ⦋0⦌) (h : Admissible i j s) :
    lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫ U.act i j ⦋0⦌ s h =
      eqToHom (congrArg (fun a => (U.ob a).val) (Subsingleton.elim i j)) := by
  obtain rfl := Subsingleton.elim i j
  ext m x
  let a := SimplexCategory.const m.unop ⦋0⦌ 0
  have g : Admissible i i (s ∘ a.toOrderHom) :=
    ⟨h.1.comp a.toOrderHom.monotone,fun t => h.2 _⟩
  have w : ∀ t, (s ∘ a.toOrderHom) t = {i} := by
    intro t
    ext b
    obtain rfl := Subsingleton.elim i b
    exact iff_of_true (g.2 t).1 rfl
  have e := U.unit i m.unop _ g w x
  rw [U.natural i i ⦋0⦌ s h m.unop a g] at e
  exact e

abbrev topCut := cut (SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋1⦌))

lemma degenerate_edge {U V : Simplex.{v} ⦋0⦌} (q : Square U V) :
    Monoidal.Realizes (mixed (q.restrict (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) topCut)
      (q.app 0) := by
  refine ⟨rfl,rfl,?_⟩
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  let a := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let s : Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
  have h : Admissible 0 1 s := by
    refine ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
    exact fun x _ => ⟨Fin.zero_le _,Fin.le_last _⟩
  have l := unit_family U _ _ _ (admissible_image a h)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun g => g ≫ q.app 0) l).trans
    (Category.id_comp _))

theorem realizes (x : Vertex S) :
    Monoidal.Realizes (SSet.yonedaEquiv (path t ≫ MappingCore.evaluate Categories x))
      ((t.sq ⦋0⦌ x).app 0) := by
  rw [evaluate_path]
  let a := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  change Monoidal.Realizes (mixed (t.sq ⦋1⦌ (S.map a.op x)) topCut) _
  erw [mixed_eq _ ((t.sq ⦋0⦌ x).restrict a) (NatTrans.naturality_apply D a.op x)
    (NatTrans.naturality_apply E a.op x) (t.natural _ x _ a)]
  exact degenerate_edge _

theorem strongMap {F G : SymmetricMonoidal.{v}} (w : Transformation F.val G.val) :
    ∃ j : Vertex (strong F G), component (F := F) (G := G) j
      ((w.sq ⦋0⦌ (nerveEquiv.symm ⟨1⟩)).app 0) :=
  strongOfPath (path w) (path_left w) (path_right w) (realizes w _)

lemma action_pre {i j : Index n} {s : Flag n m} {A B C : SSet.{v}}
    (a : A ⟶ B) (f : flags i j ⟶ Mapping B C) (h : Admissible i j s) :
    actionMap (f ≫ (MonoidalClosed.pre a).app C) h =
      (SSet.stdSimplex.obj m ◁ a) ≫ actionMap f h :=
  MotDay.Core.family_pre a _

def conjugate {A B C D : SSet.{v}} (l : A = B) (r : C = D) (g : B ⟶ D) : A ⟶ C :=
  eqToHom l ≫ g ≫ eqToHom r.symm

lemma conjugate_heq {A B C D : SSet.{v}} (l : A = B) (r : C = D) (g : B ⟶ D) :
    HEq (conjugate l r g) g := by
  subst A C
  simp [conjugate]

lemma commute {A B C D A' B' C' D' : SSet.{v}} (a : A = A') (b : B = B')
    (c : C = C') (d : D = D') {f : Family m A B} {g : Family m C D}
    {f' : Family m A' B'} {g' : Family m C' D'} (l : A' ⟶ C') (r : B' ⟶ D')
    (e : HEq f f') (h : HEq g g') (w : (SSet.stdSimplex.obj m ◁ l) ≫ g' = f' ≫ r) :
    f ≫ conjugate b d r = (SSet.stdSimplex.obj m ◁ conjugate a c l) ≫ g := by
  subst A B C D
  cases e
  cases h
  simpa [conjugate] using w.symm

variable {B A : SSet.{v}} [A.Quasicategory] {y : B ⟶ A} {F G : MonoidalDiagram.{v}}

def InCoordinates (F : MonoidalDiagram.{v}) (B : SSet.{v}) : Prop :=
  ∀ n (x : Base.obj (op n)) (i : Index n),
    ((F.app _ x).ob i).val = power B (sizes x i)

def Across (F G : MonoidalDiagram.{v}) (y : B ⟶ A) : Prop :=
  ∀ n (x : Base.obj (op n)), Related.{u,v} F y x (G.app _ x)

lemma coordinates_of_across (h : Across.{u,v} F G y) : InCoordinates G A :=
  fun n x i => congrArg (fun z : Index n → {C : SSet.{v} // C.Quasicategory} =>
    (z i).val) (h n x).1

def tupleSquare (e : InCoordinates F B) (h : Across.{u,v} F G y)
    (x : Base.obj (op n)) : Square (F.app _ x) (G.app _ x) where
  app i := conjugate (e n x i) (coordinates_of_across h n x i) (tuple y _)
  comm := by
    intro i j m s w
    obtain ⟨d,hd⟩ := (h n x).2 i j (ordered w)
    obtain ⟨g,b,f,q⟩ := hd m s w
    rw [action_pre] at q
    exact commute _ _ _ _ _ _ f g q

def tupleTransformation (e : InCoordinates F B) (h : Across.{u,v} F G y) :
    Transformation F G where
  sq _ x := tupleSquare e h x
  natural := by
    intro n x m a i
    exact (conjugate_heq (e m _ i) (coordinates_of_across h m _ i) (tuple y _)).trans
      (conjugate_heq (e n x _) (coordinates_of_across h n x _) (tuple y _)).symm

def oneIso (e : InCoordinates F B) : B ≅ value F 1 :=
  MotDayPowerTransport.singleton B ≪≫ eqToIso (e ⦋0⦌ (nerveEquiv.symm ⟨1⟩) 0).symm

theorem strongTuple {F G : SymmetricMonoidal.{v}}
    (e : InCoordinates F.val B) (h : Across.{u,v} F.val G.val y) :
    ∃ (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
      component (F := F) (G := G) j f ∧
      (oneIso e).hom ≫ f = y ≫ (oneIso (coordinates_of_across h)).hom := by
  obtain ⟨j,hj⟩ := strongMap (F := F) (G := G) (tupleTransformation e h)
  refine ⟨j,_,hj,?_⟩
  let x : Vertex Base.{v} := nerveEquiv.symm ⟨1⟩
  change ((MotDayPowerTransport.singleton B).hom ≫ eqToHom (e _ x 0).symm) ≫
    (eqToHom (e _ x 0) ≫ tuple y 1 ≫ eqToHom (coordinates_of_across h _ x 0).symm) =
    y ≫ (MotDayPowerTransport.singleton A).hom ≫ eqToHom (coordinates_of_across h _ x 0).symm
  erw [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  rfl
end Prism

namespace Transport
variable {A B C T J : SSet.{v}}

lemma eval_post (b : B ⟶ C) (i : Fin 2) :
    (ihom Δ[1]).map b ≫ evalAt C 1 i = evalAt B 1 i ≫ b := by
  rw [evalAt,evalAt,← Category.assoc,leftUnitor_inv_naturality,Category.assoc,
    ← Category.assoc (𝟙_ SSet ◁ (ihom Δ[1]).map b),whisker_exchange,Category.assoc,
    ← uncurry_natural_left,Category.comp_id,← Category.id_comp ((ihom Δ[1]).map b),
    uncurry_natural_right,Category.assoc,Category.assoc]

def mapFiber {a : A ⟶ C} {b : B ⟶ C} {D E F : SSet.{v}}
    {d : D ⟶ F} {e : E ⟶ F} (p : A ⟶ D) (q : B ⟶ E) (r : C ⟶ F)
    (l : a ≫ r = p ≫ d) (h : b ≫ r = q ≫ e) : fiberProduct a b ⟶ fiberProduct d e where
  app m := ↾fun z => ⟨(p.app m z.val.1,q.app m z.val.2),by
    have s := ConcreteCategory.congr_hom (NatTrans.congr_app l m) z.val.1
    have t := ConcreteCategory.congr_hom (NatTrans.congr_app h m) z.val.2
    exact s.symm.trans ((congrArg (r.app m) z.property).trans t)⟩
  naturality := by
    intro m n f
    ext z
    apply Subtype.ext
    exact Prod.ext (NatTrans.naturality_apply p f _) (NatTrans.naturality_apply q f _)

lemma ends_natural {D E : SSet.{v}} {f g : A ⟶ B} {f' g' : D ⟶ E}
    (p : A ⟶ D) (q : B ⟶ E) (l : f ≫ q = p ≫ f') (r : g ≫ q = p ≫ g') :
    ends f g ≫ (q ⊗ₘ q) = p ≫ ends f' g' := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  refine Prod.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app l m) z
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app r m) z

def mapPaths {D E : SSet.{v}} {f g : A ⟶ B} {f' g' : D ⟶ E}
    (p : A ⟶ D) (q : B ⟶ E) (l : f ≫ q = p ≫ f') (r : g ≫ q = p ≫ g') :
    paths f g ⟶ paths f' g' :=
  mapFiber p ((ihom Δ[1]).map q) (q ⊗ₘ q)
    (ends_natural p q l r)
    (ends_natural _ _ (eval_post q 0).symm (eval_post q 1).symm)

lemma paths_retract {D E : SSet.{v}} {f g : A ⟶ B} {f' g' : D ⟶ E}
    (p : A ⟶ D) (q : B ⟶ E) (p' : D ⟶ A) (q' : E ⟶ B)
    (l : f ≫ q = p ≫ f') (r : g ≫ q = p ≫ g')
    (l' : f' ≫ q' = p' ≫ f) (r' : g' ≫ q' = p' ≫ g)
    (hp : p ≫ p' = 𝟙 _) (hq : q ≫ q' = 𝟙 _) :
    mapPaths p q l r ≫ mapPaths p' q' l' r' = 𝟙 _ := by
  have e : (ihom Δ[1]).map q ≫ (ihom Δ[1]).map q' = 𝟙 _ := by
    rw [← Functor.map_comp,hq,CategoryTheory.Functor.map_id]
  ext m z
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hp m) z.val.1
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) z.val.2

def pathsIso {D E : SSet.{v}} {f g : A ⟶ B} {f' g' : D ⟶ E}
    (p : A ≅ D) (q : B ≅ E) (l : f ≫ q.hom = p.hom ≫ f') (r : g ≫ q.hom = p.hom ≫ g') :
    paths f g ≅ paths f' g' := by
  have l' : f' ≫ q.inv = p.inv ≫ f := by
    rw [Iso.eq_inv_comp,← Category.assoc,← l,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have r' : g' ≫ q.inv = p.inv ≫ g := by
    rw [Iso.eq_inv_comp,← Category.assoc,← r,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  exact ⟨mapPaths _ _ l r,mapPaths _ _ l' r',
    paths_retract _ _ _ _ _ _ _ _ p.hom_inv_id q.hom_inv_id,
    paths_retract _ _ _ _ _ _ _ _ p.inv_hom_id q.inv_hom_id⟩

def mappingIso (q : A ≅ B) (a b : Vertex A) :
    mappingSpace a b ≅ mappingSpace (q.hom.app _ a) (q.hom.app _ b) :=
  pathsIso (Iso.refl _) q (by rw [SSet.const_comp]; rfl) (by rw [SSet.const_comp]; rfl)

lemma contract (q : A ≅ B) (h : Contractible A) : Contractible B := by
  intro n a
  obtain ⟨d,e⟩ := h n (a ≫ q.inv)
  exact ⟨d ≫ q.hom,by rw [← Category.assoc,e,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

lemma initial (q : A ≅ B) (a : Vertex A) (h : ∀ b, Contractible (mappingSpace a b)) :
    ∀ b, Contractible (mappingSpace (q.hom.app _ a) b) := by
  intro b
  have e : q.hom.app _ (q.inv.app _ b) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app q.inv_hom_id _) b
  exact e ▸ contract (mappingIso q a (q.inv.app _ b)) (h _)

def coconeIso (q : A ≅ B) (f : J ⟶ A) (g : J ⟶ B) (e : f ≫ q.hom = g) :
    cocones f ≅ cocones g :=
  pathsIso q ((ihom J).mapIso q)
    (by
      change fixedDiagram f ≫ (ihom J).map q.hom = q.hom ≫ fixedDiagram g
      rw [fixedDiagram, fixedDiagram,Category.assoc,name,← curry_natural_right,
        Category.assoc,e,← Category.assoc]
      rfl)
    (by
      change diagonal J A ≫ (ihom J).map q.hom = q.hom ≫ diagonal J B
      rw [diagonal,diagonal,← curry_natural_right,← curry_natural_left]
      rfl)

theorem smallColimits (q : A ≅ B) (h : HasSmallColimits.{v,u} A) :
    HasSmallColimits.{v,u} B := by
  intro J s g
  obtain ⟨c,hc⟩ := h J s (g ≫ q.inv)
  let z := coconeIso q (g ≫ q.inv) g (by rw [Category.assoc,Iso.inv_hom_id,Category.comp_id])
  exact ⟨z.hom.app _ c,initial z c hc⟩

theorem preserves (q : A ≅ B) : Relations.Preserves.{v,u} q.hom := by
  intro J _ f c hc
  let z := coconeIso q f _ rfl
  exact ⟨z.hom.app _ c,⟨rfl,rfl⟩,initial z c hc⟩

theorem categorical (q : A ≅ B) : CategoricalEquivalence q.hom := by
  refine ⟨q.inv,?_,?_⟩
  · rw [Iso.hom_inv_id]; exact ⟨Iso.refl _⟩
  · rw [Iso.inv_hom_id]; exact ⟨Iso.refl _⟩
end Transport

end Extra
namespace Slots
open MotYonedaFree.Transport Prism
variable {A B T : SSet.{v}} {n k : ℕ}

def vertex (g : Family ⦋0⦌ A B) : A ⟶ B :=
  lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫ g

lemma vertex_family (z : Vertex (Mapping A B)) : vertex (family z) = unname z := by
  have e : (SSet.const (X := 𝟙_ SSet) (SSet.stdSimplex.const 0 0 _)) ≫
      SSet.yonedaEquiv.symm z = SSet.const z := by
    rw [SSet.const_comp]
    congr 1
    have h : (SSet.stdSimplex.const 0 0 (op ⦋0⦌) : (Δ[0] : SSet.{v}) _⦋0⦌) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply SSet.stdSimplex.obj₀Equiv.injective
      exact @Subsingleton.elim (Fin 1) _ _ _
    rw [h]
    exact SSet.yonedaEquiv.apply_symm_apply z
  rw [unname,← e,uncurry_natural_left]
  rfl

lemma vertex_pre (a : A ⟶ B) (f : Family ⦋0⦌ B T) :
    vertex ((Δ[0] ◁ a) ≫ f) = a ≫ vertex f := rfl

lemma realize_entry (φ : Fin n → Option (Fin k)) (f : ∀ o, T ⟶ slots.{u,v} A B φ o)
    (t : Vertex T) (j : Fin k) :
    vertex (family ((realizeMap φ f).app _ t)) ≫ entry B k j =
      select A φ j ≫ unname (((f j).app _ t).val.val) := by
  let b (o : Fin k) := ((f o).app _ t).val.val
  change vertex (family (encode (collect fun o =>
    family (((MonoidalClosed.pre (select A φ o)).app B).app _ (b o))))) ≫ _ = _
  rw [family_encode]
  change vertex (family (((MonoidalClosed.pre (select A φ j)).app B).app _ (b j))) = _
  rw [MotDay.Core.family_pre,vertex_pre,vertex_family]

lemma slot_admissible (φ : Fin n → Option (Fin k)) (j : Fin k)
    (z : Vertex (slots.{u,v} A B φ j)) : admissible.{u,v} A B (arity φ j) z.val.val := by
  have e := z.val.property (𝟙 _)
  change admissible A B _ ((Mapping _ _).map (𝟙 _) z.val.val) at e
  rw [CategoryTheory.Functor.map_id] at e
  exact e

lemma active (φ : Fin n → Option (Fin k)) (f : ∀ o, T ⟶ slots.{u,v} A B φ o)
    (t : Vertex T) (o : Fin k) (all : ∀ i, φ i = some o) :
    Linear.{u,v} (vertex (family ((realizeMap φ f).app _ t)) ≫ entry B k o) := by
  rw [realize_entry]
  have h := (MotDay.Operations.admissible_iff _).mp (slot_admissible φ o ((f o).app _ t))
  intro i a hi ha
  obtain ⟨j,hj⟩ := index_exists φ o i (all i)
  rw [← Category.assoc]
  apply h j
  · change a ≫ entry A n (index φ o j) = _
    rw [hj,hi]
  · intro l hl
    exact ha (index φ o l) (fun e => hl (index_inj φ o (e.trans hj.symm)))

def action (D : MonoidalDiagram.{v}) (φ : Fin n → Option (Fin k)) :
    value D n ⟶ value D k :=
  let e := (nerve.edgeMk (show (⟨n⟩ : PointedArity.{v+1}) ⟶ ⟨k⟩ from φ)).map D
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

def coords {D : MonoidalDiagram.{v}} (e : InCoordinates D A) (r : ℕ) :
    value D r ≅ power A r := eqToIso (e ⦋0⦌ (nerveEquiv.symm ⟨r⟩) 0)

lemma change_action {C D U V C' D' : SSet.{v}}
    (u : C = U) (v' : D = V) (a : C = C') (b : D = D')
    (l : U = C') (r : V = D') {f : Family ⦋0⦌ C D} {g : Family ⦋0⦌ C' D'} (h : HEq f g) :
    (eqToIso l).inv ≫ (eqToHom u.symm ≫ vertex f ≫ eqToHom v') ≫ (eqToIso r).hom =
      vertex g := by
  subst U V C' D'
  cases h
  simp

def arrowFlag : Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
lemma arrowAdm : Admissible 0 1 arrowFlag := by
  refine ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
  exact fun x _ => ⟨Fin.zero_le _,Fin.le_last _⟩

variable {D F : MonoidalDiagram.{v}} [A.Quasicategory] {y : B ⟶ A}

lemma action_slots (h : Across.{u,v} F D y) (φ : Fin n → Option (Fin k)) :
    ∃ (f : ∀ o, flags (n := ⦋1⦌) 0 1 ⟶ slots.{u,v} A A φ o),
      (coords (coordinates_of_across h) n).inv ≫ action D φ ≫
        (coords (coordinates_of_across h) k).hom =
      vertex (actionMap (realizeMap φ f) arrowAdm) := by
  let x := nerve.edgeMk (show (⟨n⟩ : PointedArity.{v+1}) ⟶ ⟨k⟩ from φ)
  obtain ⟨f,hf⟩ := (h ⦋1⦌ x.edge).2 0 1 (by decide)
  refine ⟨f,?_⟩
  exact change_action (congrArg underlying (x.map D).src_eq)
    (congrArg underlying (x.map D).tgt_eq)
    (coordinates_of_across h _ x.edge 0) (coordinates_of_across h _ x.edge 1)
    (coordinates_of_across h _ (nerveEquiv.symm ⟨n⟩) 0)
    (coordinates_of_across h _ (nerveEquiv.symm ⟨k⟩) 0) (hf _ _ arrowAdm).1

lemma fold_linear (h : Across.{u,v} F D y) :
    Linear.{u,v} ((coords (coordinates_of_across h) 2).inv ≫ Monoidal.fold D ≫
      (coords (coordinates_of_across h) 1).hom ≫ entry A 1 0) := by
  let φ : Fin 2 → Option (Fin 1) := fun _ => some 0
  obtain ⟨f,hf⟩ := action_slots h φ
  have eq := congrArg (fun z => z ≫ entry A 1 0) hf
  rw [Category.assoc,Category.assoc] at eq
  exact eq.symm ▸ active φ f (ULift.up ⟨arrowFlag,arrowAdm⟩) 0 (fun _ => rfl)

end Slots
namespace Walk
open SSet HomotopyCategory
variable {A B C T : SSet.{v}}
def I : SSet.{v} where
  obj m := Index m.unop → ULift.{v} Bool
  map f := ↾fun t => t ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

def pt (a : Bool) : Vertex I.{v} := fun _ => ⟨a⟩
def edge (a b : Bool) : I.{v}.Edge (pt a) (pt b) :=
  Edge.mk (fun i => if i.val = 0 then ⟨a⟩ else ⟨b⟩)
    (by funext i; have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _; subst i; rfl)
    (by funext i; have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _; subst i; rfl)

lemma back (a b : Bool) : homMk (edge.{v} a b) ≫ homMk (edge b a) = 𝟙 _ := by
  rw [← homMk_id]
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (fun i => if i.val = 1 then ⟨b⟩ else ⟨a⟩) ?_ ?_ ?_
  all_goals
    funext i
    have e := (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by intro j; omega) i
    rcases e with rfl|rfl <;> rfl

def iso : SSet.HomotopyCategory.mk (pt.{v} false) ≅ SSet.HomotopyCategory.mk (pt true) :=
  ⟨homMk (edge false true),homMk (edge true false),back _ _,back _ _⟩

def endsOnly : I.{v}.Subcomplex where
  obj _ := {t | ∀ i j, t i = t j}
  map := by intro n m a x h i j; exact h _ _

def endsMap (a : Bool → Vertex A) : endsOnly.toSSet ⟶ A where
  app m := ↾fun x => (SSet.const (X := 𝟙_ SSet.{v}) (a (x.val 0).down)).app m PUnit.unit
  naturality := by
    intro m n f
    ext x
    change (SSet.const (X := 𝟙_ SSet.{v}) (a (x.val (f.unop.toOrderHom 0)).down)).app n
      PUnit.unit = _
    rw [x.property _ 0]
    exact NatTrans.naturality_apply (SSet.const (X := 𝟙_ SSet.{v}) (a (x.val 0).down)) f PUnit.unit

lemma liftPair (p : A ⟶ B) (h : Mot.Kan.Trivial p) (a b : Vertex A)
    (e : p.app _ a = p.app _ b) :
    ∃ w : I ⟶ A, w.app _ (pt false) = a ∧ w.app _ (pt true) = b := by
  let z : Bool → Vertex A := fun i => if i then b else a
  have he (i : Bool) : p.app _ (z i) = p.app _ a := by cases i; rfl; exact e.symm
  have : HasLiftingProperty endsOnly.ι p := h _ (show Mono _ by infer_instance)
  let q : CommSq (endsMap z) endsOnly.ι p (SSet.const (p.app _ a)) := by
    constructor
    rw [SSet.comp_const]
    ext m x
    have l := SSet.const_comp (X := 𝟙_ SSet.{v}) (z (x.val 0).down) p
    rw [he] at l
    exact ConcreteCategory.congr_hom (NatTrans.congr_app l m) PUnit.unit
  have aux (i : Bool) : q.lift.app _ (pt i) = z i := by
    have t : (SSet.const (X := 𝟙_ SSet.{v}) (z i)).app (op ⦋0⦌) PUnit.unit = z i := by
      change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
      simp
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_left (op ⦋0⦌))
      ⟨pt i,fun _ _ => rfl⟩).trans t
  exact ⟨q.lift,aux false,aux true⟩

def Bridge (f g : A ⟶ B) : Prop :=
  ∃ w : I ⟶ Mapping A B, w.app _ (pt false) = Named f ∧ w.app _ (pt true) = Named g

lemma Bridge.equiv {f g : A ⟶ B} (h : Bridge f g) : NaturallyEquivalent f g := by
  obtain ⟨w,l,r⟩ := h
  unfold NaturallyEquivalent
  rw [← l,← r]
  exact ⟨(mapHomotopyCategory w).mapIso iso⟩

lemma Bridge.pre {f g : A ⟶ B} (h : Bridge f g) (a : C ⟶ A) : Bridge (a ≫ f) (a ≫ g) := by
  obtain ⟨w,l,r⟩ := h
  exact ⟨w ≫ (MonoidalClosed.pre a).app B,
    (congrArg _ l).trans (MotYonedaFree.namedPre a f),(congrArg _ r).trans (MotYonedaFree.namedPre a g)⟩

lemma Bridge.post {f g : A ⟶ B} (h : Bridge f g) (a : B ⟶ C) : Bridge (f ≫ a) (g ≫ a) := by
  obtain ⟨w,l,r⟩ := h
  exact ⟨w ≫ (ihom A).map a,(congrArg _ l).trans (MotYonedaFree.namedPost f a),
    (congrArg _ r).trans (MotYonedaFree.namedPost g a)⟩

lemma bridge_tuple {n : ℕ} {f g : A ⟶ power B n}
    (h : ∀ i, Bridge (f ≫ entry B n i) (g ≫ entry B n i)) : Bridge f g := by
  choose w l r using h
  let z := curry (collect fun i => uncurry (w i))
  have e (a : Bool) (b : A ⟶ power B n)
      (hb : ∀ i, (w i).app _ (pt a) = Named (b ≫ entry B n i)) :
      z.app _ (pt a) = Named b := by
    have eq : SSet.const (X := 𝟙_ SSet) (pt a) ≫ z = name b := by
      apply uncurry_injective
      rw [uncurry_natural_left,show uncurry z = _ from uncurry_curry _,name,uncurry_curry]
      apply MotDay.Operations.entryExt
      intro i
      have t : SSet.const (X := 𝟙_ SSet) (pt a) ≫ w i = name (b ≫ entry B n i) := by
        rw [SSet.const_comp,hb]
        ext m x
        exact (NatTrans.naturality_apply (name _) (SimplexCategory.const m.unop ⦋0⦌ 0).op
          PUnit.unit).symm
      have s := congrArg uncurry t
      rw [uncurry_natural_left,name,uncurry_curry] at s
      exact s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) PUnit.unit
  exact ⟨z,e _ _ l,e _ _ r⟩

lemma bridge_unique (y : B ⟶ A) (h : Mot.Kan.Trivial (MotDay.restrict.{u,v} y A))
    (f g : A ⟶ A) (hf : Relations.Preserves.{v,u} f) (hg : Relations.Preserves.{v,u} g)
    (w : y ≫ f = y ≫ g) : Bridge f g := by
  have good (a : A ⟶ A) (ha : Relations.Preserves.{v,u} a) :
      Named a ∈ (Yoneda.colimitFunctors.{u,v} A A).obj (op ⦋0⦌) := by
    intro i
    have e : i = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      exact Subsingleton.elim _ _
    rw [e,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
    change Relations.Preserves.{v,u} (MotYonedaFree.Transport.unname (Named a))
    rwa [MotYonedaFree.Transport.unnameNamed]
  obtain ⟨p,l,r⟩ := liftPair _ h ⟨_,good f hf⟩ ⟨_,good g hg⟩
    ((MotYonedaFree.namedPre y f).trans ((congrArg Named w).trans (MotYonedaFree.namedPre y g).symm))
  exact ⟨p ≫ (Yoneda.colimitFunctors.{u,v} A A).ι,congrArg Subtype.val l,congrArg Subtype.val r⟩

lemma cat_of_bridge {f : A ⟶ B} (q : A ≅ B) (h : Bridge f q.hom) :
    CategoricalEquivalence f := by
  refine ⟨q.inv,?_,?_⟩
  · have e := (h.post q.inv).equiv
    rwa [Iso.hom_inv_id] at e
  · have e := (h.pre q.inv).equiv
    rwa [Iso.inv_hom_id] at e
end Walk

namespace Slots
open Prism Walk
variable {A B : SSet.{v}} {n k : ℕ}
variable {D F : MonoidalDiagram.{v}} [A.Quasicategory] {y : B ⟶ A}

def normalized (e : InCoordinates D A) (φ : Fin n → Option (Fin k)) :
    power A n ⟶ power A k := (coords e n).inv ≫ action D φ ≫ (coords e k).hom

omit [A.Quasicategory] in
lemma vertex_post {C : SSet.{v}} (g : Family ⦋0⦌ A B) (a : B ⟶ C) :
    vertex (g ≫ a) = vertex g ≫ a := rfl

lemma natural_action (e : InCoordinates F B) (h : Across.{u,v} F D y)
    (φ : Fin n → Option (Fin k)) :
    tuple y n ≫ normalized (coordinates_of_across h) φ =
      normalized e φ ≫ tuple y k := by
  let x := nerve.edgeMk (show (⟨n⟩ : PointedArity.{v+1}) ⟶ ⟨k⟩ from φ)
  obtain ⟨f,hf⟩ := (h ⦋1⦌ x.edge).2 0 1 (by decide)
  obtain ⟨d,b,g,q⟩ := hf _ _ arrowAdm
  have r := change_action (congrArg underlying (x.map D).src_eq)
    (congrArg underlying (x.map D).tgt_eq)
    (coordinates_of_across h _ x.edge 0) (coordinates_of_across h _ x.edge 1)
    (coordinates_of_across h _ (nerveEquiv.symm ⟨n⟩) 0)
    (coordinates_of_across h _ (nerveEquiv.symm ⟨k⟩) 0) d
  have l := change_action (congrArg underlying (x.map F).src_eq)
    (congrArg underlying (x.map F).tgt_eq)
    (e _ x.edge 0) (e _ x.edge 1)
    (e _ (nerveEquiv.symm ⟨n⟩) 0) (e _ (nerveEquiv.symm ⟨k⟩) 0) g
  rw [action_pre] at q
  exact (congrArg (fun z => tuple y n ≫ z) r).trans ((congrArg vertex q).trans
    (congrArg (fun z => z ≫ tuple y k) l.symm))

def Projections (e : InCoordinates F B) : Prop :=
  ∀ n i, normalized e (inert.{v+1} n i) ≫ entry B 1 0 = entry B n i

def repeatMap (B : SSet.{v}) (n : ℕ) : B ⟶ power B n := collect fun _ => 𝟙 _

lemma inert_index (i : Fin n) (j : Fin (arity (inert.{v+1} n i) 0)) :
    index (inert.{v+1} n i) 0 j = i := by
  have w := index_spec (inert.{v+1} n i) 0 j
  by_contra ne
  simp only [inert] at ne w
  rw [ite_eq_right ne] at w
  contradiction

lemma unary (h : Across.{u,v} F D y) (i : Fin n) :
    ∃ g : A ⟶ A, Relations.Preserves.{v,u} g ∧
      normalized (coordinates_of_across h) (inert.{v+1} n i) ≫ entry A 1 0 =
        entry A n i ≫ g := by
  let φ : Fin n → Option (Fin 1) := inert.{v+1} n i
  obtain ⟨f,hf⟩ := action_slots h φ
  let t : Vertex (flags (n := ⦋1⦌) 0 1) := ULift.up ⟨arrowFlag,arrowAdm⟩
  let z := ((f 0).app _ t).val.val
  have hz := (MotDay.Operations.admissible_iff _).mp (slot_admissible φ 0 ((f 0).app _ t))
  have a : φ i = some 0 := by simp [φ,inert]
  obtain ⟨j,_⟩ := index_exists φ 0 i a
  refine ⟨repeatMap A _ ≫ MotYonedaFree.Transport.unname z,hz j (repeatMap A (arity φ 0)) rfl ?_,?_⟩
  · intro l ne
    exact False.elim (ne (index_inj φ 0 ((inert_index i l).trans (inert_index i j).symm)))
  · have w : select A φ 0 = entry A n i ≫ repeatMap A _ := by
      apply MotDay.Operations.entryExt
      intro l
      change entry A n (index φ 0 l) = entry A n i
      exact congrArg (entry A n) (inert_index i l)
    have r := realize_entry φ f t 0
    rw [w,Category.assoc] at r
    exact (congrArg (fun z => z ≫ entry A 1 0) hf).trans r

lemma inert_bridge (e : InCoordinates F B) (he : Projections e)
    (h : Across.{u,v} F D y) (ht : Mot.Kan.Trivial (MotDay.restrict.{u,v} y A))
    (i : Fin n) :
    Bridge (normalized (coordinates_of_across h) (inert.{v+1} n i) ≫ entry A 1 0)
      (entry A n i) := by
  let φ : Fin n → Option (Fin 1) := inert.{v+1} n i
  obtain ⟨g,hg,r⟩ := unary h i
  have w : y ≫ g = y ≫ 𝟙 A := by
    have l : repeatMap B n ≫ tuple y n ≫ entry A n i = y := rfl
    calc
      _ = (repeatMap B n ≫ tuple y n ≫ entry A n i) ≫ g := by rw [l]
      _ = repeatMap B n ≫ tuple y n ≫ normalized (coordinates_of_across h) φ ≫ entry A 1 0 := by
        erw [Category.assoc,Category.assoc,r]
      _ = repeatMap B n ≫ normalized e φ ≫ tuple y 1 ≫ entry A 1 0 := by
        rw [← Category.assoc (tuple y n),natural_action e h,Category.assoc]
      _ = repeatMap B n ≫ (normalized e φ ≫ entry B 1 0) ≫ y := rfl
      _ = _ := by erw [he]; rfl
  have l := (bridge_unique y ht g (𝟙 A) hg (Transport.preserves (Iso.refl A)) w).pre
    (entry A n i)
  rw [Category.comp_id] at l
  erw [r]
  exact l

def comparison (d : InCoordinates D A) (r : ℕ) :
    value D r ≅ power (value D 1) r := coords d r ≪≫ MotDayPowerTransport.tupleIso (oneIso d) r

lemma projection_bridge (e : InCoordinates F B) (he : Projections e)
    (h : Across.{u,v} F D y) (ht : Mot.Kan.Trivial (MotDay.restrict.{u,v} y A))
    (i : Fin n) : Bridge (projection D n i)
      ((comparison (coordinates_of_across h) n).hom ≫ entry _ n i) := by
  let d := coordinates_of_across h
  have l := inert_bridge e he h ht i
  change Bridge (((coords d n).inv ≫ projection D n i ≫ (coords d 1).hom) ≫ entry A 1 0)
    (entry A n i) at l
  rw [Category.assoc,Category.assoc] at l
  change Bridge ((coords d n).inv ≫ projection D n i ≫ (oneIso d).inv) _ at l
  have s := (l.pre (coords d n).hom).post (oneIso d).hom
  rw [Iso.hom_inv_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id] at s
  exact s

theorem segal (e : InCoordinates F B) (he : Projections e)
    (h : Across.{u,v} F D y) (ht : Mot.Kan.Trivial (MotDay.restrict.{u,v} y A))
    (r : ℕ) : CategoricalEquivalence (segalMap D r) :=
  cat_of_bridge (comparison (coordinates_of_across h) r)
    (bridge_tuple fun i => projection_bridge e he h ht i)

omit [A.Quasicategory] in
lemma transport_linear (q : A ≅ B) (f : power A n ⟶ A) (hf : Linear.{u,v} f) :
    Linear.{u,v} (tuple q.inv n ≫ f ≫ q.hom) := by
  intro i a hi ha
  let t := q.hom ≫ a ≫ tuple q.inv n
  have w (j) : t ≫ entry A n j = q.hom ≫ (a ≫ entry B n j) ≫ q.inv := rfl
  have h : Relations.Preserves.{v,u} (t ≫ f) := by
    apply hf i
    · rw [w,hi,Category.id_comp,Iso.hom_inv_id]
    intro j hj
    obtain ⟨x,hx⟩ := ha j hj
    rw [w,hx,SSet.const_comp,SSet.comp_const]
    exact ⟨_,rfl⟩
  have u' := MotDay.preservesComp (Transport.preserves q.symm)
    (MotDay.preservesComp h (Transport.preserves q))
  change Relations.Preserves.{v,u} (q.inv ≫ (t ≫ f) ≫ q.hom) at u'
  unfold t at u'
  simp only [Category.assoc,Iso.inv_hom_id_assoc] at u'
  exact u'

theorem compatible {G : SymmetricMonoidal.{v}} (e : InCoordinates F B) (he : Projections e)
    (h : Across.{u,v} F G.val y) (ht : Mot.Kan.Trivial (MotDay.restrict.{u,v} y A)) :
    Compatible.{u,v} G := by
  let d := coordinates_of_across h
  let c := comparison d 2
  have l : Linear.{u,v} (c.inv ≫ Monoidal.fold G.val) := by
    have m := fold_linear h
    change Linear.{u,v} ((coords d 2).inv ≫ Monoidal.fold G.val ≫ (oneIso d).inv) at m
    have k := transport_linear (oneIso d) _ m
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id] at k
    exact k
  let s := binary (value G.val 1) ≫ c.inv
  have r (i : Fin 2) : NaturallyEquivalent (s ≫ projection G.val 2 i)
      (binary (value G.val 1) ≫ entry _ 2 i) := by
    have k := ((projection_bridge e he h ht i).pre s).equiv
    change NaturallyEquivalent _ ((binary _ ≫ c.inv) ≫ c.hom ≫ entry _ _ i) at k
    have z : s ≫ c.hom ≫ entry _ 2 i = binary _ ≫ entry _ 2 i := by
      unfold s
      rw [Category.assoc,Iso.inv_hom_id_assoc]
    rw [z] at k
    exact k
  refine ⟨_,⟨s,r 0,r 1,?_⟩,binary_separate l⟩
  exact ⟨Iso.refl _⟩

/-- Given a presentation in power coordinates, only the prescribed boundary
operations are needed to obtain the coherent strong functor. -/
theorem extendStrong (he : MotDay.Expected.extendTransitions.{u,v})
    (hc : HasSmallColimits.{v,u} A) (hd : Yoneda.dense.{u,v} y)
    (ht : ∀ (T : SSet.{v}) [T.Quasicategory], HasSmallColimits.{v,u} T →
      Mot.Kan.Trivial (MotDay.restrict.{u,v} y T))
    (F : SymmetricMonoidal.{v}) (e : InCoordinates F.val B) (hp : Projections e)
    (prep : CanPrepare.{u,v} F.val y) :
    ∃ (G : SymmetricMonoidal.{v}) (q : A ⟶ value G.val 1)
      (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
      CategoricalEquivalence q ∧ component (F := F) (G := G) j f ∧
      (oneIso e).hom ≫ f = y ≫ q ∧
      HasSmallColimits.{v,u} (value G.val 1) ∧ Compatible.{u,v} G := by
  obtain ⟨D,hD⟩ := extendDiagram he hc hd ht prep
  have h : Across.{u,v} F.val D y := hD
  let G : SymmetricMonoidal.{v} := ⟨D,segal e hp h (ht A hc)⟩
  let q := oneIso (coordinates_of_across h)
  obtain ⟨j,f,hj,w⟩ := strongTuple (F := F) (G := G) e h
  exact ⟨G,q.hom,j,f,Transport.categorical q,hj,w,Transport.smallColimits q hc,
    compatible e hp h (ht A hc)⟩

end Slots
namespace Compose
open SSet MotMappingCore.Pointwise Slots MotYonedaFree.Transport
variable {A B C : SSet.{v}}

lemma good_family [B.Quasicategory] (f : Family ⦋1⦌ A B) (hf : CoreFamily f) :
    Good (encode f) := by
  apply detect
  intro x
  have e : (MappingCore.evaluate B x).app _ (encode f) =
      f.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),A.σ 0 x) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [MotMappingCore.Pointwise.Prism.evaluate_un,MotMappingCore.Pointwise.Prism.un,
      encode,Equiv.symm_apply_apply,uncurry_curry]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change f.app _ (_,A.map (⦋1⦌.const ⦋0⦌ 0).op x) = _
    rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    rfl
  rw [e]
  exact hf _ _

lemma face_eq (f : Family ⦋1⦌ A B) (i : Fin 2) :
    (Mapping A B).δ i (encode f) =
      Named (vertex ((stdSimplex.δ i ▷ A) ≫ f)) := by
  have e := family_natural (encode f) (SimplexCategory.δ i)
  rw [family_encode] at e
  change (Mapping A B).δ i (encode f) =
    Named (vertex ((stdSimplex.map (SimplexCategory.δ i) ▷ A) ≫ f))
  rw [← e,vertex_family,MotYonedaFree.Transport.namedUnname]
  rfl

lemma family_equiv [B.Quasicategory] (f : Family ⦋1⦌ A B) (hf : CoreFamily f) :
    NaturallyEquivalent (vertex ((stdSimplex.δ 1 ▷ A) ≫ f))
      (vertex ((stdSimplex.δ 0 ▷ A) ≫ f)) := by
  have t := good_family f hf
  unfold Good at t
  unfold NaturallyEquivalent
  rw [← face_eq,← face_eq]
  exact ⟨asIso (HomotopyCategory.homMk (Edge.mk' (encode f)))⟩

def diag : Flag ⦋2⦌ ⦋1⦌ :=
  fun i => if i.val = 0 then imageFlag (SimplexCategory.δ 1) arrowFlag 0 else Set.univ

lemma diag_admissible : Admissible 0 2 diag := by
  refine ⟨?_,?_⟩
  · intro i j hij
    unfold diag
    by_cases h : j.val = 0
    · have hi : i.val = 0 := Nat.eq_zero_of_le_zero (le_trans hij (le_of_eq h))
      simp only [h,hi,ite_true,Set.Subset.rfl]
    · rw [ite_eq_right h]; exact Set.subset_univ _
  intro i
  refine ⟨?_,?_,fun x _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩
  · unfold diag
    split
    · exact ⟨0,Set.mem_univ _,rfl⟩
    · exact Set.mem_univ _
  · unfold diag
    split
    · exact ⟨1,Set.mem_univ _,rfl⟩
    · exact Set.mem_univ _

lemma vertex_comp {n : SimplexCategory} (Z : Simplex.{v} n) (i j k : Index n)
    (s t r : Flag n ⦋0⦌) (h : Admissible i j s) (g : Admissible j k t)
    (d : Admissible i k r) (w : ∀ z, r z = s z ∪ t z) :
    vertex (Z.act i k _ r d) = vertex (Z.act i j _ s h) ≫ vertex (Z.act j k _ t g) := by
  ext m x
  let a := SimplexCategory.const m.unop ⦋0⦌ 0
  have liftH {i j} {s : Flag n ⦋0⦌} (l : Admissible i j s) :
      Admissible i j (s ∘ a.toOrderHom) :=
    ⟨l.1.comp a.toOrderHom.monotone,fun t => l.2 _⟩
  have p := Z.comp i j k m.unop _ _ _ (liftH h) (liftH g) (liftH d) (fun z => w _) x
  rw [Z.natural _ _ _ _ d _ a,Z.natural _ _ _ _ g _ a,Z.natural _ _ _ _ h _ a] at p
  exact p

lemma diag_union (z : Index ⦋0⦌) :
    (diag ∘ (SimplexCategory.δ 0).toOrderHom) z =
      imageFlag (SimplexCategory.δ 2) arrowFlag z ∪
      imageFlag (SimplexCategory.δ 0) arrowFlag z := by
  have e : z = 0 := @Subsingleton.elim (Fin 1) _ _ _
  subst z
  change Set.univ = _
  refine Set.eq_univ_of_forall (fun i => ?_) |>.symm
  have hi := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 from by intro j; omega) i
  rcases hi with rfl|rfl|rfl
  · exact Or.inl ⟨0,Set.mem_univ _,rfl⟩
  · exact Or.inl ⟨1,Set.mem_univ _,rfl⟩
  · exact Or.inr ⟨1,Set.mem_univ _,rfl⟩

lemma triangle_equiv (Z : Simplex.{v} ⦋2⦌) :
    NaturallyEquivalent (edgeFunctor (Z.restrict (SimplexCategory.δ 1)))
      (edgeFunctor (Z.restrict (SimplexCategory.δ 2)) ≫
       edgeFunctor (Z.restrict (SimplexCategory.δ 0))) := by
  have : (Z.ob 2).val.Quasicategory := (Z.ob 2).property
  have l := family_equiv _ (Z.inv _ _ _ _ diag_admissible rfl)
  have cut (i : Fin 2) : Admissible 0 2 (diag ∘ (SimplexCategory.δ i).toOrderHom) :=
    ⟨diag_admissible.1.comp (SimplexCategory.δ i).toOrderHom.monotone,
      fun _ => diag_admissible.2 _⟩
  erw [← Z.natural _ _ _ _ diag_admissible _ _ (cut 1),
    ← Z.natural _ _ _ _ diag_admissible _ _ (cut 0)] at l
  have w := vertex_comp Z 0 1 2 _ _ _ (admissible_image (SimplexCategory.δ 2) arrowAdm)
    (admissible_image (SimplexCategory.δ 0) arrowAdm) (cut 0) diag_union
  rw [w] at l
  have e : diag ∘ (SimplexCategory.δ 1).toOrderHom = imageFlag (SimplexCategory.δ 1) arrowFlag := by
    funext j
    have h : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
    subst j
    rfl
  simp only [e] at l
  exact l

lemma triangle_transport {U V W : SSet.{v}} {a : A ⟶ B} {b : B ⟶ C}
    {d : A ⟶ C} {f : U ⟶ V} {g : V ⟶ W}
    (l : A = U) (r : B = V) (t : C = W)
    (ha : eqToHom l.symm ≫ a ≫ eqToHom r = f)
    (hb : eqToHom r.symm ≫ b ≫ eqToHom t = g)
    (hd : NaturallyEquivalent d (a ≫ b)) :
    NaturallyEquivalent (eqToHom l.symm ≫ d ≫ eqToHom t) (f ≫ g) := by
  subst U V W
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at ha hb ⊢
  rwa [← ha,← hb]

lemma compose_realizes (Z : Simplex.{v} ⦋2⦌) {f : A ⟶ B} {g : B ⟶ C}
    (hf : Monoidal.Realizes (Z.restrict (SimplexCategory.δ 2)) f)
    (hg : Monoidal.Realizes (Z.restrict (SimplexCategory.δ 0)) g) :
    ∃ d : A ⟶ C, Monoidal.Realizes (Z.restrict (SimplexCategory.δ 1)) d ∧
      NaturallyEquivalent d (f ≫ g) := by
  obtain ⟨l,r,hf⟩ := hf
  obtain ⟨_,t,hg⟩ := hg
  exact ⟨_,⟨l,t,rfl⟩,triangle_transport l r t hf hg (triangle_equiv Z)⟩

variable {F G H : SymmetricMonoidal.{v}}

lemma at_zero {T : SSet.{v}} (x : Vertex A) (a : Vertex T) :
    (SSet.const x).app _ a = x := by
  change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  simp

lemma side0 (p : Δ[1] ⟶ A) :
    A.δ 1 (SSet.yonedaEquiv p) = p.app _ (stdSimplex.const 1 0 _) := by
  refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) p).trans ?_
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ p) = _
  rw [stdSimplex.δ_one_eq_const,SSet.const_comp,SSet.yonedaEquiv_const]
  rfl

lemma side1 (p : Δ[1] ⟶ A) :
    A.δ 0 (SSet.yonedaEquiv p) = p.app _ (stdSimplex.const 1 1 _) := by
  refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) p).trans ?_
  change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ p) = _
  rw [stdSimplex.δ_zero_eq_const,SSet.const_comp,SSet.yonedaEquiv_const]
  rfl

lemma from_strong (j : Vertex (strong F G)) :
    ∃ e : Monoidal.Ambient.{v} _⦋1⦌,
      Monoidal.Ambient.δ 1 e = Named F.val ∧ Monoidal.Ambient.δ 0 e = Named G.val ∧
      ∀ f, component (F := F) (G := G) j f → Monoidal.Realizes (Monoidal.ev.app _ e) f := by
  let p := unname ((forgetEndpoints _ _).app _ j)
  refine ⟨SSet.yonedaEquiv p,?_,?_,?_⟩
  · have w := congrArg Prod.fst j.property
    change _ = (evalAt _ 1 0).app _ ((forgetEndpoints _ _).app _ j) at w
    rw [← MotYonedaFree.Transport.namedUnname ((forgetEndpoints _ _).app _ j),endpoint] at w
    exact (side0 p).trans (w.symm.trans (at_zero _ _))
  · have w := congrArg Prod.snd j.property
    change _ = (evalAt _ 1 1).app _ ((forgetEndpoints _ _).app _ j) at w
    rw [← MotYonedaFree.Transport.namedUnname ((forgetEndpoints _ _).app _ j),endpoint] at w
    exact (side1 p).trans (w.symm.trans (at_zero _ _))
  · intro f h
    rw [← SSet.yonedaEquiv_comp]
    exact h

theorem strong_comp (ha : Monoidal.Expected.ambient.{v})
    (j : Vertex (strong F G)) (k : Vertex (strong G H))
    {f : value F.val 1 ⟶ value G.val 1} {g : value G.val 1 ⟶ value H.val 1}
    (hj : component (F := F) (G := G) j f) (hk : component (F := G) (G := H) k g) :
    ∃ (w : Vertex (strong F H)) (l : value F.val 1 ⟶ value H.val 1),
      component (F := F) (G := H) w l ∧ NaturallyEquivalent l (f ≫ g) := by
  have : Monoidal.Ambient.{v}.Quasicategory := ha.1.choose_spec.1
  obtain ⟨a,s,t,hf⟩ := from_strong (F := F) (G := G) j
  obtain ⟨b,r,u',hg⟩ := from_strong (F := G) (G := H) k
  let e : Monoidal.Ambient.Edge (Named F.val) (Named G.val) := Edge.mk a s t
  let d : Monoidal.Ambient.Edge (Named G.val) (Named H.val) := Edge.mk b r u'
  obtain ⟨⟨z,c⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated d.toTruncated
  let q := Edge.ofTruncated z
  let S : Edge.CompStruct e d q := Edge.CompStruct.ofTruncated c
  let L := S.map Monoidal.ev
  have h₁ : Monoidal.Realizes (Categories.δ 2 L.simplex) f := L.d₂.symm ▸ hf f hj
  have h₂ : Monoidal.Realizes (Categories.δ 0 L.simplex) g := L.d₀.symm ▸ hg g hk
  obtain ⟨l,hl,he⟩ := compose_realizes L.simplex h₁ h₂
  let p := SSet.yonedaEquiv.symm q.edge
  have w : SSet.yonedaEquiv p = q.edge := Equiv.apply_symm_apply _ _
  have w₁ := (side0 p).symm.trans ((congrArg (Monoidal.Ambient.δ 1) w).trans q.src_eq)
  have w₂ := (side1 p).symm.trans ((congrArg (Monoidal.Ambient.δ 0) w).trans q.tgt_eq)
  have h₃ : Monoidal.Realizes (SSet.yonedaEquiv (p ≫ Monoidal.ev)) l := by
    rw [SSet.yonedaEquiv_comp,w]
    change Monoidal.Realizes (Categories.δ 1 L.simplex) l at hl
    rw [L.d₁] at hl
    exact hl
  obtain ⟨w',hw⟩ := strongOfPath (F := F) (G := H) p w₁ w₂ h₃
  exact ⟨w',l,hw,he⟩

open Prism MotYonedaFree Mot.Yoneda

/-- The source data used by the coherent extension argument.
The factor is through the full image, so y need not be a monomorphism. -/
def PreparedModel {X : SSet.{u+1}} (y : X ⟶ presheaves X)
    (F : SymmetricMonoidal.{max (u+1) v}) (e : raised.{u,v} X ⟶ value F.val 1) : Prop :=
  ∃ (D : SymmetricMonoidal.{max (u+1) v})
    (r : raised.{u,v} X ⟶ raised.{u,v} (fullImage y).toSSet)
    (c : InCoordinates D.val (raised.{u,v} (fullImage y).toSSet))
    (k : Vertex (strong F D)) (a : value F.val 1 ⟶ value D.val 1),
    r ≫ inclusion.{u,v} y = raise.{u+1,v}.map y ∧
    Projections c ∧ component (F := F) (G := D) k a ∧
    NaturallyEquivalent (e ≫ a) (r ≫ (oneIso c).hom) ∧
    ∀ [_h : (raised.{u,v} (presheaves X)).Quasicategory],
      CanPrepare.{u,_} D.val (inclusion.{u,v} y)

theorem assemble (ha : Monoidal.Expected.ambient.{max (u+1) v})
    (he : MotDay.Expected.extendTransitions.{u,max (u+1) v})
    (hp : MotDay.Expected.presheafHypotheses.{u,v})
    (X : SSet.{u+1}) [X.Quasicategory] (hs : Small.{u} X.N)
    (F : SymmetricMonoidal.{max (u+1) v}) (e : raised.{u,v} X ⟶ value F.val 1)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    (pm : PreparedModel.{u,v} y F e) :
    ∃ (G : SymmetricMonoidal.{max (u+1) v})
      (q : raised.{u,v} (presheaves X) ⟶ value G.val 1)
      (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
      CategoricalEquivalence q ∧ component (F := F) (G := G) j f ∧
      NaturallyEquivalent (e ≫ f) (raise.{u+1,v}.map y ≫ q) ∧
      HasSmallColimits.{_,u} (value G.val 1) ∧ Mot.Day.Compatible.{u,_} G := by
  obtain ⟨hA,hc,hy,ht⟩ := hp hs y hr hf hd
  obtain ⟨D,r,c,k,a,fac,pr,hk,ea,prep⟩ := pm
  obtain ⟨G,q,j,f,hq,hj,eq,co,cm⟩ := extendStrong he hc hy ht D c pr prep
  obtain ⟨w,l,hw,hl⟩ := strong_comp (F := F) (G := D) (H := G) ha k j hk hj
  have h₁ := MotYonedaFree.whisker hl e (𝟙 _)
  rw [Category.comp_id,Category.comp_id] at h₁
  have h₂ := MotYonedaFree.whisker ea (𝟙 _) f
  rw [Category.id_comp,Category.id_comp,Category.assoc,Category.assoc,eq,
    ← Category.assoc r,fac] at h₂
  exact ⟨G,q,w,l,hq,hw,⟨h₁.some ≪≫ h₂.some⟩,co,cm⟩
end Compose
namespace Recover
open SSet Mot.SmallCategories
variable {A B C T : SSet.{v}} {n k : ℕ}

def sectionOf (a : Vertex A) (φ : Fin n → Option (Fin k)) (o : Fin k) :
    power A (arity φ o) ⟶ power A n :=
  collect fun i => if h : φ i = some o then
    entry A _ (Fintype.equivFin (block φ o) ⟨i,h⟩) else SSet.const a

lemma section_eq (a : Vertex A) (φ : Fin n → Option (Fin k)) (o : Fin k) :
    sectionOf a φ o ≫ select A φ o = 𝟙 _ := by
  apply MotDay.Operations.entryExt
  intro j
  change (if h : φ (index φ o j) = some o then
    entry A _ (Fintype.equivFin (block φ o) ⟨index φ o j,h⟩) else SSet.const a) = entry A _ j
  rw [dite_eq_left (index_spec φ o j)]
  exact congrArg (entry A _) ((Fintype.equivFin (block φ o)).apply_symm_apply j)

lemma family_post {m : SimplexCategory} (f : B ⟶ C) (z : (Mapping A B).obj (op m)) :
    family (((ihom A).map f).app _ z) = family z ≫ f := by
  rw [family,family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Category.assoc]

def extract (a : Vertex A) (φ : Fin n → Option (Fin k)) (o : Fin k) :
    Mapping (power A n) (power B k) ⟶ Mapping (power A (arity φ o)) B :=
  (ihom _).map (entry B k o) ≫ (MonoidalClosed.pre (sectionOf a φ o)).app B

lemma extract_bundle (a : Vertex A) (φ : Fin n → Option (Fin k))
    (f : ∀ o, T ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet) (o : Fin k) :
    bundleMap φ f ≫ extract a φ o = f o ≫ (core _).ι := by
  ext m z
  apply Function.LeftInverse.injective (@encode_family _ _ m.unop)
  let b (j) := ((f j).app m z).val
  change family (((MonoidalClosed.pre (sectionOf a φ o)).app B).app _
    (((ihom _).map (entry B k o)).app _ (encode (collect fun j =>
      family (((MonoidalClosed.pre (select A φ j)).app B).app _ (b j)))))) = family (b o)
  rw [MotDay.Core.family_pre,family_post,family_encode]
  change (_ ◁ sectionOf a φ o) ≫
    family (((MonoidalClosed.pre (select A φ o)).app B).app _ (b o)) = _
  rw [MotDay.Core.family_pre,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,
    section_eq,MonoidalCategory.whiskerLeft_id,Category.id_comp]

lemma bundle_injective (a : Vertex A) (φ : Fin n → Option (Fin k))
    (f g : ∀ o, T ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet)
    (e : bundleMap φ f = bundleMap φ g) : f = g := by
  funext o
  apply (cancel_mono (core _).ι).mp
  rw [← extract_bundle a φ f o,← extract_bundle a φ g o,e]

lemma restriction_entry (y : A ⟶ B) (φ : Fin n → Option (Fin k)) (o : Fin k) :
    tuple y n ≫ select B φ o = select A φ o ≫ tuple y (arity φ o) := rfl

lemma restrict_bundle (y : A ⟶ B) (φ : Fin n → Option (Fin k))
    (d : ∀ o, T ⟶ slots.{u,v} B C φ o) :
    realizeMap φ d ≫ (MonoidalClosed.pre (tuple y n)).app (power C k) =
      bundleMap φ (fun o => d o ≫ induced (restriction.{u,v} y C (arity φ o))) := by
  ext m z
  apply Function.LeftInverse.injective (@encode_family _ _ m.unop)
  let b (j) := ((d j).app m z).val.val
  change family (((MonoidalClosed.pre (tuple y n)).app (power C k)).app _
    (encode (collect fun j => family (((MonoidalClosed.pre (select B φ j)).app C).app _
      (b j))))) = family (encode (collect fun j =>
        family (((MonoidalClosed.pre (select A φ j)).app C).app _
          (((MonoidalClosed.pre (tuple y (arity φ j))).app C).app _ (b j)))))
  rw [MotDay.Core.family_pre,family_encode,family_encode]
  apply MotDay.Operations.entryExt
  intro j
  change (_ ◁ tuple y n) ≫ family (((MonoidalClosed.pre (select B φ j)).app C).app _
      (b j)) = family (((MonoidalClosed.pre (select A φ j)).app C).app _
          (((MonoidalClosed.pre (tuple y (arity φ j))).app C).app _ (b j)))
  rw [MotDay.Core.family_pre,MotDay.Core.family_pre,MotDay.Core.family_pre]
  rfl

lemma realize_injective (a : Vertex A) (φ : Fin n → Option (Fin k))
    (f g : ∀ o, T ⟶ slots.{u,v} A B φ o) (e : realizeMap φ f = realizeMap φ g) :
    f = g := by
  have h := bundle_injective a φ
    (fun o => f o ≫ induced (operations.{u,v} A B (arity φ o)).ι)
    (fun o => g o ≫ induced (operations.{u,v} A B (arity φ o)).ι) e
  funext o
  ext m z
  apply Subtype.ext
  apply Subtype.ext
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h o) m) z
  have l := congrArg Subtype.val w
  exact l

def Local (φ : Fin n → Option (Fin k)) (f : T ⟶ Mapping (power A n) (power B k)) : Prop :=
  ∀ m (x : T.obj (op m)), ∃ d : ∀ o, stdSimplex.obj m ⟶ slots.{u,v} A B φ o,
    SSet.yonedaEquiv.symm x ≫ f = realizeMap φ d

lemma pull_realize (φ : Fin n → Option (Fin k))
    (p : C ⟶ T) (d : ∀ o, T ⟶ slots.{u,v} A B φ o) :
    p ≫ realizeMap φ d = realizeMap φ (fun o => p ≫ d o) := by
  ext m x
  rfl

lemma local_of_realize (φ : Fin n → Option (Fin k)) (d : ∀ o, T ⟶ slots.{u,v} A B φ o) :
    Local.{u,v} φ (realizeMap φ d) :=
  fun _ x => ⟨_,pull_realize φ (SSet.yonedaEquiv.symm x) d⟩

lemma glue (a : Vertex A) (φ : Fin n → Option (Fin k))
    (f : T ⟶ Mapping (power A n) (power B k)) (h : Local.{u,v} φ f) :
    ∃ d : ∀ o, T ⟶ slots.{u,v} A B φ o, realizeMap φ d = f := by
  choose d hd using h
  have nat (m l : SimplexCategory) (i : l ⟶ m) (x : T.obj (op m)) :
      d l (T.map i.op x) = fun o => stdSimplex.map i ≫ d m x o := by
    apply realize_injective a φ
    rw [← pull_realize,← hd,← hd,← Category.assoc]
    have w : SSet.yonedaEquiv.symm (T.map i.op x) =
        stdSimplex.map i ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rw [w]
  let z (o) : T ⟶ slots.{u,v} A B φ o := {
    app m := ↾fun x => SSet.yonedaEquiv (d m.unop x o)
    naturality := by
      intro m l i
      ext x
      exact (congrArg SSet.yonedaEquiv (congrFun (nat _ _ i.unop x) o)).trans
        (SSet.yonedaEquiv_naturality i.unop (d m.unop x o)).symm }
  refine ⟨z,?_⟩
  ext m x
  have e : (fun o => SSet.yonedaEquiv.symm x ≫ z o) = d m.unop x := by
    funext o
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    rfl
  have w := pull_realize φ (SSet.yonedaEquiv.symm x) z
  rw [e,← hd] at w
  have t := congrArg SSet.yonedaEquiv w
  rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] at t
  exact t

lemma compatible_slots (a : Vertex A) (b : Vertex B) (y : A ⟶ B)
    (φ : Fin n → Option (Fin k)) (f : T ⟶ Mapping (power B n) (power C k))
    (g : ∀ o, T ⟶ (core (Mapping (power A (arity φ o)) C)).toSSet)
    (h : Local.{u,v} φ f)
    (e : f ≫ (MonoidalClosed.pre (tuple y n)).app (power C k) = bundleMap φ g) :
    ∃ d : ∀ o, T ⟶ slots.{u,v} B C φ o, realizeMap φ d = f ∧
      ∀ o, d o ≫ induced (restriction.{u,v} y C (arity φ o)) = g o := by
  obtain ⟨d,rfl⟩ := glue b φ f h
  rw [restrict_bundle] at e
  exact ⟨d,rfl,fun o => congrFun (bundle_injective a φ _ _ e) o⟩

lemma pull_bundle (φ : Fin n → Option (Fin k))
    (p : C ⟶ T) (d : ∀ o, T ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet) :
    p ≫ bundleMap φ d = bundleMap φ (fun o => p ≫ d o) := by
  ext m x
  rfl

lemma fixed_compatible {l : SimplexCategory} {i j : Index l}
    (φ : Fin n → Option (Fin k)) (y : A ⟶ B)
    (f : (fixedFlags i j).toSSet ⟶ (core (Mapping (power B n) (power B k))).toSSet)
    (g : ∀ o, flags i j ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet)
    (e : ∀ m (s : Flag l m) (h : Admissible i j s) (w : Fixed i j s),
      (stdSimplex.obj m ◁ tuple y n) ≫ fixedAction f h w =
        actionMap (bundleMap φ g) h) :
    (f ≫ (core _).ι) ≫ (MonoidalClosed.pre (tuple y n)).app (power B k) =
      bundleMap φ (fun o => (fixedFlags i j).ι ≫ g o) := by
  rw [← pull_bundle]
  ext m x
  apply Function.LeftInverse.injective (@encode_family _ _ m.unop)
  exact (MotDay.Core.family_pre (tuple y n) (f.app m x).val).trans
    (e m.unop _ x.val.down.property x.property)

/-- It suffices to factor each individual fixed flag. Naturality of the
factorization and all the slotwise restriction equations follow. -/
theorem prepare_of_local [B.Quasicategory] (a : Vertex A) (F : MonoidalDiagram.{v})
    (y : A ⟶ B) {l : ℕ} (x : Base.{v} _⦋l⦌) (b : (∂Δ[l] : SSet) ⟶ Categories.{v})
    (p : Partial (powers B (sizes x)))
    (g : ∀ i j o, flags i j ⟶
      (core (Mapping (power A (arity (transitionIndex x i j) o)) B)).toSSet)
    (loc : ∀ i j, Local.{u,v} (transitionIndex x i j) (p.f i j ≫ (core _).ι))
    (agree : ∀ m (t : (∂Δ[l] : SSet).obj m),
      Agrees p (stdSimplex.objEquiv t.val) (b.app m t)
        ((mem_boundary_iff_notMem_range t.val).mp t.property))
    (compare : ∀ i j m (s : Flag ⦋l⦌ m) (h : Admissible i j s),
      ∃ f : Family m (power A (sizes x i)) (power A (sizes x j)),
        HEq ((F.app _ x).act i j m s h) f ∧
        actionMap (bundleMap (transitionIndex x i j) (g i j)) h = f ≫ tuple y (sizes x j) ∧
        ∀ w : Fixed i j s, (stdSimplex.obj m ◁ tuple y (sizes x i)) ≫
          fixedAction (p.f i j) h w = f ≫ tuple y (sizes x j)) :
    Nonempty (Preparation.{u,v} F y x b) := by
  have fac (i j) := fixed_compatible (transitionIndex x i j) y (p.f i j) (g i j)
    (by
      intro m s h w
      obtain ⟨_,_,e,d⟩ := compare i j m s h
      exact (d w).trans e.symm)
  choose d h₁ h₂ using fun i j => compatible_slots a (y.app _ a) y _ _ _ (loc i j) (fac i j)
  refine ⟨⟨p,d,g,h₁,fun i j o => ⟨h₂ i j o⟩,agree,?_⟩⟩
  intro i j m s h
  obtain ⟨f,t,e,_⟩ := compare i j m s h
  exact ⟨f,t,e⟩

end Recover

namespace Recover
open SSet HomotopyCategory MotMappingCore.Pointwise MotYonedaFree Mot.SmallCategories
variable {A B C T : SSet.{v}} {n k : ℕ}

lemma edge_mem {P : Vertex A → Prop} {x y : Vertex (fullPart A P).toSSet}
    (e : A.Edge x.val y.val) : e.edge ∈ (fullPart A P).obj _ := by
  intro a
  have d : a.unop = SimplexCategory.δ 1 ∨ a.unop = SimplexCategory.δ 0 := by
    have w := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) (a.unop.toOrderHom 0)
    rcases w with h|h
    · left
      ext i
      have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      subst i
      exact congrArg Fin.val h
    · right
      ext i
      have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      subst i
      exact congrArg Fin.val h
  change P (A.map a.unop.op e.edge)
  rcases d with h|h
  · rw [h]
    change P (A.δ 1 e.edge)
    rw [e.src_eq]
    have hx := x.property (𝟙 _)
    rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at hx
    exact hx
  · rw [h]
    change P (A.δ 0 e.edge)
    rw [e.tgt_eq]
    have hy := y.property (𝟙 _)
    rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at hy
    exact hy

lemma triangle_mem {P : Vertex A → Prop} (t : A _⦋2⦌)
    (u : A.δ 2 t ∈ (fullPart A P).obj _) (v' : A.δ 0 t ∈ (fullPart A P).obj _) :
    t ∈ (fullPart A P).obj _ := by
  intro a
  have e : ∃ i j : Fin 2, a.unop = SimplexCategory.δ i ≫
      SimplexCategory.δ (if j = 0 then 0 else 2) := by
    have w := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) (a.unop.toOrderHom 0)
    rcases w with h|h|h
    · refine ⟨1,1,?_⟩
      ext i
      have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      subst i
      exact congrArg Fin.val h
    · refine ⟨0,1,?_⟩
      ext i
      have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      subst i
      exact congrArg Fin.val h
    · refine ⟨0,0,?_⟩
      ext i
      have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      subst i
      exact congrArg Fin.val h
  obtain ⟨i,j,h⟩ := e
  change P (A.map a.unop.op t)
  rw [h,op_comp,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
  split
  · exact v' _
  · exact u _

lemma reflect_good [A.Quasicategory] {P : Vertex A → Prop}
    (z : (fullPart A P).toSSet _⦋1⦌) (h : Good z.val) : Good z := by
  let e := Edge.mk' z
  let b := e.map (fullPart A P).ι
  have : IsIso (homMk b) := (good_iff b).mp h
  obtain ⟨d,hd⟩ := representative (inv (homMk b))
  obtain ⟨r⟩ := triangle b d (.id _) (by erw [hd,IsIso.hom_inv_id,homMk_id])
  obtain ⟨l⟩ := triangle d b (.id _) (by erw [hd,IsIso.inv_hom_id,homMk_id])
  have hd' := edge_mem (P := P) (x := (fullPart A P).toSSet.δ 0 z)
    (y := (fullPart A P).toSSet.δ 1 z) d
  have hr := triangle_mem (P := P) r.simplex (by rw [r.d₂]; exact z.property)
    (by rw [r.d₀]; exact hd')
  have hl := triangle_mem (P := P) l.simplex (by rw [l.d₂]; exact hd')
    (by rw [l.d₀]; exact z.property)
  refine ⟨homMk (d.toSubcomplex _ hd'),?_,?_⟩
  · rw [← homMk_id]
    exact homMk_comp_homMk ((r.toSubcomplex _ hr).ofEq rfl rfl (Subtype.ext rfl))
  · rw [← homMk_id]
    exact homMk_comp_homMk ((l.toSubcomplex _ hl).ofEq rfl rfl (Subtype.ext rfl))

open Slots MotYonedaFree.Transport
def liftFull [B.Quasicategory] (P : Vertex B → Prop) (f : T ⟶ (core B).toSSet)
    (h : ∀ t : Vertex T, P (f.app _ t).val) :
    T ⟶ (core (fullPart B P).toSSet).toSSet := by
  have l (m) (z : T.obj m) : (f.app m z).val ∈ (fullPart B P).obj m := by
    intro a
    have w := h (T.map a z)
    rw [NatTrans.naturality_apply] at w
    exact w
  exact {
    app m := ↾fun z => ⟨⟨(f.app m z).val,l m z⟩, by
      intro i
      apply reflect_good
      exact (f.app m z).property i⟩
    naturality := by
      intro m n a
      ext z
      apply Subtype.ext
      apply Subtype.ext
      have w := congrArg Subtype.val (NatTrans.naturality_apply f a z)
      exact w }

def Factors (φ : Fin n → Option (Fin k)) {T : SSet.{v}}
    (f : T ⊗ power A n ⟶ power B k) : Prop :=
  ∃ d : ∀ o, T ⊗ power A (arity φ o) ⟶ B, f = familyTransition φ d

def LinearFactors (φ : Fin n → Option (Fin k)) (f : power A n ⟶ power B k) : Prop :=
  ∃ d : ∀ o, power A (arity φ o) ⟶ B, f = transition φ d ∧ ∀ o, Linear.{u,v} (d o)

lemma factors_comp {l : ℕ} {φ : Fin n → Option (Fin k)} {ψ : Fin k → Option (Fin l)}
    {f : T ⊗ power A n ⟶ power B k} {g : T ⊗ power B k ⟶ power C l}
    (h : Factors φ f) (d : Factors ψ g) : Factors (composite φ ψ) (composeFamily f g) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := d
  exact ⟨_,familyTransition_comp φ ψ a b⟩

lemma linearFactors_comp (hs : MotDay.Expected.linear_substitution.{u,v})
    {l : ℕ} {φ : Fin n → Option (Fin k)} {ψ : Fin k → Option (Fin l)}
    {f : power A n ⟶ power B k} {g : power B k ⟶ power C l}
    (h : LinearFactors.{u,v} φ f) (d : LinearFactors.{u,v} ψ g) :
    LinearFactors.{u,v} (composite φ ψ) (f ≫ g) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := d
  exact ⟨_,transition_comp φ ψ a b,fun i => substitute_linear φ ψ i hs ha hb⟩

lemma family_realize (φ : Fin n → Option (Fin k)) (d : ∀ o, T ⟶ slots.{u,v} A B φ o)
    (m : SimplexCategory) (z : T.obj (op m)) :
    family ((realizeMap φ d).app _ z) =
      familyTransition φ (fun o => family ((d o).app _ z).val.val) := by
  let b (j) := ((d j).app _ z).val.val
  change family (encode (collect fun j =>
    family (((MonoidalClosed.pre (select A φ j)).app B).app _ (b j)))) = _
  rw [family_encode]
  apply congrArg collect
  funext o
  exact MotDay.Core.family_pre _ _

lemma linear_realize (φ : Fin n → Option (Fin k)) (d : ∀ o, T ⟶ slots.{u,v} A B φ o)
    (z : Vertex T) :
    LinearFactors.{u,v} φ (unname ((realizeMap φ d).app _ z)) := by
  refine ⟨fun o => unname ((d o).app _ z).val.val,?_,fun o =>
    (MotDay.Operations.admissible_iff _).mp (slot_admissible φ o ((d o).app _ z))⟩
  rw [← vertex_family]
  exact MotDay.Operations.entryExt (fun o => realize_entry φ d z o)

lemma vertex_extract (a : Vertex A) (φ : Fin n → Option (Fin k)) (o : Fin k)
    (z : Vertex (Mapping (power A n) (power B k))) :
    unname ((extract a φ o).app _ z) =
      sectionOf a φ o ≫ unname z ≫ entry B k o := by
  rw [← vertex_family,← vertex_family z]
  change vertex (family (((MonoidalClosed.pre (sectionOf a φ o)).app B).app _
    (((ihom _).map (entry B k o)).app _ z))) = _
  rw [MotDay.Core.family_pre,family_post,vertex_pre,vertex_post]

lemma extracted_linear (a : Vertex A) (φ : Fin n → Option (Fin k)) (o : Fin k)
    (z : Vertex (Mapping (power A n) (power B k))) (h : LinearFactors.{u,v} φ (unname z)) :
    Linear.{u,v} (unname ((extract a φ o).app _ z)) := by
  obtain ⟨d,e,l⟩ := h
  rw [vertex_extract,e]
  change Linear (sectionOf a φ o ≫ select A φ o ≫ d o)
  rw [← Category.assoc,section_eq,Category.id_comp]
  exact l o

lemma extracted_family (a : Vertex A) (φ : Fin n → Option (Fin k)) (o : Fin k)
    {m : SimplexCategory} (z : (Mapping (power A n) (power B k)).obj (op m))
    (d : ∀ o, Family m (power A (arity φ o)) B) (h : family z = familyTransition φ d) :
    family ((extract a φ o).app _ z) = d o := by
  change family (((MonoidalClosed.pre (sectionOf a φ o)).app B).app _
    (((ihom _).map (entry B k o)).app _ z)) = _
  rw [MotDay.Core.family_pre,family_post,h]
  change (_ ◁ sectionOf a φ o) ≫ (_ ◁ select A φ o) ≫ d o = _
  rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,section_eq,
    MonoidalCategory.whiskerLeft_id,Category.id_comp]

theorem local_of_factors [B.Quasicategory] (a : Vertex A) (φ : Fin n → Option (Fin k))
    (p : T ⟶ (core (Mapping (power A n) (power B k))).toSSet)
    (h : ∀ m (z : T.obj (op m)), Factors φ (family (p.app _ z).val))
    (l : ∀ z : Vertex T, LinearFactors.{u,v} φ (unname (p.app _ z).val)) :
    Local.{u,v} φ (p ≫ (core _).ι) := by
  have (o : Fin k) : (Mapping (power A (arity φ o)) B).Quasicategory :=
    MotMappingCore.exponentials.2 _ _
  let d (o : Fin k) : T ⟶ slots.{u,v} A B φ o :=
    liftFull _ (p ≫ induced (extract a φ o)) fun z =>
      (MotDay.Operations.admissible_iff _).mpr (extracted_linear a φ o _ (l z))
  have e : realizeMap φ d = p ≫ (core _).ι := by
    ext m z
    apply Function.LeftInverse.injective (@encode_family _ _ m.unop)
    obtain ⟨f,hf⟩ := h m.unop z
    refine (family_realize φ d m.unop z).trans (Eq.trans ?_ hf.symm)
    apply congrArg (familyTransition φ)
    funext o
    exact extracted_family a φ o _ f hf
  rw [← e]
  exact local_of_realize φ d

end Recover

namespace Recover
open Mot.SmallCategories SSet
variable {A B C T : SSet.{v}} {n k : ℕ}

lemma bundle_eval (φ : Fin n → Option (Fin k))
    (d : ∀ o, T ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet)
    (m : SimplexCategory) (z : T.obj (op m)) :
    family ((bundleMap φ d).app _ z) =
      familyTransition φ (fun o => family ((d o).app _ z).val) := by
  let b (j) := ((d j).app _ z).val
  change family (encode (collect fun j =>
    family (((MonoidalClosed.pre (select A φ j)).app B).app _ (b j)))) = _
  rw [family_encode]
  apply congrArg collect
  funext o
  exact MotDay.Core.family_pre _ _

lemma bundle_of_factors (a : Vertex A) (φ : Fin n → Option (Fin k))
    (p : T ⟶ (core (Mapping (power A n) (power B k))).toSSet)
    (h : ∀ m (z : T.obj (op m)), Factors φ (family (p.app _ z).val)) :
    ∃ d : ∀ o, T ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet,
      bundleMap φ d = p ≫ (core _).ι := by
  let d (o) := p ≫ induced (extract a φ o)
  refine ⟨d,?_⟩
  ext m z
  apply Function.LeftInverse.injective (@encode_family _ _ m.unop)
  obtain ⟨f,hf⟩ := h m.unop z
  refine (bundle_eval φ d m.unop z).trans (Eq.trans ?_ hf.symm)
  apply congrArg (familyTransition φ)
  funext o
  exact extracted_family a φ o _ f hf

variable {l : SimplexCategory}
lemma encode_core [B.Quasicategory] {m : SimplexCategory}
    (f : Family m A B) (h : CoreFamily f) :
    encode f ∈ (core (Mapping A B)).obj (op m) := by
  intro e
  have g : CoreFamily ((stdSimplex.map e ▷ A) ≫ f) := by
    intro i x
    exact h (i ≫ e) x
  have u := family_natural (encode f) e
  rw [family_encode] at u
  have w := congrArg encode u
  rw [encode_family] at w
  rw [w]
  exact Compose.good_family _ g

def actionCore (i j : Index l) [B.Quasicategory]
    (f : ∀ m (s : Flag l m), Admissible i j s → Family m A B)
    (h : ∀ m s w, CoreFamily (f m s w))
    (nat : ∀ (m : SimplexCategory) (s : Flag l m) w (r : SimplexCategory) (a : r ⟶ m) (g : Admissible i j (s ∘ a.toOrderHom)),
      f r _ g = (stdSimplex.map a ▷ A) ≫ f m s w) :
    flags i j ⟶ (core (Mapping A B)).toSSet where
  app m := ↾fun z => ⟨encode (f m.unop _ z.down.property),encode_core _ (h _ _ _)⟩
  naturality := by
    intro m r a
    ext z
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family _ _ r.unop)
    refine (family_encode _).trans (Eq.trans ?_
      (family_natural (encode (f m.unop _ z.down.property)) a.unop).symm)
    rw [family_encode]
    exact nat _ _ _ _ _ _

lemma source_operations [B.Quasicategory] (a : Vertex A)
    (i j : Index l) (φ : Fin n → Option (Fin k))
    (f : ∀ m (s : Flag l m), Admissible i j s → Family m (power A n) (power B k))
    (h : ∀ m s w, CoreFamily (f m s w))
    (nat : ∀ (m : SimplexCategory) (s : Flag l m) w (r : SimplexCategory) (b : r ⟶ m) (g : Admissible i j (s ∘ b.toOrderHom)),
      f r _ g = (stdSimplex.map b ▷ _) ≫ f m s w)
    (fac : ∀ m s w, Factors φ (f m s w)) :
    ∃ d : ∀ o, flags i j ⟶ (core (Mapping (power A (arity φ o)) B)).toSSet,
      ∀ m s w, actionMap (bundleMap φ d) (m := m) (s := s) w = f m s w := by
  have : (power B k).Quasicategory := powerQuasi _ _
  let p := actionCore i j f h nat
  have hf (m) (z : (flags.{v} i j).obj (op m)) : family (p.app _ z).val =
      f m z.down.val z.down.property := family_encode _
  obtain ⟨d,e⟩ := bundle_of_factors a φ p (fun m z => by rw [hf]; exact fac _ _ _)
  refine ⟨d,fun m s w => ?_⟩
  rw [e]
  exact hf m ⟨⟨s,w⟩⟩

end Recover

namespace Recover
open SSet Mot.SmallCategories Prism Slots
variable {A B C D : SSet.{v}} {n m : SimplexCategory}

lemma transport_core (e : A = C) (d : B = D) (a : Family m A B)
    (b : Family m C D) (t : HEq a b) (h : CoreFamily a) : CoreFamily b := by
  subst C D
  cases t
  exact h

lemma transport_nat {l : SimplexCategory} (e : A = C) (d : B = D)
    (a : Family m A B) (b : Family m C D) (c : Family l A B) (f : Family l C D)
    (t : HEq a b) (r : HEq c f) (i : l ⟶ m) (h : c = (stdSimplex.map i ▷ A) ≫ a) :
    f = (stdSimplex.map i ▷ C) ≫ b := by
  subst C D
  cases t
  cases r
  exact h

lemma post_factors {r k : ℕ} {φ : Fin r → Option (Fin k)}
    {f : Family m (power A r) (power A k)} (hf : Factors φ f) (y : A ⟶ B) :
    Factors φ (f ≫ tuple y k) := by
  obtain ⟨d,rfl⟩ := hf
  exact ⟨fun o => d o ≫ y,rfl⟩

variable {F : MonoidalDiagram.{v}}

def Fiberwise (F : MonoidalDiagram.{v}) (A : SSet.{v}) : Prop :=
  ∀ n (x : Base.obj (op n)) i j m (s : Flag n m) (h : Admissible i j s),
    ∃ f : Family m (power A (sizes x i)) (power A (sizes x j)),
      HEq ((F.app _ x).act i j m s h) f ∧ Factors (transitionIndex x i j) f

theorem prepare [B.Quasicategory] (a : Vertex A) (e : InCoordinates F A) (hf : Fiberwise F A)
    (y : A ⟶ B) {k : ℕ} (x : Base.{v} _⦋k⦌) (b : (∂Δ[k] : SSet) ⟶ Categories.{v})
    (p : Partial (powers B (sizes x)))
    (agree : ∀ m (t : (∂Δ[k] : SSet).obj m),
      Agrees p (stdSimplex.objEquiv t.val) (b.app m t)
        ((mem_boundary_iff_notMem_range t.val).mp t.property))
    (compare : ∀ i j m (s : Flag ⦋k⦌ m) (h : Admissible i j s) (w : Fixed i j s)
      (f : Family m (power A (sizes x i)) (power A (sizes x j))),
      HEq ((F.app _ x).act i j m s h) f →
        (stdSimplex.obj m ◁ tuple y (sizes x i)) ≫ fixedAction (p.f i j) h w =
          f ≫ tuple y (sizes x j))
    (fac : ∀ i j m (s : Flag ⦋k⦌ m) (h : Admissible i j s) (w : Fixed i j s),
      Factors (transitionIndex x i j) (fixedAction (p.f i j) h w))
    (lin : ∀ i j (s : Flag ⦋k⦌ ⦋0⦌) (h : Admissible i j s) (w : Fixed i j s),
      LinearFactors.{u,v} (transitionIndex x i j) (vertex (fixedAction (p.f i j) h w))) :
    Nonempty (Preparation.{u,v} F y x b) := by
  choose f eq split using hf ⦋k⦌ x
  have h (i j) := source_operations a i j (transitionIndex x i j)
    (fun m s h => f i j m s h ≫ tuple y (sizes x j))
    (fun m s h => core_post (transport_core (e _ x i) (e _ x j) _ _ (eq i j m s h)
      ((F.app _ x).inv i j m s h rfl)) _)
    (by
      intro m s h l r t
      rw [transport_nat (e _ x i) (e _ x j) _ _ _ _ (eq i j m s h) (eq i j l _ t)
        r ((F.app _ x).natural i j m s h _ r t),Category.assoc])
    (fun m s h => post_factors (split i j m s h) y)
  choose g hg using h
  refine prepare_of_local a F y x b p g ?_ agree ?_
  · intro i j
    exact local_of_factors (y.app _ a) _ (p.f i j)
      (fun m z => fac _ _ _ _ z.val.down.property z.property)
      (fun z => by
        rw [← vertex_family]
        exact lin _ _ _ z.val.down.property z.property)
  · intro i j m s w
    exact ⟨_,eq i j m s w,hg i j m s w,fun t => compare i j m s w t _ (eq i j m s w)⟩

end Recover

namespace Glue
open SSet Recover Slots Mot.SmallCategories MotMappingCore.Pointwise
open MotMappingCore.LongHom (part part_ok part_join)
variable {n m : SimplexCategory} {i j k : Index n} {s t r : Flag n m}
variable {A B C : SSet.{v}}

open SSet.HomotopyCategory
lemma diagonal_good (z : B _⦋2⦌) (h : Good (B.δ 2 z)) (g : Good (B.δ 0 z)) :
    Good (B.δ 1 z) := by
  obtain ⟨_,_,_,a,b,c,d,rfl⟩ := Edge.CompStruct.exists_of_simplex z
  rw [d.d₂,good_iff] at h
  rw [d.d₀,good_iff] at g
  rw [d.d₁,good_iff,← homMk_comp_homMk d]
  infer_instance

lemma core_comp {f : Family m A B} {g : Family m B C}
    (hf : CoreFamily f) (hg : CoreFamily g) : CoreFamily (composeFamily f g) := by
  intro e x
  let E : (stdSimplex.obj m : SSet.{v}) _⦋1⦌ := stdSimplex.objEquiv.symm e
  let d := f.app _ (E,A.σ 0 x)
  let T : SSet.{v} := stdSimplex.obj m
  let z : (T ⊗ B) _⦋2⦌ := (T.σ 1 E,B.σ 0 d)
  have h (l : Fin 3) : C.δ l (g.app _ z) = g.app _ (T.δ l (T.σ 1 E),B.δ l (B.σ 0 d)) :=
    (δ_naturality_apply g l z).symm
  have h1 : T.δ 1 (T.σ 1 E) = E := δ_comp_σ_self_apply 1 E
  have h2 : T.δ 2 (T.σ 1 E) = E := δ_comp_σ_succ_apply 1 E
  have h0 : T.δ 0 (T.σ 1 E) = T.σ 0 (T.δ 0 E) :=
    δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) E
  change Good (g.app _ (E,d))
  have eq : C.δ 1 (g.app _ z) = g.app _ (E,d) := by
    rw [h,h1,show B.δ 1 (B.σ 0 d) = d from δ_comp_σ_succ_apply 0 d]
  rw [← eq]
  apply diagonal_good
  · rw [h,h2,show B.δ 2 (B.σ 0 d) = B.σ 0 (B.δ 1 d) from
      δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) d]
    exact hg _ _
  · rw [h,h0,show B.δ 0 (B.σ 0 d) = d from δ_comp_σ_self_apply 0 d]
    have q := good_map (lift (SSet.const (T.δ 0 E)) (𝟙 B) ≫ g) (show Good d from hf e x)
    change Good (g.app _ (T.map (⦋1⦌.const ⦋0⦌ 0).op (T.δ 0 E),d)) at q
    rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide] at q
    exact q

def Visible (i j : Index n) (s : Flag n m) := i = j ∨ ∃ a, ∀ t, a ∉ s t

lemma visible_part (v : Visible i k s) {a b : Index n} (l : i ≤ a) (p : a ≤ b)
    (q : b ≤ k) : Visible a b (part s a b) := by
  rcases v with e|⟨c,h⟩
  · exact Or.inl (le_antisymm p (q.trans (e ▸ l : k ≤ a)))
  · exact Or.inr ⟨c,fun t ht => h t ht.1⟩

structure Split (i k : Index n) (s : Flag n m) where
  mid : Index n
  mem : ∀ t, mid ∈ s t
  left : Visible i mid (part s i mid)
  right : Visible mid k (part s mid k)

lemma split_exists (h : Admissible i k s) (w : Fixed i k s) : Nonempty (Split i k s) := by
  have start (v : Visible i k s) : Nonempty (Split i k s) :=
    ⟨i,fun t => (h.2 t).1,Or.inl rfl,visible_part v le_rfl (Prism.ordered h) le_rfl⟩
  rcases w with e|⟨a,l⟩|⟨a,l⟩|⟨a,l,q,d|d⟩
  · exact start (Or.inl e)
  · exact start (Or.inr ⟨a,fun t u => l.not_ge ((h.2 t).2.2 u).1⟩)
  · exact start (Or.inr ⟨a,fun t u => l.not_ge ((h.2 t).2.2 u).2⟩)
  · exact start (Or.inr ⟨_,d⟩)
  · exact ⟨a,d,Or.inr ⟨k,fun _ u => q.not_ge u.2.2⟩,Or.inr ⟨i,fun _ u => l.not_ge u.2.1⟩⟩

structure Faces (P : Index n → SSet.{v}) where
  act : ∀ i j m (s : Flag n m), Admissible i j s → Visible i j s → Family m (P i) (P j)
  core : ∀ i j m s h w, CoreFamily (act i j m s h w)
  nat : ∀ i j m s h w (l : SimplexCategory) (a : l ⟶ m) g d,
    act i j l (s ∘ a.toOrderHom) g d = (stdSimplex.map a ▷ P i) ≫ act i j m s h w
  unit : ∀ i m s h w, act i i m s h w = snd _ _
  comp : ∀ i j k m s t r h g d u v w, (∀ a, r a = s a ∪ t a) →
    act i k m r d w = composeFamily (act i j m s h u) (act j k m t g v)

namespace Split
variable (c : Split i k s)
lemma bounds (h : Admissible i k s) : i ≤ c.mid ∧ c.mid ≤ k :=
  (h.2 0).2.2 (c.mem 0)
lemma first (h : Admissible i k s) : Admissible i c.mid (part s i c.mid) :=
  part_ok h.1 (fun t => (h.2 t).1) c.mem (c.bounds h).1
lemma last (h : Admissible i k s) : Admissible c.mid k (part s c.mid k) :=
  part_ok h.1 c.mem (fun t => (h.2 t).2.1) (c.bounds h).2

def pre {l : SimplexCategory} (a : l ⟶ m) : Split i k (s ∘ a.toOrderHom) where
  mid := c.mid
  mem := fun _ => c.mem _
  left := c.left.imp_right fun ⟨b,d⟩ => ⟨b,fun _ => d _⟩
  right := c.right.imp_right fun ⟨b,d⟩ => ⟨b,fun _ => d _⟩
end Split

namespace Faces
variable {P : Index n → SSet.{v}} (D : Faces P)
def via (h : Admissible i k s) (c : Split i k s) : Family m (P i) (P k) :=
  composeFamily (D.act _ _ _ _ (c.first h) c.left) (D.act _ _ _ _ (c.last h) c.right)

lemma via_le (h : Admissible i k s) (c d : Split i k s) (p : c.mid ≤ d.mid) :
    D.via h c = D.via h d := by
  have hm := part_ok h.1 c.mem d.mem p
  have vm : Visible c.mid d.mid (part s c.mid d.mid) := by
    rcases d.left with e|⟨a,g⟩
    · exact Or.inl (le_antisymm p (e ▸ (c.bounds h).1 : d.mid ≤ c.mid))
    · exact Or.inr ⟨a,fun t z => g t ⟨z.1,(c.bounds h).1.trans z.2.1,z.2.2⟩⟩
  unfold via
  rw [D.comp _ _ _ _ _ _ _ hm (d.last h) (c.last h) vm d.right c.right
    (part_join s p (d.bounds h).2),
    D.comp _ _ _ _ _ _ _ (c.first h) hm (d.first h) c.left vm d.left
    (part_join s (c.bounds h).1 p)]
  rfl

lemma via_eq (h : Admissible i k s) (c d : Split i k s) : D.via h c = D.via h d :=
  (le_total c.mid d.mid).elim (D.via_le h c d) (fun p => (D.via_le h d c p).symm)

def glued (h : Admissible i k s) (w : Fixed i k s) :=
  D.via h (split_exists h w).some

lemma visible (h : Admissible i k s) (w : Fixed i k s) (v : Visible i k s) :
    D.glued h w = D.act _ _ _ _ h v := by
  let c := (split_exists h w).some
  refine (D.comp _ _ _ _ _ _ _ (c.first h) (c.last h) h c.left c.right v ?_).symm
  intro a
  rw [← part_join s (c.bounds h).1 (c.bounds h).2]
  exact (Set.inter_eq_self_of_subset_left (h.2 a).2.2).symm

lemma glued_nat (h : Admissible i k s) (w : Fixed i k s) {l : SimplexCategory} (a : l ⟶ m)
    (g : Admissible i k (s ∘ a.toOrderHom)) (d : Fixed i k (s ∘ a.toOrderHom)) :
    D.glued g d = (stdSimplex.map a ▷ P i) ≫ D.glued h w := by
  let c := (split_exists h w).some
  refine (D.via_eq g _ (c.pre a)).trans ?_
  change composeFamily _ _ = _ ≫ D.via h c
  erw [D.nat _ _ _ _ (c.first h) c.left _ a ((c.pre a).first g) (c.pre a).left,
    D.nat _ _ _ _ (c.last h) c.right _ a ((c.pre a).last g) (c.pre a).right]
  rfl

lemma glued_comp (a : i < j) (b : j < k) (h : Admissible i j s) (g : Admissible j k t)
    (d : Admissible i k r) (e : ∀ l, r l = s l ∪ t l)
    (u : Fixed i j s) (v : Fixed j k t) (w : Fixed i k r) :
    D.glued d w = composeFamily (D.glued h u) (D.glued g v) := by
  let c : Split i k r := ⟨j,fun l => by rw [e]; exact Or.inl (h.2 l).2.1,
    Or.inr ⟨k,fun _ z => b.not_ge z.2.2⟩,Or.inr ⟨i,fun _ z => a.not_ge z.2.1⟩⟩
  have hs : s = part r i j := by
    funext l
    ext x
    rw [part,e]
    refine ⟨fun z => ⟨Or.inl z,(h.2 l).2.2 z⟩,?_⟩
    rintro ⟨z|z,p⟩
    · exact z
    · rw [le_antisymm p.2 ((g.2 l).2.2 z).1]; exact (h.2 l).2.1
  have ht : t = part r j k := by
    funext l
    ext x
    rw [part,e]
    refine ⟨fun z => ⟨Or.inr z,(g.2 l).2.2 z⟩,?_⟩
    rintro ⟨z|z,p⟩
    · rw [le_antisymm ((h.2 l).2.2 z).2 p.1]; exact (g.2 l).1
    · exact z
  subst s t
  rw [D.visible h u c.left,D.visible g v c.right]
  exact D.via_eq d _ c

def map (i j : Index n) [Quasicategory (P j)] :
    (fixedFlags i j).toSSet ⟶ (_root_.GeoVolumeTwo.Mot.SmallCategories.core (Mapping (P i) (P j))).toSSet where
  app m := ↾fun z => ⟨encode (D.glued z.val.down.property z.property),
    encode_core _ (core_comp (D.core _ _ _ _ _ _) (D.core _ _ _ _ _ _))⟩
  naturality := by
    intro m l a
    ext z
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family _ _ l.unop)
    refine (family_encode _).trans (Eq.trans ?_
      (family_natural (encode (D.glued z.val.down.property z.property)) a.unop).symm)
    rw [family_encode]
    exact D.glued_nat _ _ _ _ _

lemma map_eq [Quasicategory (P j)] (h : Admissible i j s) (w : Fixed i j s) :
    fixedAction (D.map i j) h w = D.glued h w := family_encode _

lemma run_comp {f f2 : Family m A B} {g g2 : Family m B C} {r r2 : Family m A C}
    (hf : f = f2) (hg : g = g2) (hr : r = r2) (he : r2 = composeFamily f2 g2) (x) :
    run r x = run g (run f x) := by subst f g r r2; rfl

def partialAction {Q : Index n → {X : SSet.{v} // X.Quasicategory}}
    (E : Faces (fun i => (Q i).val)) : Partial Q where
  f i j := @map _ _ E i j (Q j).property
  unit := by
    intro i m s h x
    have : (Q i).val.Quasicategory := (Q i).property
    erw [E.map_eq h,E.visible h _ (Or.inl rfl),E.unit]
    rfl
  comp := by
    intro i j k a b m s t r h g d e x
    have : (Q j).val.Quasicategory := (Q j).property
    have : (Q k).val.Quasicategory := (Q k).property
    exact run_comp (E.map_eq h _) (E.map_eq g _) (E.map_eq d _) (E.glued_comp a b h g d e _ _ _) x
end Faces

lemma run_pre {l : SimplexCategory} (a : l ⟶ m) (f : Family m A B) (x : A.obj (op l)) :
    run ((stdSimplex.map a ▷ A) ≫ f) x = f.app _ (stdSimplex.objEquiv.symm a,x) := by
  change f.app _ (stdSimplex.objEquiv.symm (𝟙 l ≫ a),x) = _
  rw [Category.id_comp]

lemma act_comp (Z : Simplex.{v} n) (h : Admissible i j s) (g : Admissible j k t)
    (d : Admissible i k r) (w : ∀ z, r z = s z ∪ t z) :
    Z.act i k _ r d = composeFamily (Z.act i j _ s h) (Z.act j k _ t g) := by
  ext l x
  obtain ⟨x,y⟩ := x
  obtain ⟨a,rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  have pre {i j} {s : Flag n m} (l : Admissible i j s) :
      Admissible i j (s ∘ a.toOrderHom) :=
    ⟨l.1.comp a.toOrderHom.monotone,fun _ => l.2 _⟩
  have p := Z.comp i j k _ _ _ _ (pre h) (pre g) (pre d) (fun z => w _) y
  rw [Z.natural _ _ _ _ d _ a,Z.natural _ _ _ _ g _ a,Z.natural _ _ _ _ h _ a] at p
  simp only [run_pre] at p
  exact p

lemma act_unit (Z : Simplex.{v} n) (h : Admissible i i s) :
    Z.act i i _ s h = snd _ _ := by
  ext l x
  obtain ⟨x,y⟩ := x
  obtain ⟨a,rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  have g : Admissible i i (s ∘ a.toOrderHom) :=
    ⟨h.1.comp a.toOrderHom.monotone,fun _ => h.2 _⟩
  have p := Z.unit i _ _ g (MotMappingCore.LongHom.singletonFlag g) y
  rw [Z.natural _ _ _ _ h _ a] at p
  simp only [run_pre] at p
  exact p

lemma heq_comp {D E G : SSet.{v}} (u : A = D) (v : B = E) (w : C = G)
    {f : Family m A B} {g : Family m B C} {a : Family m D E} {b : Family m E G}
    (hf : HEq f a) (hg : HEq g b) : HEq (composeFamily f g) (composeFamily a b) := by
  subst D E G
  cases hf
  cases hg
  rfl

lemma paste {D E G : SSet.{v}} {u : A ⟶ D} {v : B ⟶ E} {w : C ⟶ G}
    {f : Family m A B} {g : Family m B C} {a : Family m D E} {b : Family m E G}
    (hf : (stdSimplex.obj m ◁ u) ≫ a = f ≫ v)
    (hg : (stdSimplex.obj m ◁ v) ≫ b = g ≫ w) :
    (stdSimplex.obj m ◁ u) ≫ composeFamily a b = composeFamily f g ≫ w := by
  ext l x
  obtain ⟨t,x⟩ := x
  have h : a.app l (t,u.app l x) = v.app l (f.app l (t,x)) :=
    congrArg (fun z : (stdSimplex.obj m ⊗ A).obj l ⟶ E.obj l => z (t,x)) (NatTrans.congr_app hf l)
  change b.app l (t,a.app l (t,u.app l x)) = _
  rw [h]
  exact congrArg (fun z : (stdSimplex.obj m ⊗ B).obj l ⟶ G.obj l => z (t,f.app l (t,x))) (NatTrans.congr_app hg l)

variable {F : MonoidalDiagram.{v}} {x : Base.{v}.obj (op n)} {y : A ⟶ B}

lemma trans_comp (x : Base.{v}.obj (op n)) (a : i ≤ j) (b : j ≤ k) :
    transitionIndex x i k = composite (transitionIndex x i j) (transitionIndex x j k) := by
  simp only [transitionIndex,dite_eq_left a,dite_eq_left b,dite_eq_left (a.trans b)]
  exact x.map_comp (homOfLE a) (homOfLE b)

abbrev Row (B : SSet.{v}) (x : Base.{v}.obj (op n)) (i j : Index n) (m : SimplexCategory) :=
  Family m (power B (sizes x i)) (power B (sizes x j))

def Compares (F : MonoidalDiagram.{v}) (y : A ⟶ B) (x : Base.{v}.obj (op n))
    (h : Admissible i j s) (f : Row B x i j m) : Prop :=
  ∃ a : Row A x i j m, HEq ((F.app _ x).act i j m s h) a ∧
    (stdSimplex.obj m ◁ tuple y (sizes x i)) ≫ f = a ≫ tuple y (sizes x j)

lemma compares_comp (e : Prism.InCoordinates F A) {h : Admissible i j s}
    {g : Admissible j k t} (d : Admissible i k r) (w : ∀ z, r z = s z ∪ t z)
    {f : Row B x i j m} {b : Row B x j k m}
    (hf : Compares F y x h f) (hb : Compares F y x g b) :
    Compares F y x d (composeFamily f b) := by
  obtain ⟨a,ha,ua⟩ := hf
  obtain ⟨c,hc,uc⟩ := hb
  refine ⟨composeFamily a c,?_,paste ua uc⟩
  rw [act_comp (F.app _ x) h g d w]
  exact heq_comp (e _ x i) (e _ x j) (e _ x k) ha hc

def Valid (F : MonoidalDiagram.{v}) (y : A ⟶ B) (x : Base.{v}.obj (op n))
    (h : Admissible i j s) (f : Row B x i j m) : Prop :=
  CoreFamily f ∧ Compares F y x h f ∧ Factors (transitionIndex x i j) f ∧
    ∀ a : ⦋0⦌ ⟶ m, LinearFactors.{u,v} (transitionIndex x i j)
      (vertex ((stdSimplex.map a ▷ _) ≫ f))

lemma valid_comp (hs : MotDay.Expected.linear_substitution.{u,v})
    (e : Prism.InCoordinates F A) {h : Admissible i j s}
    {g : Admissible j k t} (d : Admissible i k r) (w : ∀ z, r z = s z ∪ t z)
    {f : Row B x i j m} {b : Row B x j k m}
    (hf : Valid.{u,v} F y x h f) (hb : Valid.{u,v} F y x g b) :
    Valid.{u,v} F y x d (composeFamily f b) := by
  refine ⟨core_comp hf.1 hb.1,compares_comp e d w hf.2.1 hb.2.1,?_⟩
  rw [trans_comp x (Prism.ordered h) (Prism.ordered g)]
  exact ⟨factors_comp hf.2.2.1 hb.2.2.1,fun a =>
    linearFactors_comp hs (hf.2.2.2 a) (hb.2.2.2 a)⟩

lemma valid_unit (e : Prism.InCoordinates F A) (h : Admissible i i s) :
    Valid.{u,v} F y x h (snd _ _) := by
  refine ⟨fun _ z => goodConstant _ z,⟨snd _ _,?_,rfl⟩,?_⟩
  · rw [act_unit (F.app _ x) h]
    exact (show ∀ {U V : SSet.{v}}, U = V → HEq (snd (stdSimplex.obj m) U)
      (snd (stdSimplex.obj m) V) from by rintro _ _ rfl; rfl) (e n x i)
  · have q : transitionIndex x i i = some := by
      rw [transitionIndex,dite_eq_left le_rfl]
      exact x.map_id i
    rw [q]
    obtain ⟨f,hf,hq⟩ := unit_transition.{u,v} B (sizes x i)
    refine ⟨⟨fun o => snd _ _ ≫ f o,?_⟩,fun _ => ⟨f,?_,hf⟩⟩
    · exact congrArg (fun z => snd (stdSimplex.obj m) _ ≫ z) hq.symm
    · exact hq.symm

variable [B.Quasicategory]
lemma related_data {Z : Simplex.{v} n} (hz : Related.{u,v} F y x Z) (h : Admissible i j s) :
    ∃ f : Row B x i j m, HEq (Z.act _ _ _ _ h) f ∧ Valid.{u,v} F y x h f := by
  obtain ⟨d,hd⟩ := hz.2 i j (Prism.ordered h)
  obtain ⟨q,b,hb,hc⟩ := hd m s h
  rw [Prism.action_pre] at hc
  let φ := pointed x i j (Prism.ordered h)
  let z : (flags.{v} i j).obj (op m) := ⟨⟨s,h⟩⟩
  have eq (a : Index n) : (Z.ob a).val = power B (sizes x a) := by rw [hz.1]; rfl
  refine ⟨_,q,transport_core (eq i) (eq j) _ _ q (Z.inv _ _ _ _ h rfl),⟨b,hb,hc⟩,?_⟩
  rw [transitionIndex,dite_eq_left (Prism.ordered h)]
  refine ⟨⟨_,family_realize φ d m z⟩,fun a => ?_⟩
  change LinearFactors φ (vertex ((stdSimplex.map a ▷ _) ≫ family ((realizeMap φ d).app _ z)))
  rw [← family_natural,vertex_family,← NatTrans.naturality_apply]
  exact linear_realize φ d _

open MotMappingCore.LongHom (Fixes retractFlag fix_image)
lemma act_congr {Z W : Simplex.{v} n} {a b : Index n} (h : Admissible i j s)
    (g : Admissible a b t) (e : Z = W) (l : i = a) (p : j = b) (q : s = t) :
    HEq (Z.act _ _ _ _ h) (W.act _ _ _ _ g) := by subst_vars; rfl

lemma related_fixed {p : n ⟶ n} {Z : Simplex.{v} n}
    (hz : Related.{u,v} F y (Base.map p.op x) Z) (h : Admissible i j s) (k : Fixes p s) :
    ∃ f : Row B x i j m, HEq (Z.act _ _ _ _ h) f ∧ Valid.{u,v} F y x h f := by
  have e : F.app _ (Base.map p.op x) = CoherentSimplex.restrict p (F.app _ x) :=
    NatTrans.naturality_apply F p.op x
  obtain ⟨f,q,hf,⟨a,ha,qa⟩,d,l⟩ := related_data hz h
  have src : HEq ((F.app _ x).act _ _ _ _ h) a := by
    rw [e] at ha
    exact (act_congr (Z := F.app _ x) h (admissible_image p h) rfl
      (k 0 _ (h.2 0).1).symm (k 0 _ (h.2 0).2.1).symm (fix_image k).symm).trans ha
  rw [transitionIndex,dite_eq_left (Prism.ordered h)] at d l
  suffices tr : ∀ (b c : Index n) (r : b ≤ c), b = i → c = j →
      ∀ f : Row B x b c m, HEq (Z.act _ _ _ _ h) f → CoreFamily f →
      ∀ a : Row A x b c m, HEq ((F.app _ x).act _ _ _ _ h) a →
      (stdSimplex.obj m ◁ tuple y (sizes x b)) ≫ f = a ≫ tuple y (sizes x c) →
      Factors (pointed x b c r) f →
      (∀ z : ⦋0⦌ ⟶ m, LinearFactors.{u,v} (pointed x b c r) (vertex ((stdSimplex.map z ▷ _) ≫ f))) →
      ∃ f : Row B x i j m, HEq (Z.act _ _ _ _ h) f ∧ Valid.{u,v} F y x h f from
    tr _ _ (p.toOrderHom.monotone (Prism.ordered h)) (k 0 _ (h.2 0).1)
      (k 0 _ (h.2 0).2.1) f q hf a src qa d l
  rintro _ _ r rfl rfl f q hf a ha qa d l
  refine ⟨f,q,hf,⟨a,ha,qa⟩,?_⟩
  rw [transitionIndex,dite_eq_left r]
  exact ⟨d,l⟩

def Miss {l : SimplexCategory} (p : l ⟶ n) := ∃ j, j ∉ Set.range p.toOrderHom

structure Boundary (F : MonoidalDiagram.{v}) (y : A ⟶ B) (x : Base.{v}.obj (op n)) where
  get : ∀ {l : SimplexCategory} (p : l ⟶ n), Miss p → Simplex.{v} l
  rel : ∀ {l} (p : l ⟶ n) d, Related.{u,v} F y (Base.map p.op x) (get p d)
  nat : ∀ {l q : SimplexCategory} (p : l ⟶ n) (r : q ⟶ l) d e,
    get (r ≫ p) e = CoherentSimplex.restrict r (get p d)

lemma retract_miss (h : Admissible i j s) (v : ∃ a, ∀ t, a ∉ s t) :
    ∃ p : n ⟶ n, Miss p ∧ Fixes p s ∧ ∀ r : n ⟶ n, Fixes r s → p ≫ r = p := by
  obtain ⟨p,f,k⟩ := retractFlag h
  obtain ⟨a,g⟩ := v
  refine ⟨p,⟨a,?_⟩,f,fun r hr => ?_⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨l,w⟩ := k b
    exact g l w
  · ext b
    obtain ⟨l,w⟩ := k b
    exact congrArg Fin.val (hr l _ w)

namespace Boundary
variable (D : Boundary.{u,v} F y x)

lemma obj (p : n ⟶ n) (d : Miss p) (l : p.toOrderHom i = i) :
    ((D.get p d).ob i).val = power B (sizes x i) := by
  rw [(D.rel p d).1]
  change power B (sizes x (p.toOrderHom i)) = _
  rw [l]

lemma read (e : Prism.InCoordinates F A) (i j : Index n) (m) (s : Flag n m)
    (h : Admissible i j s) (v : Visible i j s) :
    ∃ f : Row B x i j m, Valid.{u,v} F y x h f ∧
      (i = j → HEq f (snd (stdSimplex.obj m) (power B (sizes x i)))) ∧ ∀ p d, Fixes p s → HEq ((D.get p d).act _ _ _ _ h) f := by
  by_cases ij : i = j
  · subst j
    refine ⟨snd _ _,valid_unit e h,fun _ => HEq.rfl,fun p d hp => ?_⟩
    rw [act_unit (D.get p d) h,D.obj p d (hp 0 _ (h.2 0).1)]
  obtain ⟨p,d,hp,w⟩ := retract_miss h (v.resolve_left ij)
  obtain ⟨f,q,hf⟩ := related_fixed (D.rel p d) h hp
  refine ⟨f,hf,fun u => (ij u).elim,fun r b g => ?_⟩
  have a : D.get p d = CoherentSimplex.restrict p (D.get r b) := by
    refine Eq.trans ?_ (D.nat r p b (show Miss (p ≫ r) by rwa [w r g]))
    congr 1
    exact (w r g).symm
  rw [a] at q
  exact (act_congr (Z := D.get r b) h (admissible_image p h) rfl
    (hp 0 _ (h.2 0).1).symm (hp 0 _ (h.2 0).2.1).symm (fix_image hp).symm).trans q

variable (e : Prism.InCoordinates F A)

def act (i j : Index n) (m) (s : Flag n m) (h : Admissible i j s) (v : Visible i j s) :=
  (D.read e i j m s h v).choose

lemma unit (h : Admissible i i s) (v : Visible i i s) : D.act e i i m s h v = snd _ _ :=
  eq_of_heq ((D.read e _ _ _ _ h v).choose_spec.2.1 rfl)

lemma at_face (h : Admissible i j s) (v : Visible i j s) {p} (d : Miss p) (f : Fixes p s) :
    HEq ((D.get p d).act _ _ _ _ h) (D.act e _ _ _ _ h v) :=
  (D.read e _ _ _ _ h v).choose_spec.2.2 p d f

def faces : Faces (fun i => power B (sizes x i)) where
  act := D.act e
  core := fun i j m s h v => (D.read e i j m s h v).choose_spec.1.1
  nat := by
    intro i j m s h w l a g d
    rcases w with rfl|w
    · erw [D.unit,D.unit]
      rfl
    obtain ⟨p,b,f,_⟩ := retract_miss h w
    exact transport_nat (D.obj p b (f 0 _ (h.2 0).1)) (D.obj p b (f 0 _ (h.2 0).2.1))
      _ _ _ _ (D.at_face e h (Or.inr w) b f) (D.at_face e g d b (fun _ => f _)) a
      ((D.get p b).natural _ _ _ _ h _ a g)
  unit := fun _ _ _ h w => D.unit e h w
  comp := by
    intro i j k m s t r h g d u v w z
    rcases w with rfl|w
    · obtain rfl := le_antisymm (Prism.ordered h) (Prism.ordered g)
      erw [D.unit,D.unit,D.unit]
      rfl
    obtain ⟨p,b,f,_⟩ := retract_miss d w
    have fs : Fixes p s := fun l x hx => f l x (by rw [z]; exact Or.inl hx)
    have ft : Fixes p t := fun l x hx => f l x (by rw [z]; exact Or.inr hx)
    have q := D.at_face e d (Or.inr w) b f
    rw [act_comp (D.get p b) h g d z] at q
    exact eq_of_heq (q.symm.trans (heq_comp (D.obj p b (fs 0 _ (h.2 0).1))
      (D.obj p b (fs 0 _ (h.2 0).2.1)) (D.obj p b (ft 0 _ (g.2 0).2.1))
      (D.at_face e h u b fs) (D.at_face e g v b ft)))

def action : Partial (powers B (sizes x)) :=
  Faces.partialAction (Q := powers B (sizes x)) (D.faces e)

lemma action_eq (h : Admissible i j s) (w : Fixed i j s) :
    fixedAction ((D.action e).f i j) h w = (D.faces e).glued h w :=
  family_encode _

lemma action_valid (hs : MotDay.Expected.linear_substitution.{u,v})
    (h : Admissible i j s) (w : Fixed i j s) :
    Valid.{u,v} F y x h (fixedAction ((D.action e).f i j) h w) := by
  rw [D.action_eq]
  let c := (split_exists h w).some
  have join (a) : s a = part s i c.mid a ∪ part s c.mid j a := by
    rw [← part_join s (c.bounds h).1 (c.bounds h).2]
    exact (Set.inter_eq_self_of_subset_left (h.2 a).2.2).symm
  exact valid_comp hs e h join (D.read e _ _ _ _ (c.first h) c.left).choose_spec.1
    (D.read e _ _ _ _ (c.last h) c.right).choose_spec.1

lemma agrees (f : m ⟶ n) (d : Miss f) :
    Agrees (D.action e) f (D.get f d) d := by
  refine ⟨(D.rel f d).1,?_⟩
  obtain ⟨a,ha⟩ := d
  obtain ⟨p,⟨b,_,hb⟩,hp⟩ := MotMappingCore.LongHom.coverRange (i := f.toOrderHom 0) f
    ⟨a,fun w => ha ⟨0,w.symm⟩,fun x w => ha ⟨x,w⟩⟩
  have dp : Miss p := ⟨b,by rintro ⟨z,hz⟩; exact hb z hz⟩
  have fp : f ≫ p = f := by ext z; exact congrArg Fin.val (hp z)
  have eq : D.get f ⟨a,ha⟩ = CoherentSimplex.restrict f (D.get p dp) := by
    refine Eq.trans ?_ (D.nat p f dp (show Miss (f ≫ p) by rw [fp]; exact ⟨a,ha⟩))
    congr 1
    exact fp.symm
  intro i j l s h
  have v : Visible (f.toOrderHom i) (f.toOrderHom j) (imageFlag f s) :=
    Or.inr ⟨a,by rintro z ⟨u,_,hu⟩; exact ha ⟨u,hu⟩⟩
  have g : Fixes p (imageFlag f s) := by rintro z _ ⟨u,_,rfl⟩; exact hp u
  erw [eq,D.action_eq,(D.faces e).visible _ _ v]
  exact D.at_face e _ v dp g

end Boundary

variable {l : ℕ}
def bd (f : m ⟶ ⦋l⦌) (h : Miss f) : (∂Δ[l] : SSet.{v}).obj (op m) :=
  ⟨stdSimplex.objEquiv.symm f,(mem_boundary_iff_notMem_range _).mpr h⟩

def ofSquare (b : (∂Δ[l] : SSet) ⟶ (relation.{u,v} F y).toSSet)
    (z : Δ[l] ⟶ Base.{v})
    (w : b ≫ baseMap (relation.{u,v} F y) = ∂Δ[l].ι ≫ z) :
    Boundary.{u,v} F y (SSet.yonedaEquiv z) where
  get f h := (b ≫ targetMap (relation.{u,v} F y)).app _ (bd f h)
  rel := by
    intro m p h
    have q : (b.app _ (bd p h)).val.1 = Base.map p.op (SSet.yonedaEquiv z) := by
      rw [SSet.yonedaEquiv_naturality]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app w (op m)) (bd p h)).trans ?_
      change z.app _ (stdSimplex.objEquiv.symm p) =
        z.app _ (stdSimplex.objEquiv.symm (𝟙 m ≫ p))
      rw [Category.id_comp]
    rw [← q]
    exact (b.app _ (bd p h)).property
  nat := by
    intro m n p r d e
    exact NatTrans.naturality_apply (b ≫ targetMap (relation.{u,v} F y)) r.op (bd p d)

theorem canPrepare (hs : MotDay.Expected.linear_substitution.{u,v})
    (a : Vertex A) (e : Prism.InCoordinates F A) (hf : Fiberwise F A) (y : A ⟶ B) :
    CanPrepare.{u,v} F y := by
  intro k b z w
  let D := ofSquare b z w
  refine prepare a e hf y _ _ (D.action e) ?_ ?_ ?_ ?_
  · intro m t
    have d : Miss (stdSimplex.objEquiv t.val) := (mem_boundary_iff_notMem_range t.val).mp t.property
    have q : D.get (stdSimplex.objEquiv t.val) d =
        (b ≫ targetMap (relation.{u,v} F y)).app m t := by
      change (b ≫ targetMap _).app m (bd _ d) = _
      rw [show bd.{v+1} _ d = t from Subtype.ext (stdSimplex.objEquiv.symm_apply_apply _)]
    rw [← q]
    exact D.agrees e _ d
  · intro i j m s h r f q
    obtain ⟨g,u,v⟩ := (D.action_valid e hs h r).2.1
    rw [eq_of_heq (q.symm.trans u)]
    exact v
  · exact fun _ _ _ _ h r => (D.action_valid e hs h r).2.2.1
  · intro i j s h r
    have p := (D.action_valid e hs h r).2.2.2 (𝟙 ⦋0⦌)
    erw [CategoryTheory.Functor.map_id,id_whiskerRight,Category.id_comp] at p
    exact p
end Glue

namespace Compose

/-- On an admissible flag the endpoints are ordered, so the totalized
transition index agrees with the actual pointed map of the simplex. -/
lemma fiberwiseOfRectification {D : SymmetricMonoidal.{v}} {C : SSet.{v}}
    (hf : MotDayFiberRectification.Fiberwise D C) : Recover.Fiberwise D.val C := by
  intro n x i j m s h
  rw [transitionIndex, dite_eq_left (Prism.ordered h)]
  exact hf n x i j (Prism.ordered h) m s h

/-- Compare the original diagram to the rectified one. The two comparisons
are composed in the diagram quasicategory, then evaluated at arity one. -/
theorem transportAndRectify (ha : Monoidal.Expected.ambient.{v})
    (ht : MotDayPowerTransport.Expected.transport.{v})
    (hr : MotDayFiberRectification.Expected.rectify.{v})
    (F : SymmetricMonoidal.{v}) (X C : SSet.{v}) [X.Quasicategory] [C.Quasicategory]
    (e : X ⟶ value F.val 1) (r : X ⟶ C)
    (he : CategoricalEquivalence e) (hR : CategoricalEquivalence r) :
    ∃ (E : SymmetricMonoidal.{v}) (d : Prism.InCoordinates E.val C)
      (j : Vertex (strong F E)) (f : value F.val 1 ⟶ value E.val 1),
      Slots.Projections d ∧ component (F := F) (G := E) j f ∧
      NaturallyEquivalent (e ≫ f) (r ≫ (Prism.oneIso d).hom) ∧ Recover.Fiberwise E.val C := by
  obtain ⟨D,c,k,a,hc,hk,ea⟩ := ht F X C e r he hR
  obtain ⟨E,d,l,b,hd,hl,cb,hf⟩ := hr C D c hc
  obtain ⟨j,f,hj,hf'⟩ := strong_comp (F := F) (G := D) (H := E) ha k l hk hl
  have h₁ := MotYonedaFree.whisker hf' e (𝟙 _)
  rw [Category.comp_id, Category.comp_id] at h₁
  have h₂ := MotYonedaFree.whisker ea (𝟙 _) b
  rw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc] at h₂
  have h₃ := MotYonedaFree.whisker cb r (𝟙 _)
  rw [Category.comp_id, Category.comp_id] at h₃
  exact ⟨E,d,j,f,hd,hj,⟨h₁.some ≪≫ h₂.some ≪≫ h₃.some⟩,fiberwiseOfRectification hf⟩

/-- The map from the empty pointed arity gives a vertex without requiring
a chosen object of the source. -/
def nullaryVertex {C : SSet.{v}} {D : MonoidalDiagram.{v}} (d : Prism.InCoordinates D C) :
    Vertex C :=
  let φ : Fin 0 → Option (Fin 1) := Fin.elim0
  (Slots.normalized d φ).app (op ⦋0⦌) (fun i : Fin 0 => Fin.elim0 i) 0

open MotYonedaFree Mot.Yoneda

/-- Transport along the equivalence with the full image before extending
across its inclusion. The factorization through the inclusion is exact. -/
theorem preparedModel (ha : Monoidal.Expected.ambient.{max (u+1) v})
    (ht : MotDayPowerTransport.Expected.transport.{max (u+1) v})
    (hr : MotDayFiberRectification.Expected.rectify.{max (u+1) v})
    (hs : MotDay.Expected.linear_substitution.{u,max (u+1) v})
    {X : SSet.{u+1}} [X.Quasicategory] (y : X ⟶ presheaves X) (hf : fullyFaithful y)
    (F : SymmetricMonoidal.{max (u+1) v}) (e : raised.{u,v} X ⟶ value F.val 1)
    (he : CategoricalEquivalence e) : PreparedModel.{u,v} y F e := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (presheaves X).Quasicategory := MotMappingCore.exponentials.2 X.op Spaces
  have : (fullImage y).toSSet.Quasicategory := fullQuasi _
  have : (raised.{u,v} X).Quasicategory := (Change.up.{u+1,v} X).quasi
  have : (raised.{u,v} (fullImage y).toSSet).Quasicategory :=
    (Change.up.{u+1,v} (fullImage y).toSSet).quasi
  let r := raise.{u+1,v}.map (factorImage y)
  have hR : CategoricalEquivalence r := raiseCategorical.{u+1,v} (factorEquivalence y hf)
  have fac : r ≫ inclusion.{u,v} y = raise.{u+1,v}.map y := by
    unfold r inclusion
    rw [← CategoryTheory.Functor.map_comp, factorImage_comp]
  obtain ⟨E,d,j,f,hd,hj,ef,hfib⟩ := transportAndRectify ha ht hr F
    (raised.{u,v} X) (raised.{u,v} (fullImage y).toSSet) e r he hR
  refine ⟨E,r,d,j,f,fac,hd,hj,ef,?_⟩
  intro _
  exact Glue.canPrepare hs (nullaryVertex d) d hfib (inclusion.{u,v} y)

end Compose

/-- Day convolution and the strong Yoneda comparison, conditional on the
diagram and multilinear extension results at the indicated universes. -/
theorem construction_conditional.{u₀,v₀}
    (ha : Monoidal.Expected.ambient.{max (u₀+1) v₀})
    (ht : MotDayPowerTransport.Expected.transport.{max (u₀+1) v₀})
    (hr : MotDayFiberRectification.Expected.rectify.{max (u₀+1) v₀})
    (hl : MotDay.Expected.linear_substitution.{u₀,max (u₀+1) v₀})
    (he : MotDay.Expected.extendTransitions.{u₀,max (u₀+1) v₀})
    (hp : MotDay.Expected.presheafHypotheses.{u₀,v₀}) :
    Mot.Day.Expected.construction.{u₀,v₀} := by
  intro X _ hs F e h
  obtain ⟨y,hy,hf,hd,_⟩ := MotYoneda.yoneda.{u₀,v₀} X hs
  have pm := Compose.preparedModel.{u₀,v₀} ha ht hr hl y hf F e h
  exact ⟨y,hy,hf,hd,Compose.assemble.{u₀,v₀} ha he hp X hs F e y hy hf hd pm⟩

/-- Day convolution on presheaves and the strong monoidal Yoneda functor. -/
theorem construction : Mot.Day.Expected.construction.{u,v} :=
  construction_conditional.{u,v} MotMonoidal.ambient MotDayPowerTransport.transport
    MotDayFiberRectification.rectify MotDay.Operations.linear_substitution
    MotDay.Core.extendTransitions MotDay.Core.presheafHypotheses

end GeoVolumeTwo.MotDayConstruction
