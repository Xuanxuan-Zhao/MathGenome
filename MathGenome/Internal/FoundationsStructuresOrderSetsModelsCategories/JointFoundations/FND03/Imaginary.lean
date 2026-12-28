import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Imaginary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImaginaryTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
import Batteries.Tactic.OpenPrivate
open FirstOrder Cardinal Filter Set
namespace JointFoundations.FND03.Imaginary
open Sorted RealComparison
universe u v w z t
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {n m : ℕ} {σ : Fin n → Kind L} {α : Type t}
set_option linter.unusedSectionVars false
open private templates from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoOrder
open private sampling typeEq ofTypeEq paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction

namespace RealComparison

lemma cardTagged (L : Language.{u,v}) : (tagged (signature L)).card ≤ tau L := by
  have ht : ℵ₀ ≤ tau L := le_max_right _ _
  have hp : #(Template L) ≤ tau L := by
    let f : (Σ m, Σ n, L.Formula (Fin m ⊕ Fin n)) → Template L :=
      fun x => ⟨x.1,x.2.1,x.2.2⟩
    refine (mk_le_of_surjective (f := f) ?_).trans ?_
    · rintro ⟨m,n,p⟩
      exact ⟨⟨m,n,p⟩,rfl⟩
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => tau L) (templates L)).trans ?_
    rw [sum_const,mk_nat,lift_aleph0,lift_uzero,aleph0_mul_eq ht]
  let g : L.Symbols ⊕ (Template L ⊕ Template L ⊕ Template L ⊕ Unit) →
      (tagged (signature L)).Symbols
    | .inl (.inl ⟨n,f⟩) => .inl ⟨n,.op (Func.original f)⟩
    | .inl (.inr ⟨n,r⟩) => .inr ⟨n,_,Rel.original r⟩
    | .inr (.inl p) => .inl ⟨1,.proj (Kind.classes p)⟩
    | .inr (.inr (.inl p)) => .inl ⟨_,.op (Func.projection p)⟩
    | .inr (.inr (.inr (.inl p))) => .inr ⟨_,_,Rel.incidence p⟩
    | .inr (.inr (.inr (.inr _))) => .inl ⟨1,.proj Kind.real⟩
  refine (mk_le_of_surjective (f := g) ?_).trans ?_
  · rintro (⟨n,f⟩|⟨n,a,r⟩)
    · change TaggedFunc (signature L) n at f
      cases f with
      | proj s =>
        change Kind L at s
        cases s with
        | real => exact ⟨.inr (.inr (.inr (.inr ()))),rfl⟩
        | classes p => exact ⟨.inr (.inl p),rfl⟩
      | @op n a s f =>
        change Func L n a s at f
        cases f with
        | original f => exact ⟨.inl (.inl ⟨_,f⟩),rfl⟩
        | projection p => exact ⟨.inr (.inr (.inl p)),rfl⟩
    · change Rel L n a at r
      cases r with
      | original r => exact ⟨.inl (.inr ⟨_,r⟩),rfl⟩
      | incidence p => exact ⟨.inr (.inr (.inr (.inl p))),rfl⟩
  · simp only [mk_sum,lift_id,lift_uzero,mk_unit,lift_one]
    exact add_le_of_le ht (by simpa only [Language.card,mk_sum] using (show L.card ≤ tau L from le_max_left _ _)) (add_le_of_le ht hp
      (add_le_of_le ht hp (add_le_of_le ht hp (one_le_aleph0.trans ht))))

lemma hull (A : Set (Point L M)) :
    ∃ (N : Sorted.Model.{max u v,max u v,max u v w} (signature L))
      (f : Sorted.Map N (expansion L M)), Elementary f ∧ MapsInto f A ∧
      #(Element N) ≤ max #A (lift.{w} (tau L)) := by
  obtain ⟨N,f,hf,hA,h⟩ := downward A
  refine ⟨N,f,hf,hA,?_⟩
  rw [lift_id'.{max u v,w},lift_id'.{max u v,w},lift_umax.{max u v,w}] at h
  exact h.trans (max_le (max_le ((lift_le.mpr (cardTagged L)).trans (le_max_right _ _))
    (le_max_left _ _)) ((by simpa using (lift_le.{w}.mpr (show ℵ₀ ≤ tau L from le_max_right _ _)) :
    ℵ₀ ≤ lift.{w} (tau L)).trans (le_max_right _ _)))

section Base
variable {A : Set (Point L M)} {s : Kind L}
abbrev sorts (A : Set (Point L M)) := fun a : A => a.val.1
abbrev params (A : Set (Point L M)) : Assignment (expansion L M) (sorts A) :=
  fun a => a.val.2

abbrev enlarged (A : Set (Point L M)) (s : Kind L) (X : Type z) :=
  Sum.elim (sorts A) (fun _ : X => s)

def addParams {X : Type z} (A : Set (Point L M)) (s : Kind L) (g : X → domain M s) :
    Assignment (expansion L M) (enlarged A s X)
  | .inl a => a.val.2
  | .inr x => g x

def liftOne {X : Type z} (p : OneFormula (expansion L M) A s) :
    Formula (signature L) (extend (enlarged A s X) s) :=
  reindex ⟨Option.map Sum.inl, by intro j; cases j <;> rfl⟩ p

lemma liftOne_ok {X : Type z} (g : X → domain M s) (p : OneFormula (expansion L M) A s)
    (x : domain M s) :
    Holds (expansion L M) (liftOne p) (push _ (addParams A s g) x) ↔ x ∈ solutions A s p :=
  reindex_holds _ p (push _ (params A) x) _ (by intro j; cases j <;> rfl)

def equalParam (A : Set (Point L M)) (s : Kind L) {X : Type z} (i : X) :
    Formula (signature L) (extend (enlarged A s X) s) :=
  .eq (s := s) (Term.var (τ := C (extend (enlarged A s X) s) []) (.inl none)) (Term.var (τ := C (extend (enlarged A s X) s) []) (.inl (some (.inr i))))

lemma in_model {N : Sorted.Model.{max u v,max u v,z} (signature L)}
    {f : Sorted.Map N (expansion L M)} (hf : Elementary f) (hA : MapsInto f A)
    {b : Point L M} (hb : b ∈ closure A) : ∃ x, f b.1 x = b.2 := by
  classical
  obtain ⟨s,b⟩ := b
  obtain ⟨p,hp,fin⟩ := hb
  change b ∈ solutions A s p at hp
  change (solutions A s p).Finite at fin
  let X := (f s) ⁻¹' solutions A s p
  have hX : X.Finite := fin.preimage (hf.injective s).injOn
  let g := fun i : X => f s i.val
  choose a ha using fun j : A => hA j.val j.property
  let c : Assignment N (enlarged A s X) := fun
    | .inl j => a j
    | .inr i => i.val
  have h : Agree c (addParams A s g) := by
    have e : addParams A s g = fun i => f _ (c i) := by
      funext i
      cases i with
      | inl j => exact (ha j).symm
      | inr i => rfl
    rw [e]
    exact elementary_apply f hf c
  let q := insert (liftOne (X := X) p) (range fun i : X => (equalParam A s i).neg)
  let := hX.to_subtype
  obtain ⟨r,_,hr⟩ := finite_conj (M := N) (N := expansion L M) q
    ((finite_range _).insert _)
  by_contra hn
  have ex : Holds _ (abstractOne s r) (addParams A s g) := by
    apply (abstractOne_holds _ _ _).mpr
    refine ⟨b,(hr _).mpr ?_⟩
    rintro _ (rfl|⟨i,rfl⟩)
    · exact (liftOne_ok g p b).mpr hp
    · exact fun e => hn ⟨i.val, Eq.symm e⟩
  obtain ⟨x,hx⟩ := (abstractOne_holds _ _ _).mp ((h _).mpr ex)
  have e : push (expansion L M) (addParams A s g) (f s x) =
      fun j => f _ (push N c x j) := by
    funext j
    rcases j with _|(_|i)
    · rfl
    · exact (ha _).symm
    · rfl
  have he := (hr (push _ (addParams A s g) (f s x))).mp
    (by rw [e]; exact (elementary_apply f hf _ r).mp hx)
  have hx' : x ∈ X := (liftOne_ok g p _).mp (he _ (mem_insert _ _))
  exact he _ (mem_insert_of_mem _ (mem_range_self (f := fun i : X =>
    (equalParam A s i).neg) ⟨x,hx'⟩)) rfl

end Base
end RealComparison

theorem bound (A : Set (Point L M)) : #(closure A) ≤ #A + lift.{w} (tau L) := by
  obtain ⟨N,f,hf,hA,h⟩ := hull A
  let g : Element N → Point L M := fun x => ⟨_,f _ x.2⟩
  have sub : closure A ⊆ range g := by
    intro b hb
    obtain ⟨x,hx⟩ := in_model hf hA hb
    exact ⟨⟨_,x⟩,congrArg (Sigma.mk b.1) hx⟩
  exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans (h.trans (max_le le_self_add le_add_self)))

namespace RealComparison
variable {A : Set (Point L M)} {s : Kind L}

lemma avoid (hs : IsSaturated L M κ) (ha : HasCardinalLT A κ)
    {b : domain M s} (hb : (⟨s,b⟩ : Point L M) ∉ closure A)
    {X : Type z} (hx : HasCardinalLT X κ) (g : X → domain M s) :
    ∃ y : domain M s, Agree (push _ (params A) y) (push _ (params A) b) ∧ y ∉ range g := by
  classical
  let T : Set (OneFormula (expansion L M) A s) := {p | b ∈ solutions A s p}
  let D := Finset T × Finset X
  have sample (d : D) : ∃ y : domain M s, (∀ p ∈ d.1, y ∈ solutions A s p.val) ∧
      ∀ i ∈ d.2, y ≠ g i := by
    obtain ⟨p,hp,_⟩ := finite_conj (M := expansion L M) (N := expansion L M) _
      (d.1.finite_toSet.image Subtype.val)
    have hi : (solutions A s p).Infinite := fun h => hb ⟨p,
      (hp (push _ (params A) b)).mpr (by rintro _ ⟨r,_,rfl⟩; exact r.property),h⟩
    obtain ⟨y,hy,hn⟩ := hi.exists_notMem_finite (d.2.finite_toSet.image g)
    exact ⟨y,fun r hr => (hp (push _ (params A) y)).mp hy _ ⟨r,hr,rfl⟩,
      fun i h e => hn ⟨i,h,e.symm⟩⟩
  choose z hz using sample
  let U := Ultrafilter.of (atTop : Filter D)
  obtain ⟨y,hy⟩ := sortedLimitVars (saturated hs) (addParams A s g)
    ((hasCardinalLT_sum_iff _ _ _ hs.1).mpr ⟨ha,hx⟩) U (s := s) z
  have pos (p : OneFormula (expansion L M) A s) (h : p ∈ T) : y ∈ solutions A s p := by
    apply (liftOne_ok g p y).mp
    apply (hy _).mpr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (({⟨p,h⟩},∅) : D)] with d hd
    exact (liftOne_ok g p _).mpr ((hz d).1 ⟨p,h⟩ (hd.1 (Finset.mem_singleton_self _)))
  refine ⟨y,fun p => ⟨fun h => ?_,pos p⟩,?_⟩
  · by_contra hn
    exact (holds_neg _ (push _ (params A) y)).mp (pos p.neg hn) h
  · rintro ⟨i,rfl⟩
    have h := (hy (equalParam A s i)).mp rfl
    have he : ∀ᶠ d in U.toFilter, i ∈ d.2 := by
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      filter_upwards [eventually_ge_atTop ((∅,{i}) : D)] with d hd
      exact hd.2 (Finset.mem_singleton_self _)
    obtain ⟨d,hd,hi⟩ := (h.and he).exists
    exact (hz d).2 i hi hd

end RealComparison

theorem intersection (hk : lift.{w} (tau L) < lift.{max u v} κ)
    (hs : IsSaturated L M κ) (hh : IsStronglyHomogeneous L M κ)
    (A : Set (Point L M)) (ha : HasCardinalLT A κ) (b : Point L M) :
    b ∈ closure A ↔ ∀ (N : Sorted.Model.{max u v,max u v,max u v w} (signature L))
      (f : Sorted.Map N (expansion L M)), Elementary f → HasCardinalLT (Element N) κ →
      MapsInto f A → ∃ x, f b.1 x = b.2 := by
  refine ⟨fun h _ _ hf _ hA => in_model hf hA h,fun h => ?_⟩
  by_contra hb
  obtain ⟨N,f,hf,hA,hn⟩ := hull A
  have small : HasCardinalLT (Element N) κ := by
    unfold HasCardinalLT at ha ⊢
    rw [lift_id'.{w,max u v},lift_umax.{w,max u v}] at ha ⊢
    exact hn.trans_lt (max_lt ha hk)
  have hx : HasCardinalLT (N.D b.1) κ := small.of_injective (Sigma.mk b.1)
    (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨y,hy,out⟩ := avoid hs ha hb hx (f b.1)
  obtain ⟨_,g,hg,_,_,eq⟩ := homogeneous hs hh
    ((hasCardinalLT_option_iff _ _ hs.1).mpr ha) _ _ hy
  let t : Sorted.Map N (expansion L M) := fun s x => g s (f s x)
  have ht : Elementary t := fun p => (hf p).trans (elementary_apply g hg _ p)
  have htA : MapsInto t A := by
    intro a h
    obtain ⟨x,hx⟩ := hA a h
    exact ⟨x,(congrArg (g _) hx).trans (eq (some ⟨a,h⟩))⟩
  obtain ⟨x,hx⟩ := h N t ht small htA
  exact out ⟨x,hg.injective _ (hx.trans (eq none).symm)⟩

namespace RealComparison

lemma pullRelabel {V : Type*} {τ : V → Kind L} (p : Formula (signature L) τ)
    (r : Slots τ → α) (a : α → M) (b : Assignment (expansion L M) τ)
    (h : ∀ j, pack (M := M) (τ j) (fun i => a (r ⟨j,i⟩)) = b j) :
    ((pull p).relabel r).Realize a ↔ Holds _ p b := by
  rw [Language.Formula.realize_relabel,pull_ok]
  rw [show assemble τ (a ∘ r) = b from funext h]

end RealComparison

theorem stableExpansion {T : L.Theory} (ht : CompleteWithInfiniteModel T) (hs : Stable T)
    {m n : ℕ} (τ : Fin m → Kind L) (σ : Fin n → Kind L)
    (p : Formula (signature L) (Sum.elim τ σ)) :
    ¬ ∀ k : ℕ, ∃ (M : Language.Theory.ModelType.{u,v,max u v} T)
      (a : Fin k → Assignment (expansion L M) τ) (b : Fin k → Assignment (expansion L M) σ),
      ∀ i j, Holds (expansion L M) p (combine (a i) (b j)) ↔ i < j := by
  classical
  intro h
  let e := Fintype.equivFin (Slots τ)
  let f := Fintype.equivFin (Slots σ)
  let r : Slots (Sum.elim τ σ) → Fin _ ⊕ Fin _ := fun
    | ⟨.inl i,j⟩ => .inl (e ⟨i,j⟩)
    | ⟨.inr i,j⟩ => .inr (f ⟨i,j⟩)
  apply (stable_iff_noOrder ht).mp hs ((pull p).relabel r)
  intro k
  obtain ⟨N,a,b,hp⟩ := h k
  choose x hx using fun i => representatives τ (a i)
  choose y hy using fun j => representatives σ (b j)
  refine ⟨N,fun i => x i ∘ e.symm,fun j => y j ∘ f.symm,fun i j =>
    (pullRelabel p r _ _ ?_).trans (hp i j)⟩
  rintro (l|l)
  · change pack (τ l) (fun t => x i (e.symm (e ⟨l,t⟩))) = a i l
    simp only [Equiv.symm_apply_apply]
    exact congrFun (hx i) l
  · change pack (σ l) (fun t => y j (f.symm (f ⟨l,t⟩))) = b j l
    simp only [Equiv.symm_apply_apply]
    exact congrFun (hy j) l

namespace RealComparison

lemma realUp {V : Type*} (φ : L.Formula V) :
    ∃ p : Formula (signature L) (reals L V), ∀ a : V → M,
      φ.Realize a ↔ Holds (expansion L M) p a := by
  let r : V ⊕ Fin 0 → RT (reals L V) [] :=
    Sum.elim (fun i => Term.var (τ := C (reals L V) []) (.inl i)) Fin.elim0
  refine ⟨rf φ r,fun a => Iff.symm ?_⟩
  apply rf_ok
  rintro (i|i)
  · rfl
  · exact Fin.elim0 i

lemma realDown {V : Type*} (p : Formula (signature L) (reals L V)) :
    ∃ φ : L.Formula V, ∀ a : V → M, φ.Realize a ↔ Holds (expansion L M) p a :=
  ⟨(pull p).relabel Sigma.fst,fun a => pullRelabel p _ a a (fun _ => rfl)⟩

lemma upMatch (φ : L.Formula (α ⊕ Fin n)) : ∃ p, Matches φ p M := by
  obtain ⟨p,hp⟩ := realUp (M := M) φ
  let r : Ren (L := signature L) (reals L (α ⊕ Fin n))
      (Sum.elim (reals L α) (reals L (Fin n))) := ⟨id,by rintro (i|i) <;> rfl⟩
  exact ⟨reindex r p,fun a b => (hp _).trans
    (reindex_holds r p _ (combine (L := L) (M := M) (τ := reals L α)
      (ρ := reals L (Fin n)) a b) (by rintro (i|i) <;> rfl)).symm⟩

lemma downMatch (p : Test L α (reals L (Fin n))) : ∃ φ, Matches φ p M :=
  ⟨(pull p).relabel Sigma.fst,fun a b => pullRelabel p _ _ _ (by rintro (i|i) <;> rfl)⟩

section Sequences
variable {I : Type w} [LinearOrder I] {A : Set M}

abbrev raw (A : Set M) (s : I → α → M) (x : Fin m → I) : A ⊕ (Fin m × α) → M :=
  Sum.elim Subtype.val (fun j => s (x j.1) j.2)

def uniform (L : Language.{u,v}) {M : Type w} [L.Structure M] (A : Set M) (s : I → α → M) :=
  ∀ (m : ℕ) (x y : Fin m → I), StrictMono x → StrictMono y →
    ∀ φ : L.Formula (A ⊕ (Fin m × α)), φ.Realize (raw A s x) ↔ φ.Realize (raw A s y)

lemma uniform_iff (s : I → α → M) :
    uniform L A s ↔ IsIndiscernibleOver L A s := by
  constructor
  · intro h k x y hx hy
    apply typeEq
    intro p
    exact (paramRealize p _).trans ((h k x y hx hy _).trans (paramRealize p _).symm)
  · intro h k x y hx hy p
    let q : L[[A]].Formula (Fin k × α) := Language.BoundedFormula.constantsVarsEquiv.symm p
    have E (z : Fin k → I) : q.Realize (fun j => s (z j.1) j.2) ↔ p.Realize (raw A s z) := by
      rw [paramRealize]
      simp only [q,Equiv.apply_symm_apply]
    exact (E x).symm.trans ((ofTypeEq (h _ _ _ hx hy) q).trans (E y))

lemma indiscReal (s : I → Fin n → M) :
    IsIndiscernibleOver L A s ↔ Indisc (σ := reals L (Fin n)) A s := by
  rw [← uniform_iff]
  constructor
  · intro h k x y hx hy p
    have E (z : Fin k → I) := pullRelabel p Sigma.fst (raw A s z)
      (block (σ := reals L (Fin n)) A s z) (by rintro (i|i) <;> rfl)
    exact (E x).symm.trans ((h k x y hx hy _).trans (E y))
  · intro h k x y hx hy p
    obtain ⟨q,hq⟩ := realUp (M := M) p
    let r : Ren (L := signature L) (reals L (A ⊕ (Fin k × Fin n)))
        (Sum.elim (reals L A) (fun _ : Fin k × Fin n => Kind.real)) :=
      ⟨id,by rintro (i|i) <;> rfl⟩
    have E (z : Fin k → I) := (hq (raw A s z)).trans
      (reindex_holds r q _ (block (σ := reals L (Fin n)) A s z)
        (by rintro (i|i) <;> rfl)).symm
    exact (E x).trans ((h k x y hx hy _).trans (E y).symm)

lemma dividesReal {φ : L.Formula (α ⊕ Fin n)} {p : Test L α (reals L (Fin n))}
    (h : Matches φ p M) (b : Fin n → M) :
    DividesOver L κ A φ b ↔ Divides κ A p b := by
  constructor
  · rintro ⟨J,o,i,hj,s,y,hy,e,hi,k,hk,hc⟩
    refine ⟨J,o,i,hj,s,y,hy,e,(indiscReal _).mp hi,k,hk,fun j hj ha => hc j hj ?_⟩
    exact ⟨ha.choose,fun r => (h _ _).mpr (ha.choose_spec r)⟩
  · rintro ⟨J,o,i,hj,s,y,hy,e,hi,k,hk,hc⟩
    refine ⟨J,o,i,hj,s,y,hy,e,(indiscReal _).mpr hi,k,hk,fun j hj ha => hc j hj ?_⟩
    exact ⟨ha.choose,fun r => (h _ _).mp (ha.choose_spec r)⟩

variable [Infinite I]

lemma extractBlocks (hs : IsSaturated L M κ) (ha : HasCardinalLT A κ)
    (hi : HasCardinalLT I κ) (s : I → Assignment (expansion L M) σ)
    (h : Indisc A s) (e : Slots σ ≃ Fin m) :
    ∃ y : I → Fin m → M, uniform L A y ∧
      ∀ k (x : Fin k → I), StrictMono x →
        Agree (block A (fun i => assemble σ (y i ∘ e)) x) (block A s x) := by
  classical
  choose a ha' using fun i => representatives σ (s i)
  let b := fun i => a i ∘ e.symm
  let T := Σ k, L.Formula (A ⊕ (Fin k × Fin m))
  obtain ⟨U,f,hf,ht⟩ := sampling (I := I) I (fun q : T => q.1)
    (fun q x => q.2.Realize (raw A b x))
  let D := Finset I × Finset T
  let v : A ⊕ (I × Fin m) → D → M :=
    Sum.elim (fun j _ => j.val) (fun j d => b (f d j.1) j.2)
  obtain ⟨w,hw,lim⟩ := limits hs U v ((hasCardinalLT_sum_iff _ _ _ hs.1).mpr
    ⟨ha,hasCardinalLT_prod hs.1 hi (hasCardinalLT_of_finite _ _ hs.1)⟩)
  let y := fun i j => w (.inr (i,j))
  have los (k : ℕ) (x : Fin k → I) (p : L.Formula (A ⊕ (Fin k × Fin m))) :
      p.Realize (raw A y x) ↔ ∀ᶠ d in U.toFilter, p.Realize (raw A b (f d ∘ x)) := by
    let r := Sum.map (id : A → A) (Prod.map x (id : Fin m → Fin m))
    have E : raw A y x = w ∘ r := by
      funext j
      cases j with
      | inl j => exact (hw (.inl j) j.val rfl).symm
      | inr j => rfl
    rw [E,← Language.Formula.realize_relabel,lim]
    apply eventually_congr
    apply Eventually.of_forall
    intro d
    rw [Language.Formula.realize_relabel]
    apply iff_of_eq; apply congrArg p.Realize
    funext j
    cases j <;> rfl
  refine ⟨y,fun k x z hx hz p => (los k x p).trans
    ((eventually_congr (ht ⟨k,p⟩ x z hx hz)).trans (los k z p).symm),?_⟩
  intro k x hx p
  let r : Slots (Sum.elim (reals L A) (fun j : Fin k × Fin n => σ j.2)) →
      A ⊕ (Fin k × Fin m) := fun
    | ⟨.inl j,_⟩ => .inl j
    | ⟨.inr j,t⟩ => .inr (j.1,e ⟨j.2,t⟩)
  refine (pullRelabel p r (raw A y x) _ (by rintro (j|j) <;> rfl)).symm.trans
    ((los k x _).trans ?_)
  have E : ∀ᶠ d in U.toFilter, ((pull p).relabel r).Realize (raw A b (f d ∘ x)) ↔
      Holds _ p (block A s x) := by
    filter_upwards [hf k x hx] with d hd
    refine (pullRelabel p r _ _ ?_).trans (h k _ x hd hx p)
    rintro (j|j)
    · rfl
    · change pack (σ j.2) (fun t => a (f d (x j.1)) (e.symm (e ⟨j.2,t⟩))) =
        s (f d (x j.1)) j.2
      simp only [Equiv.symm_apply_apply]
      exact congrFun (ha' _) _
  exact (eventually_congr E).trans eventually_const

abbrev seqSort (L : Language) (A : Set M) (I : Type w) {n : ℕ} (σ : Fin n → Kind L) :=
  Sum.elim (reals L A) (fun j : I × Fin n => σ j.2)

def sequenceArgs (A : Set M) (s : I → Assignment (expansion L M) σ) :
    Assignment (expansion L M) (seqSort L A I σ)
  | .inl j => j.val
  | .inr j => s j.1 j.2

lemma agreeAll (s t : I → Assignment (expansion L M) σ)
    (h : ∀ k (x : Fin k → I), StrictMono x → Agree (block A s x) (block A t x)) :
    Agree (sequenceArgs A s) (sequenceArgs A t) := by
  classical
  intro p
  obtain ⟨F,hF⟩ := support (M := M) p
  let i₀ := Classical.arbitrary I
  let R := insert i₀ (F.image (Sum.elim (fun _ => i₀) Prod.fst))
  let x := R.orderEmbOfFin (k := R.card) rfl
  let d (i : I) : R := if hi : i ∈ R then ⟨i,hi⟩ else ⟨i₀,Finset.mem_insert_self _ _⟩
  let l (i : I) := (R.orderIsoOfFin (k := R.card) rfl).symm (d i)
  have hl (i : I) (hi : i ∈ R) : x (l i) = i := by
    change ((R.orderIsoOfFin rfl) (l i)).val = i
    simp [l,d,hi]
  let r : Ren (L := signature L) (seqSort L A I σ)
      (Sum.elim (reals L A) (fun j : Fin R.card × Fin n => σ j.2)) :=
    ⟨Sum.map id (Prod.map l id),by rintro (i|i) <;> rfl⟩
  have E (u : I → Assignment (expansion L M) σ) :
      Holds _ p (sequenceArgs A u) ↔ Holds _ (reindex r p) (block A u x) := by
    let v := sequenceArgs A (fun i => u (x (l i)))
    refine (hF _ v ?_).trans (reindex_holds r p v _ (by rintro (i|i) <;> rfl)).symm
    rintro (j|⟨i,j⟩) hj
    · rfl
    · change u i j = u (x (l i)) j
      rw [hl i (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))]
  exact (E s).trans ((h _ x x.strictMono _).trans (E t).symm)

lemma liftIndisc (hs : IsSaturated L M κ) (hh : IsStronglyHomogeneous L M κ)
    (ha : HasCardinalLT A κ) (hi : HasCardinalLT I κ)
    (s : I → Assignment (expansion L M) σ) (h : Indisc A s) (e : Slots σ ≃ Fin m) :
    ∃ y : I → Fin m → M, IsIndiscernibleOver L A y ∧ ∀ i, assemble σ (y i ∘ e) = s i := by
  obtain ⟨y,hy,hb⟩ := extractBlocks hs ha hi s h e
  have small := (hasCardinalLT_sum_iff A (I × Fin n) κ hs.1).mpr
    ⟨ha,hasCardinalLT_prod hs.1 hi (hasCardinalLT_of_finite _ _ hs.1)⟩
  obtain ⟨g,f,_,_,hf,he⟩ := homogeneous hs hh small _ _ (agreeAll _ _ hb)
  have fix (a : A) : g a.val = a.val :=
    (hf .real (fun _ => a.val)).symm.trans (he (.inl a))
  refine ⟨fun i => g ∘ y i,(uniform_iff _).mp ?_,?_⟩
  · intro k x z hx hz p
    have E (x : Fin k → I) :
        p.Realize (raw A (fun i => g ∘ y i) x) ↔ p.Realize (raw A y x) := by
      have eq : raw A (fun i => g ∘ y i) x = g.toElementaryEmbedding ∘ raw A y x := by
        funext j
        cases j with
        | inl a => exact (fix a).symm
        | inr j => rfl
      rw [eq]
      exact g.toElementaryEmbedding.map_formula p _
    exact (E x).trans ((hy _ _ _ hx hz p).trans (E z).symm)
  · intro i
    funext j
    exact (hf (σ j) (fun t => y i (e ⟨j,t⟩))).symm.trans (he (.inr (i,j)))
end Sequences

lemma dividingDisjunct (hs : IsSaturated L M κ) (hh : IsStronglyHomogeneous L M κ)
    {A : Set M} (ha : #A < κ) {p : Test L α σ} {b : Assignment (expansion L M) σ}
    (h : Divides κ A p b) :
    ∃ (m : ℕ) (φ : L.Formula (α ⊕ Fin m)) (c : Fin m → M),
      DividesOver L κ A φ c ∧ ∀ a, instanceHolds p a b ↔ φ.Realize (Sum.elim a c) := by
  classical
  obtain ⟨I,o,i,hi,s,j,hj,rfl,h,k,hk,hc⟩ := h
  let e := Fintype.equivFin (Slots σ)
  let m := Fintype.card (Slots σ)
  obtain ⟨y,hy,he⟩ := liftIndisc hs hh ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr ha)
    ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr hi) s h e
  let r : Slots (Sum.elim (reals L α) σ) → α ⊕ Fin m := fun
    | ⟨.inl a,_⟩ => .inl a
    | ⟨.inr l,t⟩ => .inr (e ⟨l,t⟩)
  let φ := (pull p).relabel r
  have E (a : α → M) (l : I) : instanceHolds p a (s l) ↔ φ.Realize (Sum.elim a (y l)) := by
    apply Iff.symm
    apply pullRelabel
    rintro (j|j)
    · rfl
    · exact congrFun (he l) j
  refine ⟨m,φ,y j,⟨I,o,i,hi,y,j,hj,rfl,hy,k,hk,?_⟩,fun a => E a j⟩
  rintro x hx ⟨a,hx'⟩
  exact hc x hx ⟨a,fun l => (E a _).mpr (hx' l)⟩

end RealComparison

theorem compareReal (_hk : ℵ₀ < κ) (hs : IsSaturated L M κ) (hh : IsStronglyHomogeneous L M κ)
    (A : Set M) (ha : #A < κ) (α : Type t) (n : ℕ) :
    (∀ φ : L.Formula (α ⊕ Fin n), ∃ p, Matches φ p M) ∧
    (∀ p : Test L α (reals L (Fin n)), ∃ φ, Matches φ p M) ∧
    ∀ φ p, Matches (L := L) (α := α) (n := n) φ p M → ∀ b : Fin n → M,
      (DividesOver L κ A φ b ↔ Divides κ A p b) ∧
      (ForksOver L κ A φ b ↔ Forks κ A p b) := by
  classical
  refine ⟨upMatch,downMatch,fun φ p h b => ⟨dividesReal h b,?_⟩⟩
  constructor
  · rintro ⟨d,m,q,c,hq,hc⟩
    choose r hr using fun i => upMatch (M := M) (q i)
    refine ⟨d,m,fun i => reals L (Fin (m i)),r,c,
      fun i => (dividesReal (hr i) _).mp (hq i),?_⟩
    intro a hp
    obtain ⟨i,hi⟩ := hc a ((h _ _).mpr hp)
    exact ⟨i,(hr i _ _).mp hi⟩
  · rintro ⟨d,m,ρ,q,c,hq,hc⟩
    choose l ψ y hy using fun i => dividingDisjunct hs hh ha (hq i)
    refine ⟨d,l,ψ,y,fun i => (hy i).1,?_⟩
    intro a hp
    obtain ⟨i,hi⟩ := hc a ((h _ _).mp hp)
    exact ⟨i,((hy i).2 a).mp hi⟩


namespace RealComparison

open Language Language.Structure in
lemma limitType (B : Set M) {I : Type z} (U : Ultrafilter I) (x : I → Fin n → M) :
    ∃ q : TypesOver L B n, ∀ φ : L[[B]].Formula (Fin n),
      Formula.equivSentence φ ∈ q ↔ ∀ᶠ i in U.toFilter, φ.Realize (x i) := by
  let D := fun _ : I => M
  let Y := U.toFilter.Product D
  let : L[[B]].Structure Y := Ultraproduct.«structure» (L := L[[B]]) (u := U) (M := D)
  have : Y ⊨ namedTheory L B := by
    constructor
    intro p hp
    exact (Ultraproduct.sentence_realize (M := D) (u := U) p).mpr
      (Eventually.of_forall fun _ => hp)
  let a : Fin n → Y := fun j => classOf U.toFilter (D := D) (fun i => x i j)
  refine ⟨(namedTheory L B).typeOf a, fun φ => ?_⟩
  rw [Theory.CompleteType.formula_mem_typeOf]
  exact Ultraproduct.realize_formula_cast (u := U) (M := D) φ (fun j i => x i j)

lemma countSort (A : Set (Point L M)) (s : Kind L)
    (r : Slots (sorts A) → M) (hr : assemble (sorts A) r = params A) :
    #{p : Set (OneFormula (expansion L M) A s) // CompleteType (expansion L M) A s p} ≤
      #(TypesOver L (range r) (width s)) := by
  classical
  let B := range r
  let ρ : Slots (extend (sorts A) s) → B ⊕ Fin (width s)
    | ⟨none,j⟩ => .inr j
    | ⟨some a,j⟩ => .inl (rangeFactorization r ⟨a,j⟩)
  let F := OneFormula (expansion L M) A s
  let tr : F → L[[B]].Formula (Fin (width s)) := fun φ =>
    Language.BoundedFormula.constantsVarsEquiv.symm ((pull φ).relabel ρ)
  have ok (φ : F) (x : Fin (width s) → M) :
      (tr φ).Realize x ↔ Holds (expansion L M) φ (push _ (params A) (s := s) (pack s x)) := by
    refine (variablesToNames (L := L) x default ((pull φ).relabel ρ)).trans ?_
    apply pullRelabel
    rintro (_|a)
    · rfl
    · exact congrFun hr a
  let P := {p : Set F // CompleteType (expansion L M) A s p}
  have liftType (p : P) : ∃ q : TypesOver L B (width s), ∀ φ : F,
      φ ∈ p.val ↔ Language.Formula.equivSentence (tr φ) ∈ q := by
    obtain ⟨b,hb⟩ := Sorted.finiteWitness p.property.1
    choose x hx using fun i => onto (M := M) s (b i)
    let U := Ultrafilter.of (atTop : Filter (Finset p.val))
    obtain ⟨q,hq⟩ := limitType (L := L) B U x
    let R : Set F := {φ | ∀ᶠ i in U.toFilter,
      Holds (expansion L M) φ (push _ (params A) (s := s) (b i))}
    have sub : p.val ⊆ R := fun φ h => hb φ h
    have hR : PartialType (expansion L M) A s R := by
      intro d hd h
      let := hd.to_subtype
      have he : ∀ᶠ i in U.toFilter, ∀ φ : d,
          Holds (expansion L M) φ.val (push _ (params A) (s := s) (b i)) :=
        eventually_all.mpr fun φ => h φ.property
      obtain ⟨i,hi⟩ := he.exists
      exact ⟨b i,fun φ hφ => hi ⟨φ,hφ⟩⟩
    refine ⟨q,fun φ => ?_⟩
    rw [hq]
    have mem : φ ∈ p.val ↔ φ ∈ R := ⟨fun h => sub h, fun h => p.property.2 R sub hR h⟩
    refine mem.trans (eventually_congr (Eventually.of_forall fun i => ?_))
    rw [ok,hx]
  choose f hf using liftType
  apply mk_le_of_injective (f := f)
  intro p q e
  apply Subtype.ext
  ext φ
  rw [hf,hf,e]

end RealComparison

theorem stableTypeBound {T : L.Theory} (ht : CompleteWithInfiniteModel T) (hs : Stable T) :
    ∃ κ : Cardinal.{max u v}, max (tagged (signature L)).card ℵ₀ ≤ κ ∧
      ∀ (M : Language.Theory.ModelType.{u,v,max u v} T) (A : Set (Point L M)), #A ≤ κ →
        ∀ s : Kind L, #{p : Set (OneFormula (expansion L M) A s) //
          CompleteType (expansion L M) A s p} ≤ κ := by
  obtain ⟨K,hK⟩ := hs
  have h : tau L ≤ K := by simpa using hK.1
  have hk : ℵ₀ ≤ K := (le_max_right _ _).trans h
  refine ⟨K,max_le ((cardTagged L).trans h) hk,fun M A ha s => ?_⟩
  obtain ⟨r,hr⟩ := representatives (sorts A) (params A)
  have small : HasCardinalLT A (Order.succ K) :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (Order.lt_succ_of_le ha)
  have hr' : #(range r) ≤ K := by
    apply Order.lt_succ_iff.mp
    apply (hasCardinalLT_iff_cardinal_mk_lt _ _).mp
    exact (smallSlots (hk.trans (Order.le_succ K)) small (sorts A)).of_surjective
      (rangeFactorization r) rangeFactorization_surjective
  refine (countSort A s r hr).trans ?_
  simpa using StabilityCardinal.finiteArity ht hK M (range r) (by simpa using hr') (width s)

end JointFoundations.FND03.Imaginary
