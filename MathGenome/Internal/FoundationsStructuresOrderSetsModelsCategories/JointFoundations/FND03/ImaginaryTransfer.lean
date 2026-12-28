import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stationary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Imaginary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.StableSimple
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ExtensionBase
import Batteries.Tactic.OpenPrivate

open FirstOrder Cardinal Filter Set
namespace JointFoundations.FND03.Imaginary.Transfer
open private paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open Sorted RealComparison
open private rank_map from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ExtensionBase
open private templateCount from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_01
universe u v w t z
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A B : Set (Point L M)}
  {α : Type t} {τ : α → Kind L} {n m d k : ℕ} {σ : Fin n → Kind L}

def Fixes (A : Set (Point L M)) (e : M ≃[L] M) :=
  ∃ f : Sorted.Map (expansion L M) (expansion L M), Elementary f ∧
    (∀ s (x : Fin (width s) → M), f s (pack s x) = pack s (e ∘ x)) ∧
    ∀ a : A, f a.val.1 a.val.2 = a.val.2

def Wide (_κ : Cardinal.{w}) (A : Set (Point L M)) (X : Set (Fin m → M)) (k : ℕ) :=
  ∃ s : ℕ → (M ≃[L] M), (∀ j, Fixes A (s j)) ∧
    ∀ j : Fin k → ℕ, Function.Injective j →
      ¬ ∃ a : Fin m → M, ∀ r, (s (j r)).symm ∘ a ∈ X

/-- Homogeneity transports the classes themselves. Pulling each translate back by the
inverse real automorphism preserves the uniform inconsistency bound. -/
lemma moves (amb : IsAmbient T M κ) (ha : HasCardinalLT A κ)
    {φ : Test τ σ} {b : Tuple M σ} (dv : Divides κ A φ b)
    (r : Slots τ → Fin m) :
    ∃ k, 0 < k ∧ Wide κ A {x : Fin m → M | assemble τ (x ∘ r) ∈ locus φ b} k := by
  obtain ⟨I,o,i,_,s,l,_,rfl,ind,k,hk,bad⟩ := dv
  have hh : IsStronglyHomogeneous L M κ :=
    fun X g hg hx => amb.2.2.2.2 X (by simpa using hx) g hg
  let g := Infinite.natEmbedding I
  have mono (i : I) : StrictMono (fun _ : Fin 1 => i) := by intro x y h; omega
  have small := (hasCardinalLT_sum_iff A (Fin 1 × Fin n) κ amb.2.2.1.le).mpr
    ⟨ha,hasCardinalLT_of_finite _ _ amb.2.2.1.le⟩
  choose e f hf bij packf eq using fun j : ℕ =>
    homogeneous amb.2.2.2.1 hh small _ _ (ind 1 _ _ (mono l) (mono (g j)))
  refine ⟨k,hk,e,fun j => ⟨f j,hf j,packf j,fun a => eq j (.inl a)⟩,?_⟩
  rintro j hj ⟨a,h⟩
  apply bad (g ∘ j) (g.injective.comp hj)
  refine ⟨assemble τ (a ∘ r),fun i => ?_⟩
  let c := combine (assemble τ (((e (j i)).symm ∘ a) ∘ r)) (s l)
  have H := (elementary_apply _ (hf (j i)) c φ).mp (h i)
  have E : (fun x => f (j i) _ (c x)) =
      combine (assemble τ (a ∘ r)) (s (g (j i))) := by
    funext x
    cases x with
    | inr y => exact eq (j i) (.inr (0,y))
    | inl y =>
      exact (packf (j i) (τ y) (fun t => (e (j i)).symm (a (r ⟨y,t⟩)))).trans
        (congrArg (pack (τ y)) (funext fun t => (e (j i)).apply_symm_apply _))
  rw [E] at H
  exact H

def Invariant (A : Set (Point L M)) (X : Set (Fin m → M)) :=
  ∀ e : M ≃[L] M, Fixes A e → ∀ x ∈ X, e ∘ x ∈ X

lemma increase {a : Fin d → ℕ} {Δ : ∀ i, L.Formula (Fin m ⊕ Fin (a i))}
    {P : Set (Fin m → M)} (inv : Invariant A P) (i : Fin d) (b : Fin (a i) → M)
    {l h : ℕ} (hl : l ≤ k)
    (wide : Wide κ A {x : Fin m → M | (Δ i).Realize (Sum.elim x b)} l)
    (rank : divRankGE Δ k (P ∩ {x | (Δ i).Realize (Sum.elim x b)}) h) :
    divRankGE Δ k P (h+1) := by
  obtain ⟨s,fix,bad⟩ := wide
  have map (j : ℕ) (x : Fin m → M) :
      (Δ i).Realize (Sum.elim (s j ∘ x) (s j ∘ b)) ↔ (Δ i).Realize (Sum.elim x b) := by
    rw [show Sum.elim (s j ∘ x) (s j ∘ b) = (s j).toElementaryEmbedding ∘ Sum.elim x b by
      funext t; cases t <;> rfl]
    exact (s j).toElementaryEmbedding.map_formula _ _
  rw [divRankGE]
  refine ⟨i,fun j => s j ∘ b,?_,fun j => rank_map (s j) ?_ rank⟩
  · rintro j hj ⟨x,hx⟩
    apply bad (j ∘ Fin.castLE hl) (hj.comp (Fin.castLE_injective _))
    refine ⟨x,fun r => (map (j (Fin.castLE hl r)) _).mp ?_⟩
    simpa [Function.comp_def] using hx (Fin.castLE hl r)
  · exact fun x hx => ⟨inv _ (fix j) _ hx.1,(map j x).mpr hx.2⟩

def pre (r : Slots τ → Fin m) (X : Set (Tuple M τ)) :=
  {x : Fin m → M | assemble τ (x ∘ r) ∈ X}

lemma encodeTest (r : Slots τ → Fin m) (φ : Test τ σ) (b : Tuple M σ) :
    ∃ n, ∃ ψ : L.Formula (Fin m ⊕ Fin n), ∃ y : Fin n → M,
      pre r (locus φ b) = {x | ψ.Realize (Sum.elim x y)} := by
  classical
  let e := Fintype.equivFin (Slots σ)
  obtain ⟨a,ha⟩ := representatives σ b
  let g : Slots (Sum.elim τ σ) → Fin m ⊕ Fin _ := fun
    | ⟨.inl i,j⟩ => .inl (r ⟨i,j⟩)
    | ⟨.inr i,j⟩ => .inr (e ⟨i,j⟩)
  refine ⟨_,(pull φ).relabel g,a ∘ e.symm,?_⟩
  ext x
  symm
  apply pullRelabel φ g _ (combine (assemble τ (x ∘ r)) b)
  rintro (i|i)
  · rfl
  · change pack (σ i) (fun t => a (e.symm (e ⟨i,t⟩))) = b i
    simp only [Equiv.symm_apply_apply]
    exact congrFun ha i

abbrev args (A : Set (Point L M)) (a : Tuple M τ) : Tuple M (Imaginary.names A τ) :=
  combine a (params A)

lemma holds_region (φ : Over A τ) (a : Tuple M τ) :
    a ∈ region φ ↔ Holds _ φ (args A a) := by
  change Holds _ φ _ ↔ _
  apply iff_of_eq
  apply congrArg (Holds _ φ)
  funext j
  cases j <;> rfl

lemma finiteFix (r : Slots τ → Fin m) (φ : Over B τ) :
    ∃ C : Set (Point L M), C ⊆ B ∧ C.Finite ∧
      ∀ A, C ⊆ A → Invariant A (pre r (region φ)) := by
  classical
  obtain ⟨F,hF⟩ := support (M := M) φ
  let C := {b : B | Sum.inr b ∈ F}
  have hc : C.Finite := F.finite_toSet.preimage Sum.inr_injective.injOn
  refine ⟨Subtype.val '' C,fun _ ⟨b,_,e⟩ => e ▸ b.property,hc.image _,?_⟩
  rintro A ha e ⟨f,hf,H,fix⟩ x hx
  apply (holds_region _ _).mpr
  apply (hF _ _ ?_).mp ((elementary_apply _ hf _ φ).mp ((holds_region _ _).mp hx))
  rintro (i|i) hi
  · exact H (τ i) (fun j => x (r ⟨i,j⟩))
  · exact fix ⟨i.val,ha ⟨i,hi,rfl⟩⟩

/-- A finite projection of the real slots can preserve a particular witness.
Only slots supporting the base formula must remain distinct. -/
lemma projectWitness (φ : Over A τ) (a : Tuple M τ) (h : a ∈ region φ) :
    ∃ m, ∃ r : Slots τ → Fin m, (pre r (region φ)).Nonempty := by
  classical
  obtain ⟨F,hF⟩ := support (M := M) φ
  obtain ⟨y,rfl⟩ := representatives τ a
  let C := {j : α | Sum.inl j ∈ F}
  have hc : C.Finite := F.finite_toSet.preimage Sum.inl_injective.injOn
  let := hc.fintype
  let D := Σ j : C, Fin (width (τ j.val))
  let e := Fintype.equivFin (Option D)
  let r : Slots τ → Fin _ := fun j =>
    e (if h : j.1 ∈ C then some ⟨⟨j.1,h⟩,j.2⟩ else none)
  let v : Option D → M := fun j => j.elim (Classical.choice ‹Nonempty M›)
    (fun l => y ⟨l.1.val,l.2⟩)
  refine ⟨_,r,v ∘ e.symm,(holds_region _ _).mpr ((hF _ _ ?_).mp ((holds_region _ _).mp h))⟩
  rintro (i|i) hi
  · have hi' : i ∈ C := hi
    change pack (τ i) _ = pack (τ i) _
    apply congrArg (pack (τ i))
    funext l
    simp [r,hi',v]
  · rfl

/-- A finite dividing cover would increase the real dividing rank indefinitely. -/
lemma baseSafe (amb : IsAmbient T M κ) (hs : Stable T) (ha : HasCardinalLT A κ)
    (φ : Over A τ) (a : Tuple M τ) (h : a ∈ region φ) :
    ¬ Forks κ A (region φ) := by
  classical
  obtain ⟨m,r,hP⟩ := projectWitness φ a h
  obtain ⟨C,hc,_,inv⟩ := finiteFix r φ
  rintro ⟨d,n,σ,ψ,b,dv,cover⟩
  choose l pos wide using fun i => moves amb ha (dv i) r
  choose t Δ y eq using fun i => encodeTest r (ψ i) (b i)
  let K := Finset.univ.sup l + 1
  let P := pre r (region φ)
  let Q := fun i => pre r (locus (ψ i) (b i))
  have all (h : ℕ) : divRankGE Δ K P h := by
    induction h with
    | zero => rw [divRankGE]; exact hP
    | succ h ih =>
      obtain ⟨i,hi⟩ := divRank_disjunction Q (fun x hx => cover _ hx) ih
      have w : Wide κ A (Q i) (l i) := wide i
      have E : Q i = _ := eq i
      rw [E] at w hi
      exact increase (inv A hc) i (y i)
        (Nat.le_succ_of_le (Finset.le_sup (f := l) (Finset.mem_univ i))) w hi
  have : M ⊨ T := amb.2.1
  obtain ⟨j,bound⟩ := divRankBound.{u,v,w} amb.1 (stableSimple hs) Δ K (Nat.succ_pos _)
  exact bound M (DR.mono (all j) (subset_univ _) j le_rfl)

variable {p : Set (Over A τ)}

lemma limitsComplete {I : Type z} (U : Ultrafilter I) (a : I → Tuple M τ) (B : Set (Point L M)) :
    complete B τ {φ | ∀ᶠ i in U, a i ∈ region (A := B) φ} := by
  classical
  constructor
  · intro q fin sub
    let := fin.fintype
    have h : ∀ᶠ i in U, ∀ φ : q, a i ∈ region φ.val :=
      eventually_all.mpr fun φ => sub φ.property
    obtain ⟨i,hi⟩ := h.exists
    exact ⟨a i,fun φ hφ => hi ⟨φ,hφ⟩⟩
  · intro q sub con φ hφ
    by_contra hn
    have hneg : φ.neg ∈ q := sub (Ultrafilter.eventually_not.mpr hn)
    obtain ⟨x,hx⟩ := con {φ,φ.neg} (by simp) (insert_subset hφ (singleton_subset_iff.mpr hneg))
    exact hx (show φ.neg ∈ ({φ,φ.neg} : Set _) by simp)
      (hx (show φ ∈ ({φ,φ.neg} : Set _) by simp))

lemma represent (hp : complete A τ p) :
    ∃ U : Ultrafilter (Tuple M τ), ∀ φ, φ ∈ p ↔ region φ ∈ U := by
  classical
  choose x hx using fun F : Finset p =>
    hp.1 (Subtype.val '' (F : Set p)) (F.finite_toSet.image _) (by rintro _ ⟨a,_,rfl⟩; exact a.property)
  let U := Ultrafilter.of (atTop : Filter (Finset p))
  have sub : p ⊆ {φ | ∀ᶠ i in U, x i ∈ region (A := A) φ} := by
    intro φ hφ
    exact (eventual_mem (⟨φ,hφ⟩ : p)).mono fun i hi => hx i ⟨_,hi,rfl⟩
  have rev := hp.2 _ sub (limitsComplete U x A).1
  exact ⟨U.map x,fun _ => ⟨fun h => sub h,fun h => rev h⟩⟩

lemma weakenRegion (h : A ⊆ B) (φ : Over A τ) :
    ∃ ψ : Over B τ, region ψ = region φ := by
  let r : Ren (L := signature L) (Imaginary.names A τ) (Imaginary.names B τ) :=
    ⟨Sum.map id (Set.inclusion h),by intro j; cases j <;> rfl⟩
  refine ⟨reindex r φ,?_⟩
  ext a
  rw [holds_region,holds_region]
  exact reindex_holds r _ _ _ (by intro j; cases j <;> exact HEq.rfl)

structure Forbidden (κ : Cardinal.{w}) (A : Set (Point L M)) (τ : α → Kind L) where
  n : ℕ
  σ : Fin n → Kind L
  φ : Test τ σ
  b : Tuple M σ
  dv : Divides κ A φ b

theorem globalExtension (amb : IsAmbient T M κ) (hs : Stable T)
    {A : Set (Point L M)} (ha : HasCardinalLT A κ)
    {α : Type t} {τ : α → Kind L} {p : Set (Over A τ)} (hp : complete A τ p) :
    ∃ q : Global M τ, Extension κ p q := by
  classical
  let I := Finset p × Finset (Forbidden κ A τ)
  have step (i : I) : ∃ a : Tuple M τ, (∀ φ ∈ i.1, a ∈ region φ.val) ∧
      ∀ b ∈ i.2, a ∉ locus b.φ b.b := by
    let F := Subtype.val '' (i.1 : Set p)
    have fin : F.Finite := i.1.finite_toSet.image _
    obtain ⟨a,ha'⟩ := hp.1 F fin (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    obtain ⟨φ,hφ,_⟩ := finite_conj (M := expansion L M) (N := expansion L M) F fin
    have iff (x : Tuple M τ) : x ∈ region (A := A) (τ := τ) φ ↔ ∀ ψ ∈ i.1, x ∈ region ψ.val := by
      rw [holds_region,hφ]
      exact ⟨fun h ψ hψ => (holds_region _ _).mpr (h _ ⟨ψ,hψ,rfl⟩),
        by rintro h _ ⟨ψ,hψ,rfl⟩; exact (holds_region _ _).mp (h ψ hψ)⟩
    by_contra fail
    apply baseSafe amb hs ha φ a ((iff a).mpr fun ψ hψ => ha' ⟨ψ,hψ,rfl⟩)
    let e := Fintype.equivFin i.2
    let b := fun j => (e.symm j).val
    refine ⟨_,fun j => (b j).n,fun j => (b j).σ,fun j => (b j).φ,
      fun j => (b j).b,fun j => (b j).dv,?_⟩
    intro x hx
    by_contra hn
    apply fail
    refine ⟨x,(iff x).mp hx,fun c hc h => hn ⟨e ⟨c,hc⟩,?_⟩⟩
    exact (show ∀ t : i.2, t = ⟨c,hc⟩ → x ∈ locus t.val.φ t.val.b from by rintro _ rfl; exact h) _ (e.symm_apply_apply _)
  choose x hx using step
  let U := Ultrafilter.of (atTop : Filter I)
  refine ⟨_,limitsComplete U x univ,?_,?_⟩
  · intro φ h
    obtain ⟨ψ,e⟩ := weakenRegion (subset_univ A) φ
    refine ⟨ψ,?_,e.subset⟩
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (({⟨φ,h⟩},∅) : I)] with i hi
    rw [e]
    exact (hx i).1 _ (hi.1 (Finset.mem_singleton_self _))
  · rintro φ h ⟨d,m,σ,ψ,c,dv,cover⟩
    have neg : ∀ᶠ i in U, ∀ j, x i ∉ locus (ψ j) (c j) := by
      apply eventually_all.mpr
      intro j
      let b : Forbidden κ A τ := ⟨_,_,_,_,dv j⟩
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      filter_upwards [eventually_ge_atTop ((∅,{b}) : I)] with i hi
      exact (hx i).2 b (hi.2 (Finset.mem_singleton_self _))
    obtain ⟨i,h1,h2⟩ := (neg.and h).exists
    obtain ⟨j,hj⟩ := cover _ h2
    exact h1 j hj

lemma conjMem (hp : complete A τ p) {φ ψ : Over A τ} (h : φ ∈ p) (g : ψ ∈ p) :
    φ.conj ψ ∈ p := by
  obtain ⟨U,u⟩ := represent hp
  apply (u _).mpr
  filter_upwards [(u _).mp h,(u _).mp g] with a ha ga
  apply (holds_region _ _).mpr
  apply (holds_conj φ ψ _).mpr
  exact ⟨(holds_region _ _).mp ha,(holds_region _ _).mp ga⟩

/-- Pick a member of the type minimizing the rank for one real schema and one
inconsistency bound. Its finite parameter support suffices for this pair. -/
lemma finiteBase (amb : IsAmbient T M κ) (hs : Stable T) (hp : complete A τ p)
    (r : Slots τ ≃ Fin m) (ψ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ) :
    ∃ C : Set (Point L M), C ⊆ A ∧ C.Finite ∧ ∀ B, C ⊆ B →
      ∀ b : Fin n → M, ∀ φ ∈ p, pre r (region φ) ⊆ {x | ψ.Realize (Sum.elim x b)} →
      ¬ Wide κ B {x | ψ.Realize (Sum.elim x b)} (k+1) := by
  classical
  let Δ := fun _ : Fin 1 => ψ
  let fails := fun h => ∃ φ ∈ p, ¬ divRankGE Δ (k+1) (pre r (region φ)) h
  have ex : ∃ h, fails h := by
    have : M ⊨ T := amb.2.1
    obtain ⟨j,bound⟩ := divRankBound.{u,v,w} amb.1 (stableSimple hs) Δ (k+1) (Nat.succ_pos _)
    obtain ⟨U,u⟩ := represent hp
    exact ⟨j,.top,(u _).mpr (Eventually.of_forall fun _ h => h),
      fun h => bound M (DR.mono h (subset_univ _) _ le_rfl)⟩
  obtain ⟨θ,hθ,low⟩ := Nat.find_spec ex
  obtain ⟨C,sub,fin,fix⟩ := finiteFix r θ
  refine ⟨C,sub,fin,?_⟩
  intro B hB b φ hφ inc bad
  cases e : Nat.find ex with
  | zero =>
    rw [e,divRankGE] at low
    obtain ⟨a,ha⟩ := hp.1 {θ} (finite_singleton _) (singleton_subset_iff.mpr hθ)
    obtain ⟨x,rfl⟩ := representatives τ a
    apply low
    refine ⟨x ∘ r.symm,?_⟩
    change assemble τ _ ∈ region θ
    simpa [Function.comp_def] using (show assemble τ x ∈ region θ from ha (mem_singleton _))
  | succ h =>
    rw [e] at low
    have good : divRankGE Δ (k+1) (pre r (region (A := A) (τ := τ) (θ.conj φ))) h := by
      by_contra hn
      exact Nat.find_min ex (show h < Nat.find ex by omega) ⟨_,conjMem hp hθ hφ,hn⟩
    apply low
    apply increase (Δ := Δ) (fix _ hB) 0 b le_rfl bad
    apply DR.mono good _ h le_rfl
    intro x hx
    obtain ⟨h1,h2⟩ := (holds_conj _ _ _).mp ((holds_region _ _).mp hx)
    exact ⟨(holds_region _ _).mpr h1,inc ((holds_region _ _).mpr h2)⟩

theorem localCharacter (amb : IsAmbient T M κ) (hs : Stable T)
    {B : Set (Point L M)} (hb : HasCardinalLT B κ)
    {m : ℕ} {τ : Fin m → Kind L} {p : Set (Over B τ)} (hp : complete B τ p) :
    ∃ A : Set (Point L M), A ⊆ B ∧ #A ≤ lift.{w} (tau L) ∧
      ∀ {n : ℕ} {σ : Fin n → Kind L} (φ : Test τ σ) (b : Tuple M σ),
        Inside B b → Accepts p (locus φ b) → ¬ Divides κ A φ b := by
  classical
  let r := Fintype.equivFin (Slots τ)
  let X := (Σ n, L.Formula (Fin (Fintype.card (Slots τ)) ⊕ Fin n)) × ℕ
  choose C hc using fun s : X => finiteBase amb hs hp r s.1.2 s.2
  let A := ⋃ s, C s
  have sub : A ⊆ B := iUnion_subset fun i => (hc i).1
  refine ⟨A,sub,?_,?_⟩
  · have ht : ℵ₀ ≤ tau L := le_max_right _ _
    have hx : #X ≤ tau L := by
      unfold X
      rw [mk_prod,mk_nat,lift_aleph0,lift_uzero]
      exact (mul_le_mul' (templateCount L _) ht).trans (mul_eq_self ht).le
    have ht' : ℵ₀ ≤ lift.{w} (tau L) := by simpa using lift_le.{w}.mpr ht
    have hu := mk_iUnion_le_lift C
    rw [lift_id'.{max u v,w},lift_umax.{max u v,w}] at hu
    apply hu.trans
    refine (mul_le_mul' ?_ ?_).trans (mul_eq_self ht').le
    · simpa using lift_le.{w}.mpr hx
    · apply ciSup_le'
      intro s
      let := (hc s).2.1.fintype
      exact mk_le_aleph0.trans ht'
  · rintro n σ φ b _ ⟨θ,hθ,inc⟩ dv
    obtain ⟨k,hk,w⟩ := moves amb (hb.of_injective (Set.inclusion sub)
      (Set.inclusion_injective sub)) dv r
    obtain ⟨n',ψ,y,e⟩ := encodeTest r φ b
    change Wide κ A (pre r (locus φ b)) k at w
    rw [e] at w
    cases k with
    | zero => omega
    | succ k =>
      let i : X := (⟨n',ψ⟩,k)
      apply (hc i).2.2 A (subset_iUnion C i) y θ hθ _ w
      rw [← e]
      exact fun x h => inc h

variable {β : Type z} {ρ : β → Kind L}

def Tracks (c : Tuple M ρ) (P : Tuple M τ → Prop) :=
  ∀ U : Ultrafilter (Tuple M τ), ∃ a : Tuple M τ,
    (P a ↔ ∀ᶠ x in U, P x) ∧
    ∀ φ : Formula (signature L) (Sum.elim τ ρ),
      Holds _ φ (combine a c) ↔ ∀ᶠ x in U, Holds _ φ (combine x c)

/-- Compactness in ultrafilter form. An invariant decision preserved by the
chosen limits is a finite Boolean combination of tests on the given base. -/
lemma definable {c : Tuple M ρ} {P : Tuple M τ → Prop}
    (lim : Tracks c P)
    (inv : ∀ a b, Agree (combine a c) (combine b c) → (P a ↔ P b)) :
    ∃ φ : Formula (signature L) (Sum.elim τ ρ), ∀ a, Holds _ φ (combine a c) ↔ P a := by
  classical
  let D := Formula (signature L) (Sum.elim τ ρ)
  let H := fun (φ : D) a => Holds _ φ (combine a c)
  have localDef (a : Tuple M τ) (ha : P a) :
      ∃ φ, H φ a ∧ ∀ b, H φ b → P b := by
    by_contra h
    let S := {φ | H φ a}
    have step (s : Finset S) : ∃ b, ¬ P b ∧ ∀ φ ∈ s, H φ.val b := by
      obtain ⟨φ,e,_⟩ := finite_conj (M := expansion L M) (N := expansion L M)
        (Subtype.val '' (s : Set S)) (s.finite_toSet.image _)
      by_contra hn
      apply h
      refine ⟨φ,(e _).mpr ?_,fun b hb => Classical.byContradiction fun g =>
        hn ⟨b,g,fun ψ hψ => (e _).mp hb _ ⟨ψ,hψ,rfl⟩⟩⟩
      rintro _ ⟨ψ,_,rfl⟩
      exact ψ.property
    choose b hb using step
    obtain ⟨x,hx,eq⟩ := lim ((Ultrafilter.of atTop).map b)
    have pos (φ) (hφ : H φ a) : H φ x := (eq _).mpr
      ((eventual_mem (⟨φ,hφ⟩ : S)).mono fun i hi => (hb i).2 _ hi)
    have ag : Agree (combine a c) (combine x c) := by
      intro φ
      exact ⟨pos φ,fun g => Classical.byContradiction fun k => pos φ.neg k g⟩
    obtain ⟨i,hi⟩ := (show ∀ᶠ i in (Ultrafilter.of atTop : Ultrafilter (Finset S)),
      P (b i) from hx.mp ((inv a x ag).mp ha)).exists
    exact (hb i).1 hi
  let S := {φ : D | ∀ x, H φ x → P x}
  have cover : ∃ s : Finset S, ∀ x, P x → ∃ φ ∈ s, H φ.val x := by
    by_contra h
    push Not at h
    choose b hb using h
    obtain ⟨x,hx,e⟩ := lim ((Ultrafilter.of atTop).map b)
    obtain ⟨φ,hφ,sub⟩ := localDef x (hx.mpr (show ∀ᶠ i in
      (Ultrafilter.of atTop : Ultrafilter (Finset S)), P (b i) from
        Eventually.of_forall fun i => (hb i).1))
    have ev : ∀ᶠ i in (Ultrafilter.of atTop : Ultrafilter (Finset S)), H φ (b i) :=
      (e φ).mp hφ
    obtain ⟨i,h1,h2⟩ := (ev.and (eventual_mem (⟨φ,sub⟩ : S))).exists
    exact (hb i).2 _ h2 h1
  obtain ⟨s,hs⟩ := cover
  let f : S → D := fun φ => φ.val.neg
  obtain ⟨φ,e,_⟩ := finite_conj (M := expansion L M) (N := expansion L M)
    (f '' (s : Set S)) (s.finite_toSet.image _)
  refine ⟨φ.neg,fun a => ⟨fun h => ?_,fun h g => ?_⟩⟩
  · by_contra k
    apply h
    apply (e _).mpr
    rintro _ ⟨ψ,_,rfl⟩
    exact fun hψ => k (ψ.property a hψ)
  · obtain ⟨ψ,hψ,gψ⟩ := hs a h
    exact (e _).mp g _ ⟨ψ,hψ,rfl⟩ gψ

lemma trackReal (amb : IsAmbient T M κ) (ha : HasCardinalLT α κ) (hb : HasCardinalLT β κ)
    (c : Tuple M ρ) {P : Tuple M τ → Prop}
    {V : Type*} (hv : HasCardinalLT V κ) (y : V → M)
    (φ : L.Formula (Slots τ ⊕ V))
    (e : ∀ x : Slots τ → M, φ.Realize (Sum.elim x y) ↔ P (assemble τ x)) :
    Tracks c P := by
  classical
  intro U
  choose x hx using representatives (M := M) τ
  obtain ⟨z,hz⟩ := representatives ρ c
  let W := Slots τ ⊕ (Slots ρ ⊕ V)
  let v : W → Tuple M τ → M := Sum.elim (fun j a => x a j)
    (fun j _ => Sum.elim z y j)
  have hk := amb.2.2.1.le
  have hw : HasCardinalLT W κ := (hasCardinalLT_sum_iff _ _ _ hk).mpr
    ⟨smallSlots hk ha τ,(hasCardinalLT_sum_iff _ _ _ hk).mpr ⟨smallSlots hk hb ρ,hv⟩⟩
  obtain ⟨u,fix,H⟩ := limits amb.2.2.2.1 U v hw
  let a := assemble τ (u ∘ Sum.inl)
  refine ⟨a,?_,?_⟩
  · have h := H (φ.relabel (Sum.map id Sum.inr))
    simp only [Language.Formula.realize_relabel] at h
    have E : u ∘ Sum.map (id : Slots τ → _) (Sum.inr : V → Slots ρ ⊕ V) =
        Sum.elim (u ∘ Sum.inl) y := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact fix _ _ rfl
    rw [E,e] at h
    apply h.trans
    apply eventually_congr
    exact Eventually.of_forall fun b => by
      have E : (fun j => v j b) ∘ Sum.map (id : Slots τ → _) (Sum.inr : V → Slots ρ ⊕ V) = Sum.elim (x b) y := by funext j; cases j <;> rfl
      rw [E,e,hx]
  · intro ψ
    let r : Slots (Sum.elim τ ρ) → W
      | ⟨.inl j,l⟩ => .inl ⟨j,l⟩
      | ⟨.inr j,l⟩ => .inr (.inl ⟨j,l⟩)
    refine (pullRelabel ψ r u (combine a c) ?_).symm.trans
      ((H _).trans (eventually_congr (Eventually.of_forall fun b =>
        pullRelabel ψ r _ _ ?_)))
    · rintro (j|j)
      · rfl
      · exact (congrArg (pack (ρ j)) (funext fun l =>
          fix (.inr (.inl ⟨j,l⟩)) _ rfl)).trans (congrFun hz j)
    · rintro (j|j)
      · exact congrFun (hx b) j
      · exact congrFun hz j

lemma packFormula (φ : Formula (signature L) (Sum.elim τ ρ)) :
    ∃ n, ∃ j : Fin n → Slots ρ, ∃ ψ : L.Formula (Slots τ ⊕ Fin n),
    ∀ (x : Slots τ → M) (y : Slots ρ → M),
      ψ.Realize (Sum.elim x (y ∘ j)) ↔ Holds _ φ (combine (assemble τ x) (assemble ρ y)) := by
  let r : Slots (Sum.elim τ ρ) → Slots τ ⊕ Slots ρ
    | ⟨.inl i,l⟩ => .inl ⟨i,l⟩
    | ⟨.inr i,l⟩ => .inr ⟨i,l⟩
  obtain ⟨n,j,ψ,h⟩ := Relative.compress (M := M) ((pull φ).relabel r)
  exact ⟨n,j,ψ,fun x y => (h x y).trans (pullRelabel φ r _ _ (by rintro (i|i) <;> rfl))⟩

lemma finiteParams (amb : IsAmbient T M κ) (ha : HasCardinalLT α κ) (φ : Over A τ) :
    ∃ n, ∃ σ : Fin n → Kind L, ∃ b : Tuple M σ, ∃ ψ : Test τ σ,
      region φ = locus ψ b := by
  classical
  obtain ⟨F,hF⟩ := support (M := M) φ
  let C := {b : A | Sum.inr b ∈ F}
  have hc : C.Finite := F.finite_toSet.preimage Sum.inr_injective.injOn
  let := hc.fintype
  let e := Fintype.equivFin C
  let σ := fun j => (e.symm j).val.val.1
  let c : Tuple M σ := fun j => (e.symm j).val.val.2
  have hk := amb.2.2.1.le
  have hn := hasCardinalLT_of_finite (Fin (Fintype.card C)) κ hk
  obtain ⟨n,j,ψ,H⟩ := packFormula (M := M) (ρ := sorts A) (τ := τ) φ
  obtain ⟨y,hy⟩ := representatives _ (params A)
  have lim : Tracks c (fun a => a ∈ region φ) := by
    apply trackReal amb ha hn _ (hasCardinalLT_of_finite _ _ hk) (y ∘ j) ψ
    intro x
    rw [H,hy,holds_region]
    rfl
  obtain ⟨θ,hθ⟩ := definable lim (by
    intro a b h
    have hh : IsStronglyHomogeneous L M κ :=
      fun X g hg hx => amb.2.2.2.2 X (by simpa using hx) g hg
    obtain ⟨g,f,hf,_,_,eq⟩ := homogeneous amb.2.2.2.1 hh
      ((hasCardinalLT_sum_iff _ _ _ hk).mpr ⟨ha,hn⟩) _ _ h
    rw [holds_region,holds_region]
    apply (elementary_apply _ hf _ φ).trans
    apply hF
    rintro (i|i) hi
    · exact eq (.inl i)
    · have fix (j : C) : f j.val.val.1 j.val.val.2 = j.val.val.2 := by
        have t := eq (.inr (e j))
        change f (e.symm (e j)).val.val.1 (e.symm (e j)).val.val.2 =
          (e.symm (e j)).val.val.2 at t
        rwa [e.symm_apply_apply] at t
      exact fix ⟨i,hi⟩)
  exact ⟨_,σ,c,θ,Set.ext fun a => (hθ a).symm⟩

open FirstOrder.Language FirstOrder.Language.Structure in
/-- Define the global decision on representatives, compressing the object block
before applying the real stable definition theorem. -/
lemma traceReal (amb : IsAmbient T M κ) (hs : Stable T) (U : Ultrafilter (Tuple M τ))
    (φ : Test τ σ) :
    ∃ n, ∃ y : Fin n → M, ∃ ψ : L.Formula (Slots σ ⊕ Fin n),
      ∀ x : Slots σ → M, ψ.Realize (Sum.elim x y) ↔
        ∀ᶠ a in U, a ∈ locus φ (assemble σ x) := by
  classical
  have : M ⊨ T := amb.2.1
  let e := Fintype.equivFin (Slots σ)
  let r : Slots (Sum.elim τ σ) → Fin (Fintype.card (Slots σ)) ⊕ Slots τ
    | ⟨.inl i,l⟩ => .inr ⟨i,l⟩
    | ⟨.inr i,l⟩ => .inl (e ⟨i,l⟩)
  obtain ⟨m,j,θ,hθ⟩ := Relative.compress (M := M) ((pull φ).relabel r)
  choose z hz using representatives (M := M) τ
  let D : Set M := univ
  obtain ⟨p,hp⟩ := ultralimit_type L[[D]] U (fun a => z a ∘ j)
  obtain ⟨ψ,hψ⟩ := stableTypeDefinition amb.1 hs (Theory.ModelType.of T M) D
    (θ.relabel Sum.swap) p
  let f : L.Formula (Slots σ ⊕ D) := Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ e.symm)) (BoundedFormula.constantsVarsEquiv ψ)
  obtain ⟨k,l,χ,hχ⟩ := Relative.compress (M := M) f
  refine ⟨k,Subtype.val ∘ l,χ,fun x => (hχ x Subtype.val).trans ?_⟩
  let b : Fin _ → D := fun i => ⟨x (e.symm i),trivial⟩
  refine Iff.trans ?_ (((hψ b).trans (hp _)).trans ?_)
  · apply Iff.trans _ (paramRealize (B := D) ψ (Subtype.val ∘ b)).symm
    unfold f
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)) (funext fun i => by cases i <;> rfl))
  apply eventually_congr
  apply Eventually.of_forall
  intro a
  apply (Relative.mem (θ.relabel Sum.swap) b (a := z a ∘ j)).trans
  rw [Formula.realize_relabel,show Sum.elim (z a ∘ j) (Subtype.val ∘ b) ∘ Sum.swap =
    Sum.elim (x ∘ e.symm) (z a ∘ j) by funext i; cases i <;> rfl,hθ]
  apply pullRelabel _ _ _ (combine a (assemble σ x))
  rintro (i|i)
  · exact congrFun (hz a) i
  · change pack (σ i) (fun t => x (e.symm (e ⟨i,t⟩))) = _
    simp only [Equiv.symm_apply_apply]
    rfl

lemma tracked (amb : IsAmbient T M κ) (hs : Stable T) (U : Ultrafilter (Tuple M τ))
    (φ : Test τ σ) (hb : HasCardinalLT β κ) (c : Tuple M ρ) :
    Tracks c (fun b => ∀ᶠ a in U, a ∈ locus φ b) := by
  obtain ⟨k,y,ψ,e⟩ := traceReal amb hs U φ
  exact trackReal amb (hasCardinalLT_of_finite _ _ amb.2.2.1.le) hb c
    (hasCardinalLT_of_finite _ _ amb.2.2.1.le) y ψ e

def Based (A : Set (Point L M)) (b : Tuple M σ) (V : Ultrafilter (Tuple M σ)) :=
  (∀ᶠ x in V.toFilter, Inside A x) ∧
  ∀ ψ : Over A σ, b ∈ region ψ ↔ ∀ᶠ x in V.toFilter, x ∈ region ψ

abbrev grid (A : Set (Point L M)) (σ : Fin n → Kind L) (m : ℕ) :=
  Sum.elim (sorts A) (fun j : Fin m × Fin n => σ j.2)

def dataRow (A : Set (Point L M)) (s : ℕ → Tuple M σ) (x : Fin m → ℕ) :
    Tuple M (grid A σ m)
  | .inl a => a.val.2
  | .inr j => s (x j.1) j.2

def Uniform (A : Set (Point L M)) (s : ℕ → Tuple M σ) :=
  ∀ m (x y : Fin m → ℕ), StrictMono x → StrictMono y →
    Agree (dataRow A s x) (dataRow A s y)

def extra (c : Tuple M (grid A σ m)) (b : Tuple M σ) : Tuple M (grid A σ (m+1))
  | .inl a => c (.inl a)
  | .inr (j,l) => Fin.lastCases (b l) (fun i => c (.inr (i,l))) j

/-- Iterate the finitely satisfiable type of the parameter tuple. At each step
keep its limit decision as well as its type over the earlier entries. -/
lemma sequenceOf (amb : IsAmbient T M κ) (hs : Stable T) (ha : HasCardinalLT A κ)
    (U : Ultrafilter (Tuple M τ)) (φ : Test τ σ)
    {b : Tuple M σ} {V : Ultrafilter (Tuple M σ)} (hv : Based A b V) :
    ∃ s : ℕ → Tuple M σ, s 0 = b ∧ Uniform A s ∧
      ((∀ᶠ a in U.toFilter, a ∈ locus φ (s 1)) ↔ ∀ᶠ x in V.toFilter, ∀ᶠ a in U.toFilter, a ∈ locus φ x) := by
  classical
  let P := fun x => ∀ᶠ a in U.toFilter, a ∈ locus φ x
  let past := fun (i : ℕ) (f : ∀ j, j < i → Tuple M σ) =>
    combine (params A) (τ := sorts A) (ρ := fun j : Fin i × Fin n => σ j.2)
      (fun j => f j.1 j.1.isLt j.2)
  have hk := amb.2.2.1.le
  have step (i : ℕ) (f : ∀ j, j < i → Tuple M σ) :
      ∃ x : Tuple M σ, (i = 0 → x = b) ∧ (i ≠ 0 → (P x ↔ ∀ᶠ y in V.toFilter, P y)) ∧
        ∀ ψ : Formula (signature L) (Sum.elim σ (grid A σ i)),
        Holds _ ψ (combine x (past i f)) ↔ ∀ᶠ y in V.toFilter, Holds _ ψ (combine y (past i f)) := by
    by_cases hi : i = 0
    · subst i
      refine ⟨b,fun _ => rfl,fun h => (h rfl).elim,fun ψ => ?_⟩
      let r : Ren (L := signature L) (Sum.elim σ (grid A σ 0)) (Imaginary.names A σ) :=
        ⟨Sum.map id (Sum.elim id (fun j => Fin.elim0 j.1)),by
          rintro (i|a|⟨j,l⟩) <;> first | rfl | exact Fin.elim0 j⟩
      have E (x) : x ∈ region (A := A) (τ := σ) (reindex r ψ) ↔
          Holds _ ψ (combine x (past 0 f)) := by
        rw [holds_region]
        apply reindex_holds
        rintro (i|a|⟨j,l⟩) <;> first | rfl | exact Fin.elim0 j
      exact (E b).symm.trans ((hv.2 _).trans (eventually_congr (Eventually.of_forall E)))
    obtain ⟨x,hx,eq⟩ := tracked amb hs U φ
      ((hasCardinalLT_sum_iff _ _ _ hk).mpr ⟨ha,hasCardinalLT_of_finite _ _ hk⟩) (past i f) V
    exact ⟨x,fun h => (hi h).elim,fun _ => hx,eq⟩
  choose F hF using step
  let s := Nat.lt_wfRel.wf.fix (C := fun _ => Tuple M σ) F
  have eq (i : ℕ) : s i = F i (fun j _ => s j) := WellFounded.fix_eq _ _ _
  refine ⟨s,(eq 0).trans ((hF _ _).1 rfl),?_,by rw [eq 1]; exact (hF _ _).2.1 one_ne_zero⟩
  intro m
  induction m with
  | zero =>
    intro x y _ _ ψ
    rw [Subsingleton.elim x y]
  | succ m ih =>
    intro x y hx hy ψ
    let init := fun z : Fin (m+1) → ℕ => z ∘ Fin.castSucc
    have E (z : Fin (m+1) → ℕ) (hz : StrictMono z) :
        Holds _ ψ (dataRow A s z) ↔ ∀ᶠ b in V.toFilter, Holds _ ψ (extra (dataRow A s (init z)) b) := by
      let i := z (Fin.last m)
      let f := fun (j : ℕ) (_ : j < i) => s j
      let g : Fin m → Fin i := fun j => ⟨z j.castSucc,hz (Fin.castSucc_lt_last j)⟩
      let r : Ren (L := signature L) (grid A σ (m+1)) (Sum.elim σ (grid A σ i)) :=
        ⟨Sum.elim (Sum.inr ∘ Sum.inl) (fun j =>
          Fin.lastCases (.inl j.2) (fun l => .inr (.inr (g l,j.2))) j.1),by
          rintro (a|⟨j,l⟩)
          · rfl
          · cases j using Fin.lastCases <;> simp [grid] <;> rfl⟩
      have R (b : Tuple M σ) := reindex_holds r ψ (extra (dataRow A s (init z)) b)
        (combine b (past i f)) (by
          rintro (a|⟨j,l⟩)
          · rfl
          · cases j using Fin.lastCases <;> simp [r,extra] <;>
            (first | erw [Fin.lastCases_last] | erw [Fin.lastCases_castSucc]) <;>
            (first | erw [Fin.lastCases_last] | erw [Fin.lastCases_castSucc]) <;> rfl)
      have E : dataRow A s z = extra (dataRow A s (init z)) (s i) := by
        funext j
        rcases j with a|⟨j,l⟩
        · rfl
        · cases j using Fin.lastCases <;> simp [extra] <;>
            (first | erw [Fin.lastCases_last] | erw [Fin.lastCases_castSucc]) <;> rfl
      rw [E,← R,eq i]
      exact ((hF i f).2.2 _).trans (eventually_congr (Eventually.of_forall R))
    rw [E x hx,E y hy]
    apply eventually_congr
    filter_upwards [hv.1] with c hc
    let r : Ren (L := signature L) (grid A σ (m+1)) (grid A σ m) :=
      ⟨Sum.elim Sum.inl (fun j =>
        Fin.lastCases (.inl ⟨_,hc j.2⟩) (fun l => .inr (l,j.2)) j.1),by
        rintro (a|⟨j,l⟩)
        · rfl
        · cases j using Fin.lastCases <;> simp [grid] <;> rfl⟩
    have R (z : Fin m → ℕ) := reindex_holds r ψ (extra (dataRow A s z) c) (dataRow A s z)
      (by
        rintro (a|⟨j,l⟩)
        · rfl
        · cases j using Fin.lastCases <;> simp [r,extra] <;>
            (first | erw [Fin.lastCases_last] | erw [Fin.lastCases_castSucc]) <;>
            (first | erw [Fin.lastCases_last] | erw [Fin.lastCases_castSucc]) <;> rfl)
    exact (R _).symm.trans ((ih (init x) (init y) (hx.comp Fin.strictMono_castSucc)
      (hy.comp Fin.strictMono_castSucc) _).trans (R _))

lemma rankShatter (ψ : L.Formula (Fin m ⊕ Fin n)) (P : (Fin m → M) → Prop)
    (b : Fin k → Fin n → M)
    (h : ∀ D : Fin k → Prop, ∃ x, P x ∧ ∀ i, ψ.Realize (Sum.elim x (b i)) ↔ D i) :
    splitRankGE ψ P k := by
  induction k generalizing P with
  | zero =>
    rw [splitRankGE,Specs.JointFoundations.FND03.splitRankGE_value]
    obtain ⟨x,hx,_⟩ := h (fun _ => True)
    exact ⟨x,hx⟩
  | succ k ih =>
    rw [splitRankGE,Specs.JointFoundations.FND03.splitRankGE_value]
    refine ⟨b 0,ih _ (b ∘ Fin.succ) ?_,ih _ (b ∘ Fin.succ) ?_⟩
    · intro D
      obtain ⟨x,hx,e⟩ := h (Fin.cons True D)
      exact ⟨x,⟨hx,(e 0).mpr trivial⟩,fun i => by simpa using e i.succ⟩
    · intro D
      obtain ⟨x,hx,e⟩ := h (Fin.cons False D)
      exact ⟨x,⟨hx,fun g => (e 0).mp g⟩,fun i => by simpa using e i.succ⟩

/-- A long alternating pattern on an indiscernible sequence shatters a fixed
block by homogeneity. Its real pullback would exceed the split-rank bound. -/
lemma noAlternation (amb : IsAmbient T M κ) (hs : Stable T) (ha : HasCardinalLT A κ)
    (φ : Test τ σ) (s : ℕ → Tuple M σ) (h : Uniform A s) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → ℕ, Function.Injective j →
      ¬ ∃ a, ∀ i, a ∈ locus φ (s (2*j i)) ∧ a ∉ locus φ (s (2*j i+1)) := by
  classical
  have : M ⊨ T := amb.2.1
  let e := Fintype.equivFin (Slots σ)
  let r : Slots (Sum.elim τ σ) → Fin (Fintype.card (Slots σ)) ⊕ Slots τ
    | ⟨.inl i,l⟩ => .inr ⟨i,l⟩
    | ⟨.inr i,l⟩ => .inl (e ⟨i,l⟩)
  obtain ⟨m,g,ψ,H⟩ := Relative.compress (M := M) ((pull φ).relabel r)
  obtain ⟨k,hk⟩ := splitRankBound.{u,v,w} amb.1 hs (ψ.relabel Sum.swap)
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  rintro j hj ⟨a,ha'⟩
  let F := Finset.univ.image j
  have size : F.card = k+1 := by simp [F,Finset.card_image_of_injective _ hj]
  let z := F.orderEmbOfFin size
  have hz (i : Fin k) : ∃ l, j l = z i.castSucc :=
    (Finset.mem_image.mp (F.orderEmbOfFin_mem size i.castSucc)).imp fun _ h => h.2
  choose y hy using fun i : Fin k => representatives σ (s i)
  apply hk (Language.Theory.ModelType.of T M) (fun _ => True)
  change splitRankGE (ψ.relabel Sum.swap) (fun _ : Fin m → M => True) k
  apply rankShatter _ _ (fun i => y i ∘ e.symm)
  intro D
  let x := fun i : Fin k => 2 * z i.castSucc + if D i then 0 else 1
  have mx : StrictMono x := by
    intro i l hi
    have lt := z.strictMono (Fin.strictMono_castSucc hi)
    unfold x
    split_ifs <;> omega
  have hh : IsStronglyHomogeneous L M κ :=
    fun X g hg hx => amb.2.2.2.2 X (by simpa using hx) g hg
  have small := (hasCardinalLT_sum_iff A (Fin k × Fin n) κ amb.2.2.1.le).mpr
    ⟨ha,hasCardinalLT_of_finite _ _ amb.2.2.1.le⟩
  obtain ⟨g',f,hf,_,_,eq⟩ := homogeneous amb.2.2.2.1 hh small _ _
    (h k x Fin.val mx Fin.val_strictMono)
  let a' : Tuple M τ := fun i => f _ (a i)
  obtain ⟨u,hu⟩ := representatives τ a'
  refine ⟨u ∘ g,trivial,fun i => ?_⟩
  rw [Language.Formula.realize_relabel,show Sum.elim (u ∘ g) (y i ∘ e.symm) ∘ Sum.swap =
    Sum.elim (y i ∘ e.symm) (u ∘ g) by funext t; cases t <;> rfl,H]
  have E : (fun t => f _ (combine a (s (x i)) t)) = combine a' (s i) := by
    funext t
    cases t with
    | inl t => rfl
    | inr t => exact eq (.inr (i,t))
  apply (pullRelabel φ r _ (combine a' (s i)) ?_).trans
  · rw [← E,← elementary_apply _ hf _ φ]
    obtain ⟨l,hl⟩ := hz i
    by_cases d : D i
    · exact iff_of_true (by simpa [x,d,hl] using (show Holds _ φ (combine a (s (2*j l))) from (ha' l).1)) d
    · exact iff_of_false (by simpa [x,d,hl] using (show ¬ Holds _ φ (combine a (s (2*j l+1))) from (ha' l).2)) d
  · rintro (l|l)
    · exact congrFun hu l
    · change pack (σ l) (fun t => y i (e.symm (e ⟨l,t⟩))) = _
      simp only [Equiv.symm_apply_apply]
      exact congrFun (hy i) l

lemma pairDivides (amb : IsAmbient T M κ) (hs : Stable T) (ha : HasCardinalLT A κ)
    (φ : Test τ σ) (s : ℕ → Tuple M σ) (h : Uniform A s) :
    Forks κ A (locus φ (s 0) ∩ (locus φ (s 1))ᶜ) := by
  classical
  let e := Fintype.equivFin (Fin 2 × Fin n)
  let ρ := fun j => σ (e.symm j).2
  let t : ULift.{w} ℕ → Tuple M ρ :=
    fun i j => s (2*i.down + (e.symm j).1.val) (e.symm j).2
  let r (l : Fin 2) : Ren (L := signature L) (Sum.elim τ σ) (Sum.elim τ ρ) :=
    ⟨Sum.map id (fun j => e (l,j)),by
      rintro (i|i)
      · rfl
      · change σ (e.symm (e (l,i))).2 = σ i
        rw [e.symm_apply_apply]⟩
  let ψ := (reindex (r 0) φ).conj (reindex (r 1) φ).neg
  have E (a : Tuple M τ) (i : ULift.{w} ℕ) (l : Fin 2) :
      Holds _ (reindex (r l) φ) (combine a (t i)) ↔ a ∈ locus φ (s (2*i.down+l.val)) := by
    apply reindex_holds (r l) φ (combine a _) _
    rintro (j|j)
    · rfl
    · change HEq (s (2*i.down+(e.symm (e (l,j))).1.val) (e.symm (e (l,j))).2)
        (s (2*i.down+l.val) j)
      rw [e.symm_apply_apply]
  have eq (a : Tuple M τ) (i : ULift.{w} ℕ) :
      a ∈ locus ψ (t i) ↔ a ∈ locus φ (s (2*i.down)) ∧ a ∉ locus φ (s (2*i.down+1)) :=
    (holds_conj _ _ _).trans (and_congr (E a i 0) (not_congr (E a i 1)))
  refine ⟨1,fun _ => _,fun _ => ρ,fun _ => ψ,fun _ => t ⟨0⟩,fun _ => ?_,
    fun a ha => ⟨0,(eq a ⟨0⟩).mpr ha⟩⟩
  obtain ⟨k,pos,bad⟩ := noAlternation amb hs ha φ s h
  refine ⟨ULift.{w} ℕ,inferInstance,inferInstance,by simpa using amb.2.2.1,
    t,⟨0⟩,fun _ => Nat.zero_le _,rfl,?_,k,pos,?_⟩
  · intro m x y hx hy
    let g (x : Fin m → ULift.{w} ℕ) (i : Fin (2*m)) :=
      2 * (x ⟨i.val/2,by omega⟩).down + i.val%2
    have mono (x : Fin m → ULift.{w} ℕ) (hx : StrictMono x) : StrictMono (g x) := by
      intro i j hij
      unfold g
      by_cases lt : i.val/2 < j.val/2
      · have h' : (x ⟨i.val/2,by omega⟩).down < (x ⟨j.val/2,by omega⟩).down := hx lt
        omega
      · have eq : (⟨i.val/2,by omega⟩ : Fin m) = ⟨j.val/2,by omega⟩ := Fin.ext (by dsimp; omega)
        rw [eq]
        omega
    let f (i : Fin m) (l : Fin 2) : Fin (2*m) := ⟨2*i.val+l.val,by omega⟩
    let R : Ren (L := signature L) (grid A ρ m) (grid A σ (2*m)) :=
      ⟨Sum.map id (fun j => (f j.1 (e.symm j.2).1,(e.symm j.2).2)),by rintro (i|i) <;> rfl⟩
    have ok (x : Fin m → ULift.{w} ℕ) : R.OK (row A t x) (dataRow A s (g x)) := by
      rintro (a|⟨i,j⟩)
      · rfl
      · apply heq_of_eq
        change s (g x (f i (e.symm j).1)) (e.symm j).2 =
          s (2*(x i).down+(e.symm j).1.val) (e.symm j).2
        have E (l : Fin 2) : g x (f i l) = 2*(x i).down+l.val := by
          unfold g f
          dsimp
          rw [show (⟨(2*i.val+l.val)/2,by omega⟩ : Fin m) = i by apply Fin.ext; dsimp; omega]
          omega
        rw [E]
    exact reind (h _ _ _ (mono x hx) (mono y hy)) R (ok x) (ok y)
  · rintro j hj ⟨a,h⟩
    exact bad (ULift.down ∘ j) (ULift.down_injective.comp hj) ⟨a,fun i => (eq a _).mp (h i)⟩

variable {N : Sorted.Model.{max u v,max u v,z} (signature L)}
  {f : Sorted.Map N (expansion L M)}

lemma reflectTuple (hf : Elementary f) {V : Type*} {ρ : V → Kind L}
    (c : Assignment N ρ) (b : Tuple M σ)
    (φ : Formula (signature L) (Sum.elim σ ρ))
    (h : Holds _ φ (combine b (fun j => f _ (c j)))) :
    ∃ x : Tuple M σ, Inside (imageBase f) x ∧
      Holds _ φ (combine x (fun j => f _ (c j))) := by
  induction n generalizing V with
  | zero => exact ⟨b,fun j => Fin.elim0 j,h⟩
  | succ n ih =>
    let σ' := fun j : Fin n => σ j.succ
    let r : Ren (L := signature L) (Sum.elim σ ρ)
        (extend (Sum.elim σ' ρ) (σ 0)) :=
      ⟨Sum.elim (Fin.cases none (some ∘ Sum.inl)) (some ∘ Sum.inr),by
        rintro (j|j)
        · cases j using Fin.cases <;> simp [extend,σ'] <;> rfl
        · rfl⟩
    let ψ := abstractOne (σ 0) (reindex r φ)
    let d : Tuple M ρ := fun j => f _ (c j)
    have E (x : Tuple M σ) : Holds _ φ (combine x d) ↔
        Holds _ (reindex r φ) (push _ (combine (τ := σ') (fun j => x j.succ) d) (x 0)) := by
      symm
      apply reindex_holds
      rintro (j|j)
      · cases j using Fin.cases <;> simp [r] <;> rfl
      · rfl
    obtain ⟨x,hx,H⟩ := ih c (σ := σ') (fun j => b j.succ) ψ
      ((abstractOne_holds _ _ _).mpr ⟨b 0,(E b).mp h⟩)
    choose y hy using hx
    let u : Assignment N (Sum.elim σ' ρ) := fun
      | .inl j => y j
      | .inr j => c j
    have eq : (fun j => f _ (u j)) = combine x d := by
      funext j
      cases j with
      | inl j => exact hy j
      | inr j => rfl
    have em := elementary_apply _ hf u ψ
    rw [eq] at em
    obtain ⟨a,ha⟩ := (abstractOne_holds _ _ _).mp (em.mpr H)
    let t : Tuple M σ := Fin.cons (f _ a) x
    refine ⟨t,?_,(E t).mpr ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨a,rfl⟩
      | succ j => simpa [t] using (show Inside (imageBase f) x from fun l => ⟨_,hy l⟩) j
    · have he := (elementary_apply _ hf _ _).mp ha
      have e : (fun j => f _ (push N u (s := σ 0) a j)) =
          push (expansion L M) (combine (τ := σ') (fun j => t j.succ) d) (s := σ 0) (t 0) := by
        funext j
        rcases j with _|⟨j|j⟩
        · rfl
        · change f _ (y j) = t j.succ
          simpa [t] using hy j
        · rfl
      rw [← e]
      exact he

lemma existsBased (hf : Elementary f) (b : Tuple M σ) :
    ∃ V, Based (imageBase f) b V := by
  classical
  let A := imageBase f
  choose c hc using fun a : A => a.property
  have eq : (fun a : A => f _ (c a)) = params A := funext hc
  let S := tupleType A σ b
  have step (i : Finset S) : ∃ x : Tuple M σ, Inside A x ∧ ∀ ψ ∈ i, x ∈ region ψ.val := by
    obtain ⟨φ,H,_⟩ := finite_conj (M := expansion L M) (N := expansion L M)
      (Subtype.val '' (i : Set S)) (i.finite_toSet.image _)
    obtain ⟨x,hx,g⟩ := reflectTuple hf (ρ := sorts A) c b φ (by
      rw [eq]
      apply (H _).mpr
      rintro _ ⟨ψ,_,rfl⟩
      exact (holds_region _ _).mp ψ.property)
    rw [eq] at g
    exact ⟨x,hx,fun ψ hψ => (holds_region _ _).mpr ((H _).mp g _ ⟨ψ,hψ,rfl⟩)⟩
  choose x hx using step
  let V := (Ultrafilter.of atTop).map x
  have pos (ψ : Over A σ) (h : b ∈ region ψ) : ∀ᶠ a in V, a ∈ region ψ :=
    (eventual_mem (⟨ψ,h⟩ : S)).mono fun i hi => (hx i).2 _ hi
  refine ⟨V,show ∀ᶠ i in (Ultrafilter.of atTop : Ultrafilter (Finset S)), Inside A (x i)
    from Eventually.of_forall fun i => (hx i).1,fun ψ => ⟨pos ψ,fun h => ?_⟩⟩
  by_contra hn
  obtain ⟨a,h1,h2⟩ := (h.and (pos ψ.neg hn)).exists
  exact h2 h1

lemma locusRegion (φ : Test τ σ) (b : Tuple M σ) (h : Inside A b) :
    ∃ ψ : Over A τ, region ψ = locus φ b := by
  let r : Ren (L := signature L) (Sum.elim τ σ) (Imaginary.names A τ) :=
    ⟨Sum.map id (fun j => ⟨_,h j⟩),by rintro (i|i) <;> rfl⟩
  refine ⟨reindex r φ,Set.ext fun a => (holds_region _ _).trans ?_⟩
  exact reindex_holds r φ (combine a b) _ (by rintro (i|i) <;> rfl)

variable {q : Global M τ} {U : Ultrafilter (Tuple M τ)}

lemma accept_iff (u : ∀ θ, θ ∈ q ↔ region θ ∈ U) (φ : Test τ σ) (b : Tuple M σ) :
    Accepts q (locus φ b) ↔ ∀ᶠ a in U, a ∈ locus φ b := by
  obtain ⟨ψ,e⟩ := locusRegion φ b (A := univ) (fun _ => trivial)
  constructor
  · rintro ⟨χ,hχ,sub⟩
    exact mem_of_superset ((u _).mp hχ) sub
  · intro h
    exact ⟨ψ,(u _).mpr (e.symm ▸ (show locus φ b ∈ U from h)),e.subset⟩

lemma reflectPositive (amb : IsAmbient T M κ) (hs : Stable T) (ha : HasCardinalLT A κ)
    (hq : Extension κ p q) (u : ∀ θ, θ ∈ q ↔ region θ ∈ U)
    (φ : Test τ σ) {b : Tuple M σ} {V : Ultrafilter (Tuple M σ)} (hv : Based A b V)
    (h : ∀ᶠ a in U, a ∈ locus φ b) :
    ∀ᶠ x in V.toFilter, ∀ᶠ a in U.toFilter, a ∈ locus φ x := by
  obtain ⟨s,rfl,unif,e⟩ := sequenceOf amb hs ha U φ hv
  apply e.mp
  by_contra hn
  obtain ⟨θ,hθ,inc⟩ := (accept_iff u φ (s 0)).mpr h
  obtain ⟨ψ,hψ,neg⟩ := (accept_iff u φ.neg (s 1)).mpr (Ultrafilter.eventually_not.mpr hn)
  apply hq.2.2 _ (conjMem hq.1 hθ hψ)
  obtain ⟨d,m,ρ,χ,c,dv,cover⟩ := pairDivides amb hs ha φ s unif
  refine ⟨d,m,ρ,χ,c,dv,fun a h => cover a ?_⟩
  obtain ⟨h1,h2⟩ := (holds_conj _ _ _).mp ((holds_region _ _).mp h)
  exact ⟨inc ((holds_region _ _).mpr h1),neg ((holds_region _ _).mpr h2)⟩

/-- Consecutive entries with opposite decisions would yield a dividing
conjunction in the global type. Apply the positive case to both signs. -/
lemma reflectDecision (amb : IsAmbient T M κ) (hs : Stable T) (ha : HasCardinalLT A κ)
    (hq : Extension κ p q) (u : ∀ θ, θ ∈ q ↔ region θ ∈ U)
    (φ : Test τ σ) {b : Tuple M σ} {V : Ultrafilter (Tuple M σ)} (hv : Based A b V) :
    (∀ᶠ a in U, a ∈ locus φ b) ↔ ∀ᶠ x in V.toFilter, ∀ᶠ a in U.toFilter, a ∈ locus φ x := by
  refine ⟨reflectPositive amb hs ha hq u φ hv,fun g => ?_⟩
  by_contra hn
  have h := reflectPositive amb hs ha hq u φ.neg hv (Ultrafilter.eventually_not.mpr hn)
  obtain ⟨x,h1,h2⟩ := (g.and h).exists
  obtain ⟨a,h3,h4⟩ := (h1.and h2).exists
  exact h4 h3

lemma sameInside (hp : complete A τ p) (hq : Extension κ p q)
    (u : ∀ θ, θ ∈ q ↔ region θ ∈ U) (φ : Test τ σ) {b : Tuple M σ} (hb : Inside A b) :
    Accepts p (locus φ b) ↔ ∀ᶠ a in U, a ∈ locus φ b := by
  obtain ⟨ψ,e⟩ := locusRegion φ b hb
  have mem (θ : Over A τ) (hθ : θ ∈ p) : region θ ∈ U := by
    obtain ⟨χ,hχ,sub⟩ := hq.2.1 θ hθ
    exact mem_of_superset ((u _).mp hχ) sub
  constructor
  · rintro ⟨θ,hθ,sub⟩
    exact mem_of_superset (mem θ hθ) sub
  · intro h
    refine ⟨ψ,?_,e.subset⟩
    obtain ⟨W,hw⟩ := represent hp
    by_contra hn
    have hn' : ψ.neg ∈ p := (hw _).mpr (Ultrafilter.eventually_not.mpr (mt (hw _).mpr hn))
    obtain ⟨a,h1,h2⟩ := (h.and (show ∀ᶠ a in U, a ∈ region (A := A) (τ := τ) ψ.neg from
      mem _ hn')).exists
    exact h2 (e.symm.subset h1)

theorem modelStationarity (amb : IsAmbient T M κ) (hs : Stable T)
    {N : Sorted.Model.{max u v,max u v,z} (signature L)}
    (f : Sorted.Map N (expansion L M)) (hf : Elementary f) (hn : HasCardinalLT (Element N) κ)
    {α : Type t} {τ : α → Kind L} (hα : HasCardinalLT α κ)
    {p : Set (Over (imageBase f) τ)} (hp : complete (imageBase f) τ p) :
    (∃! q : Global M τ, Extension κ p q) ∧
    ∀ q : Global M τ, Extension κ p q → Definitions p q := by
  classical
  let A := imageBase f
  have ha : HasCardinalLT A κ := by
    let g : Element N → A := fun j => ⟨⟨_,f _ j.2⟩,j.2,rfl⟩
    apply hn.of_surjective g
    rintro ⟨⟨s,y⟩,x,h⟩
    change f s x = y at h
    exact ⟨⟨s,x⟩,Subtype.ext (congrArg (Sigma.mk s) h)⟩
  have decision {q : Global M τ} (hq : Extension κ p q)
      {n : ℕ} {σ : Fin n → Kind L} (φ : Test τ σ)
      {b : Tuple M σ} {V : Ultrafilter (Tuple M σ)} (hv : Based A b V) :
      Accepts q (locus φ b) ↔ ∀ᶠ x in V.toFilter, Accepts p (locus φ x) := by
    obtain ⟨U,u⟩ := represent hq.1
    exact (accept_iff u φ b).trans ((reflectDecision amb hs ha hq u φ hv).trans
      (eventually_congr (hv.1.mono fun _ hx => (sameInside hp hq u φ hx).symm)))
  constructor
  · obtain ⟨q,hq⟩ := globalExtension amb hs ha hp
    refine ⟨q,hq,fun q' hq' => ?_⟩
    obtain ⟨U,u⟩ := represent hq.1
    obtain ⟨W,w⟩ := represent hq'.1
    ext θ
    obtain ⟨n,σ,b,φ,e⟩ := finiteParams amb hα θ
    obtain ⟨V,hv⟩ := existsBased hf b
    rw [w,u,e]
    exact (accept_iff w φ b).symm.trans ((decision hq' φ hv).trans
      ((decision hq φ hv).symm.trans (accept_iff u φ b)))
  · intro q hq n σ φ
    obtain ⟨U,u⟩ := represent hq.1
    constructor
    · obtain ⟨ψ,hψ⟩ := definable (tracked amb hs U φ ha (params A)) (by
        intro b c ag
        obtain ⟨V,hv⟩ := existsBased hf b
        have hv' : Based A c V := by
          refine ⟨hv.1,fun θ => ?_⟩
          exact (holds_region _ _).trans ((ag θ).symm.trans
            ((holds_region _ _).symm.trans (hv.2 θ)))
        exact (reflectDecision amb hs ha hq u φ hv).trans
          (reflectDecision amb hs ha hq u φ hv').symm)
      exact ⟨ψ,fun b hb => (holds_region _ _).trans ((hψ b).trans
        (sameInside hp hq u φ hb).symm)⟩
    · intro ψ hψ b
      obtain ⟨V,hv⟩ := existsBased hf b
      exact (hv.2 ψ).trans ((eventually_congr (hv.1.mono fun x hx => hψ x hx)).trans
        (decision hq φ hv).symm)

end JointFoundations.FND03.Imaginary.Transfer
