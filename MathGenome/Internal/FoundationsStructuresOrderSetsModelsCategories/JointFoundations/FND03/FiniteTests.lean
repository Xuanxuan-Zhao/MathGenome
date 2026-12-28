import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ramsey
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Arithmetic
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
open private finiteWitness from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
universe u v w
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {T : L.Theory} {m n : ℕ}
  (φ : L.Formula (Fin m ⊕ Fin n))

-- Move a finite pattern into the universe used by HasOrderProperty.
private theorem smallPattern (M : Theory.ModelType.{u,v,w} T) {k : ℕ}
    (a : Fin k → Fin m → M) (b : Fin k → Fin n → M) (h : OrderPattern φ a b) :
    ∃ (N : Theory.ModelType.{u,v,max u v} T)
      (x : Fin k → Fin m → N) (y : Fin k → Fin n → N), OrderPattern φ x y := by
  let I := (Fin k × Fin m) ⊕ (Fin k × Fin n)
  let f : I → M := Sum.elim (Function.uncurry a) (Function.uncurry b)
  let := constantsOn.structure f
  obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := L[[I]].completeTheory M) M
  let := (L.lhomWithConstants I).reduct N
  have : N ⊨ T := by
    apply ((L.lhomWithConstants I).onTheory_model _).mp
    apply N.is_model.mono
    rintro _ ⟨σ, hσ, rfl⟩
    exact ((L.lhomWithConstants I).realize_onSentence M σ).mpr
      (M.is_model.realize_of_mem σ hσ)
  let g (i : I) : N := L.con i
  refine ⟨Theory.ModelType.of T N, fun i p => g (.inl (i,p)), fun j q => g (.inr (j,q)), ?_⟩
  intro i j
  let r : Fin m ⊕ Fin n → I := Sum.elim (fun p => .inl (i,p)) (fun q => .inr (j,q))
  have eq := realize_iff_of_model_completeTheory M N (Formula.equivSentence (φ.relabel r))
  rw [Formula.realize_equivSentence, Formula.realize_equivSentence,
    Formula.realize_relabel, Formula.realize_relabel] at eq
  change φ.Realize (g ∘ r) ↔ φ.Realize (f ∘ r) at eq
  have e (X : Type _) (z : I → X) : z ∘ r =
      Sum.elim (fun p => z (.inl (i,p))) (fun q => z (.inr (j,q))) := by
    funext t
    cases t <;> rfl
  rw [e _ g] at eq
  have ef : f ∘ r = Sum.elim (a i) (b j) := by funext t; cases t <;> rfl
  rw [ef] at eq
  exact eq.trans (h i j)

private theorem finiteAgreement (M : Theory.ModelType.{u,v,w} T)
    (P : Set (Fin n → (Set.univ : Set M))) (hp : P ∈ localTypes φ Set.univ)
    (B : Finset (Fin n → (Set.univ : Set M))) :
    ∃ a : Fin m → M, ∀ b ∈ B,
      φ.Realize (Sum.elim a (fun i => (b i).val)) ↔ b ∈ P := by
  classical
  obtain ⟨p,rfl⟩ := hp
  let A : Set M := Set.univ
  let s := Formula.equivSentence ⁻¹' p.toTheory
  have hs : IsPartialTypeOver L A s := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  let q (b : Fin n → A) := localInstance φ b
  let d (b : Fin n → A) : s :=
    if h : Formula.equivSentence (q b) ∈ p then ⟨q b,h⟩ else
      ⟨(q b).not, by
        change Formula.equivSentence (q b).not ∈ p
        rw [Formula.equivSentence_not]
        exact (p.not_mem_iff _).mpr h⟩
  obtain ⟨a,ha⟩ := finiteWitness L[[A]] M s hs (B.image d)
  refine ⟨a, fun b hb => ?_⟩
  have hd := ha (d b) (Finset.mem_image_of_mem d hb)
  have he : (q b).Realize a ↔ φ.Realize (Sum.elim a (fun i => (b i).val)) := by
    change BoundedFormula.Realize _ a default ↔ _
    rw [← BoundedFormula.realize_constantsVarsEquiv]
    unfold q localInstance
    rw [Equiv.apply_symm_apply]
    change Formula.Realize _ _ ↔ _
    rw [Formula.realize_relabel]
    rw [iff_iff_eq]
    apply congrArg (fun x : Fin m ⊕ Fin n → M => φ.Realize x)
    funext t
    cases t <;> rfl
  rw [← he]
  change _ ↔ Formula.equivSentence (q b) ∈ p
  by_cases h : Formula.equivSentence (q b) ∈ p
  · simp only [d, dite_eq_left h] at hd
    exact iff_of_true hd h
  · simp only [d, dite_eq_right h, Formula.realize_not] at hd
    exact iff_of_false hd h

private theorem homogeneousPairs (R : ℕ → ℕ → Prop) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ p : Prop, ∀ i j, i < j → (R (f i) (f j) ↔ p) := by
  classical
  let c (s : Finset ℕ) (hs : s.card = 2) : Bool :=
    have h := Finset.card_pos.mp (show 0 < s.card by omega)
    decide (R (s.min' h) (s.max' h))
  obtain ⟨H,_,hi,b,hb⟩ := infiniteRamsey 2 (by decide) c
  let f := Nat.nth (fun i => i ∈ H)
  have hf : StrictMono f := Nat.nth_strictMono hi
  have mem (i) : f i ∈ H := Nat.nth_mem_of_infinite hi i
  refine ⟨f,hf,b = true,fun i j hij => ?_⟩
  have h := hf hij
  have eq := hb {f i, f j} (by simp [h.ne]) (by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> apply mem)
  simp only [c, Finset.min'_pair, Finset.max'_pair, min_eq_left h.le, max_eq_right h.le] at eq
  rw [← eq, decide_eq_true_eq]

private theorem matrixPattern {X Y : Type w} (R : X → Y → Prop) (P : Set Y)
    (agree : ∀ B : Finset Y, ∃ a, ∀ b ∈ B, R a b ↔ b ∈ P)
    (bad : ∀ S : Finset X, ∃ b ∈ P, ∃ c ∉ P, ∀ a ∈ S, R a b ↔ R a c)
    (k : ℕ) : ∃ x : Fin k → X, ∃ y : Fin k → Y, ∀ i j, R (x i) (y j) ↔ i < j := by
  classical
  choose b hb c hc same using bad
  choose a ha using agree
  let D := Finset X × Finset Y
  let cols (d : D) := insert (b d.1) (insert (c d.1) d.2)
  let step (d : D) : D := (insert (a (cols d)) d.1, cols d)
  let d : ℕ → D := Nat.rec (∅,∅) (fun _ => step)
  let x i := a (cols (d i))
  let y i := b (d i).1
  let z i := c (d i).1
  have rows : Monotone (fun i => (d i).1) :=
    monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _
  have columns : Monotone (fun i => (d i).2) :=
    monotone_nat_of_le_succ fun _ =>
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have upper (i j : ℕ) (h : i < j) : R (x i) (y j) ↔ R (x i) (z j) :=
    same _ _ (rows h (show x i ∈ (d (i+1)).1 from Finset.mem_insert_self _ _))
  have lower (i j : ℕ) (h : j ≤ i) : R (x i) (y j) ∧ ¬ R (x i) (z j) := by
    have sub : cols (d j) ⊆ cols (d i) := columns (Nat.succ_le_succ h)
    exact ⟨(ha _ _ (sub (Finset.mem_insert_self _ _))).mpr (hb _),
      fun hz => hc _ ((ha _ _ (sub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).mp hz)⟩
  obtain ⟨f,hf,p,hp⟩ := homogeneousPairs (fun i j => R (x i) (y j))
  by_cases h : p
  · refine ⟨fun i => x (f i), fun j => z (f j), fun i j => ?_⟩
    constructor
    · exact fun hr => lt_of_not_ge fun hij => (lower _ _ (hf.monotone hij)).2 hr
    · exact fun hij => (upper _ _ (hf hij)).mp ((hp _ _ hij).mpr h)
  · refine ⟨fun i => x (f (k - 1 - i.val)), fun j => y (f (k - j.val)), fun i j => ?_⟩
    constructor
    · intro hr
      by_contra hn
      exact h ((hp (k - 1 - i.val) (k - j.val) (by omega)).mp hr)
    · intro hij
      exact (lower _ _ (hf.monotone (show k - j.val ≤ k - 1 - i.val by omega))).1

theorem finiteTests (hφ : ¬ HasOrderProperty T φ)
    (M : Theory.ModelType.{u,v,w} T) (P : Set (Fin n → (Set.univ : Set M)))
    (hp : P ∈ localTypes φ Set.univ) :
    ∃ (S : Finset (Fin m → M)) (D : Finset (Finset (Fin m → M))),
      ∀ b, b ∈ P ↔ ∃ t ∈ D, ∀ a ∈ S,
        a ∈ t ↔ φ.Realize (Sum.elim a (fun i => (b i).val)) := by
  classical
  let R (a : Fin m → M) (b : Fin n → (Set.univ : Set M)) :=
    φ.Realize (Sum.elim a (fun i => (b i).val))
  by_contra hn
  apply hφ
  intro k
  have bad (S : Finset (Fin m → M)) :
      ∃ b ∈ P, ∃ c ∉ P, ∀ a ∈ S, R a b ↔ R a c := by
    by_contra h
    apply hn
    let D := S.powerset.filter fun t => ∃ b ∈ P, ∀ a ∈ S, a ∈ t ↔ R a b
    refine ⟨S,D,fun c => ⟨fun hc => ?_, ?_⟩⟩
    · let t := S.filter fun a => R a c
      have ht : ∀ a ∈ S, a ∈ t ↔ R a c := fun a ha => by simp [t,ha]
      exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        c,hc,ht⟩,ht⟩
    · rintro ⟨t,ht,he⟩
      obtain ⟨b,hb,hb'⟩ := (Finset.mem_filter.mp ht).2
      by_contra hc
      exact h ⟨b,hb,c,hc,fun a ha => (hb' a ha).symm.trans (he a ha)⟩
  obtain ⟨x,y,h⟩ := matrixPattern R P (finiteAgreement φ M P hp) bad k
  exact smallPattern φ M x (fun j i => (y j i).val) h

private theorem cardFiniteSets {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    {X : Type w} (h : #X ≤ κ) : #(Finset X) ≤ κ := by
  cases finite_or_infinite X with
  | inl hf => exact mk_le_aleph0.trans hκ
  | inr hi => rwa [mk_finset_of_infinite]

theorem card_localTypes_univ (hφ : ¬ HasOrderProperty T φ)
    (M : Theory.ModelType.{u,v,w} T) (κ : Cardinal.{w})
    (hκ : ℵ₀ ≤ κ) (hM : #M ≤ κ) :
    #(localTypes φ (Set.univ : Set M)) ≤ κ := by
  classical
  let Y := localTypes φ (Set.univ : Set M)
  choose S D hd using fun p : Y => finiteTests φ hφ M p.val p.property
  let X := Fin m → M
  have hx : #X ≤ κ := by
    simp only [X, mk_arrow, lift_uzero, mk_fin, lift_natCast]
    exact power_nat_le_max.trans (max_le hM hκ)
  have hs := cardFiniteSets hκ hx
  have bound : #(Finset X × Finset (Finset X)) ≤ κ := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hκ hs (cardFiniteSets hκ hs)
  refine le_trans (mk_le_of_injective (f := fun p : Y => (S p,D p)) ?_) bound
  intro p q he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  apply Subtype.ext
  ext b
  rw [hd p,hd q,h₁,h₂]

end JointFoundations.FND03
