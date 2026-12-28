import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteArity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.OrderTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory}

private theorem templates (L : Language.{u,v}) (m : ℕ) :
    #(Σ n : ℕ, L.Formula (Fin m ⊕ Fin n)) ≤ tau L := by
  have ht : ℵ₀ ≤ tau L := le_max_right _ _
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => tau L) ?_).trans ?_
  · intro n
    refine (mk_le_of_injective (f := fun φ : L.Formula (Fin m ⊕ Fin n) =>
      (⟨0,φ⟩ : Σ k, L.BoundedFormula (Fin m ⊕ Fin n) k))
      (by intro x y h; simpa using h)).trans (BoundedFormula.card_le.trans ?_)
    rw [lift_uzero]
    refine max_le ht (add_le_of_le ht ?_ (le_max_left _ _))
    exact (lift_le.mpr mk_le_aleph0).trans (by simpa using ht)
  · rw [sum_const, mk_nat, lift_aleph0, lift_uzero, aleph0_mul_eq ht]

private theorem agree {N : Type w} [L.Structure N] {A B : Type w} [Nonempty B]
    (f : A → B) (d : B → N) {m : ℕ} (x y : Fin m → N)
    (h : ∀ {n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → B),
      φ.Realize (Sum.elim x (d ∘ b)) ↔ φ.Realize (Sum.elim y (d ∘ b)))
    (ψ : L.Formula (A ⊕ Fin m)) :
    ψ.Realize (Sum.elim (d ∘ f) x) ↔ ψ.Realize (Sum.elim (d ∘ f) y) := by
  classical
  let e := Fintype.equivFin ψ.freeVarFinset
  let r (i : ψ.freeVarFinset) := Sum.elim (fun _ => Sum.inr (e i)) Sum.inl i.val
  let b := Sum.elim f (fun _ => Classical.arbitrary B) ∘ Subtype.val ∘ e.symm
  have E (z : Fin m → N) : Formula.Realize (ψ.restrictFreeVar r) (Sum.elim z (d ∘ b)) ↔
      ψ.Realize (Sum.elim (d ∘ f) z) := by
    apply BoundedFormula.realize_restrictFreeVar
    intro i
    simp only [r,b]
    cases hi : i.val <;> simp [hi]
  exact (E x).symm.trans ((h _ b).trans (E y))

private theorem localMem {S N : Type w} [L.Structure S] [Nonempty S]
    [L.Structure N] [Nonempty N] (d : S ↪ₑ[L] N) {m n : ℕ} (a : Fin m → N)
    (φ : L.Formula (Fin m ⊕ Fin n)) :
    {b : Fin n → (Set.univ : Set S) |
      φ.Realize (Sum.elim a (fun i => d (b i).val))} ∈ localTypes φ Set.univ := by
  obtain ⟨p,hp⟩ := extensionTupleType d Set.univ a
  refine ⟨p, ?_⟩
  let := constantsOn.structure (fun b : (Set.univ : Set S) => d b.val)
  ext b
  change Formula.equivSentence (localInstance φ b) ∈ p ↔ _
  rw [hp]
  unfold localInstance Formula.Realize
  rw [← BoundedFormula.realize_constantsVarsEquiv, Equiv.apply_symm_apply]
  apply Formula.realize_relabel.trans
  have he : Sum.elim (fun c : (Set.univ : Set S) => (L.con c : N)) a ∘
      Sum.elim (Sum.inr : Fin m → (Set.univ : Set S) ⊕ Fin m) (Sum.inl ∘ b) =
      Sum.elim a (fun k => d (b k).val) := by funext k; cases k <;> rfl
  rw [he]
  rfl

theorem card_typesOver_of_noOrder
    (h : ∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty T φ)
    (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M)
    (κ : Cardinal.{max u v w}) (ht : lift.{w} (tau L) ≤ κ) (ha : #A ≤ κ)
    (m : ℕ) : #(TypesOver L A m) ≤ κ ^ lift.{w} (tau L) := by
  classical
  unfold tau at ht
  rw [lift_max, lift_aleph0, max_le_iff] at ht
  obtain ⟨S,hA,hS⟩ := downwardBound (L := L) A
  have small : #S ≤ κ := by
    rw [lift_id'.{max u v,w}, lift_id'.{max u v,w}, lift_umax.{max u v,w}] at hS
    exact hS.trans (max_le (max_le ht.1 ha) ht.2)
  have inst : S ⊨ T := (S.subtype.theory_model_iff T).mpr M.is_model
  let I := Σ n : ℕ, L.Formula (Fin m ⊕ Fin n)
  let Y (i : I) := localTypes i.2 (Set.univ : Set S)
  have bound : #(∀ i, Y i) ≤ κ ^ lift.{w} (tau L) := by
    rw [mk_pi]
    refine (prod_le_prod (fun i : I => #(Y i)) (fun _ => κ) (fun i =>
      card_localTypes_univ i.2 (h i.2) (Theory.ModelType.of T S) κ ht.2 small)).trans ?_
    rw [prod_const, lift_id'.{max u v,w}, lift_umax.{max u v,w}]
    exact power_le_power_left (aleph0_pos.trans_le ht.2).ne'
      (lift_le.{w}.mpr (templates L m))
  let s (p : TypesOver L A m) := Formula.equivSentence ⁻¹' p.toTheory
  have hs (p) : IsPartialTypeOver L A (s p) := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  obtain ⟨N,SN,nn,e,a,hr⟩ := realizeFamily L (fun _ => A) (fun _ => Fin m) s hs
  let d := e.comp S.subtype
  let code (p : TypesOver L A m) (i : I) : Y i := ⟨_, localMem d (a p) i.2⟩
  refine (mk_le_of_injective (f := code) ?_).trans bound
  intro p q eq
  have test {n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → S) :
      φ.Realize (Sum.elim (a p) (d ∘ b)) ↔ φ.Realize (Sum.elim (a q) (d ∘ b)) := by
    have he := congrArg Subtype.val (congrFun eq ⟨n,φ⟩)
    exact Set.ext_iff.mp he (fun j => ⟨b j,trivial⟩)
  let := constantsOn.structure (fun b : A => e b.val)
  have sub (σ) (hσ : σ ∈ p) : σ ∈ q := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    have hp := hr p φ hσ
    have hq : φ.Realize (a q) := by
      apply BoundedFormula.realize_constantsVarsEquiv.mp
      exact (agree (B := ↥S) (Set.inclusion hA) d (a p) (a q) test
        (BoundedFormula.constantsVarsEquiv φ)).mp
          (BoundedFormula.realize_constantsVarsEquiv.mpr hp)
    refine (q.mem_or_not_mem _).resolve_right fun hn => ?_
    rw [← Formula.equivSentence_not] at hn
    exact Formula.realize_not.mp (hr q φ.not hn) hq
  refine SetLike.ext fun σ => ⟨sub σ, ?_⟩
  intro hσ
  exact (p.mem_or_not_mem σ).resolve_right fun hn =>
    (q.not_mem_iff σ).mp (sub _ hn) hσ

theorem stable_iff_noOrder (hT : CompleteWithInfiniteModel T) :
    Stable T ↔ ∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty T φ := by
  have ht : ℵ₀ ≤ tau L := le_max_right _ _
  constructor
  · rintro ⟨κ,hκ⟩ m n φ hop
    have hk : ℵ₀ ≤ κ := ht.trans (by simpa using hκ.1)
    obtain ⟨M,A,ha,_,hlt⟩ := manyOrderTypes hop κ hk
    exact hlt.not_ge (StabilityCardinal.finiteArity hT hκ M A ha m)
  · intro h
    have hk := (cantor (tau L)).le
    refine ⟨2 ^ tau L, by simpa using hk, ?_⟩
    intro M A ha
    simp only [lift_id] at ha ⊢
    have b := card_typesOver_of_noOrder.{u,v,0} h M A (2 ^ tau L) (by simpa using hk) ha 1
    rwa [lift_uzero, ← power_mul, mul_eq_self ht] at b

end JointFoundations.FND03
