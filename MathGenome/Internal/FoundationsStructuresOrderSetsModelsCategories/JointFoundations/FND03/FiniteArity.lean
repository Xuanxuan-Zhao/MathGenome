import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteArity

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w

namespace JointFoundations.FND03

private theorem tupleCover {L : Language.{u,v}} {N : Type (max u v w)}
    [L.Structure N] [Nonempty N] {K : Cardinal.{max u v w}} (hk : ℵ₀ ≤ K)
    (hs : IsSaturated L N (Order.succ K))
    (hh : IsStronglyHomogeneous L N (Order.succ K))
    (bound : ∀ B : Set N, #B ≤ K → #(TypesOver L B 1) ≤ K)
    (A : Set N) (ha : #A ≤ K) (n : ℕ) :
    ∃ (I : Type (max u v w)) (r : I → Fin n → N), #I ≤ K ∧
      ∀ a : Fin n → N, ∃ (i : I) (e : N ↪ₑ[L] N),
        (∀ x ∈ A, e x = x) ∧ ∀ j, e (a j) = r i j := by
  induction n with
  | zero =>
    refine ⟨PUnit, fun _ => Fin.elim0, by simpa using one_lt_aleph0.le.trans hk,
      fun _ => ⟨PUnit.unit, ElementaryEmbedding.refl L N, fun _ _ => rfl, fun j => Fin.elim0 j⟩⟩
  | succ n ih =>
    obtain ⟨I,r,hi,hr⟩ := ih
    let B (i : I) := A ∪ range (r i)
    have hb (i) : #(B i) ≤ K := by
      have h : #(range (r i)) ≤ K := by
        have t := mk_range_le_lift (f := r i)
        simp at t
        exact t.trans ((natCast_lt_aleph0 (n := n)).le.trans hk)
      exact (mk_union_le _ _).trans ((add_le_add ha h).trans (Cardinal.add_eq_self hk).le)
    have small (i) : lift.{max u v w} (#(B i)) < lift.{max u v w} (Order.succ K) :=
      lift_lt.mpr ((hb i).trans_lt (Order.lt_succ K))
    choose b h using fun i => hs.2 (B i) (small i)
    refine ⟨Σ i, TypesOver L (B i) 1, fun p => Fin.cons (b p.1 p.2 0) (r p.1), ?_, ?_⟩
    · rw [mk_sigma]
      refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hi ?_).trans (Cardinal.mul_eq_self hk).le)
      exact ciSup_le' fun i => bound _ (hb i)
    intro a
    obtain ⟨i,e,he,ht⟩ := hr (fun j => a j.succ)
    let x : Fin 1 → N := fun _ => e (a 0)
    let p := (namedTheory L (B i)).typeOf x
    obtain ⟨f,hf,hx⟩ := transportTuple hs.1 hh (B i) (small i) x (b i p) (h i p).symm
    refine ⟨⟨i,p⟩, f.toElementaryEmbedding.comp e, ?_, ?_⟩
    · intro y hy
      change f (e y) = y
      rw [he y hy]
      exact hf ⟨y, Or.inl hy⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using! hx 0
    | succ j =>
      simp only [Fin.cons_succ]
      change f (e (a j.succ)) = r i j
      rw [ht j]
      exact hf ⟨r i j, Or.inr ⟨j,rfl⟩⟩

theorem StabilityCardinal.finiteArity {L : Language.{u,v}} {T : L.Theory} {κ : Cardinal.{w}}
    (_hT : CompleteWithInfiniteModel T) (hκ : StabilityCardinal T κ)
    (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M)
    (ha : #A ≤ lift.{max u v} κ) (n : ℕ) :
    #(TypesOver L A n) ≤ lift.{max u v} κ := by
  let K := lift.{max u v} κ
  have hk : ℵ₀ ≤ K := by
    apply le_trans _ hκ.1
    simpa using lift_le.{w}.mpr (show ℵ₀ ≤ tau L from le_max_right _ _)
  let s (p : TypesOver L A n) := Formula.equivSentence ⁻¹' p.toTheory
  have hs (p) : IsPartialTypeOver L A (s p) := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  obtain ⟨P,SP,np,e,a,hr⟩ := realizeFamily L (fun _ => A) (fun _ => Fin n) s hs
  obtain ⟨N,SN,nn,⟨g⟩,sat,hom⟩ := ambientExtension L P (Order.succ K)
    (hk.trans (Order.lt_succ K).le)
  let d := g.comp e
  have hN : N ⊨ T := (d.theory_model_iff T).mp inferInstance
  let B := d '' A
  have hb : #B ≤ K := mk_image_le.trans ha
  obtain ⟨I,r,hi,hcover⟩ := tupleCover hk sat hom (hκ.2 (Theory.ModelType.of T N)) B hb n
  choose q hq using fun i => extensionTupleType d A (r i)
  suffices Function.Surjective q from (mk_le_of_surjective this).trans hi
  intro p
  obtain ⟨i,f,hf,ht⟩ := hcover (g ∘ a p)
  refine ⟨i, ?_⟩
  let := constantsOn.structure (fun b : A => e b.val)
  let := constantsOn.structure (fun b : A => d b.val)
  have sub (σ) (hσ : σ ∈ p) : σ ∈ q i := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    apply (hq i φ).mpr
    apply BoundedFormula.realize_constantsVarsEquiv.mp
    let ψ : L.Formula (A ⊕ Fin n) := BoundedFormula.constantsVarsEquiv φ
    let x := Sum.elim (fun b : A => e b.val) (a p)
    have hx : ψ.Realize x := BoundedFormula.realize_constantsVarsEquiv.mpr (hr p φ hσ)
    have he : (f.comp g) ∘ x = Sum.elim (fun b : A => d b.val) (r i) := by
      funext j
      cases j with
      | inl b => exact hf (d b.val) ⟨b.val,b.property,rfl⟩
      | inr j => exact ht j
    have h := ((f.comp g).map_formula ψ x).mpr hx
    rw [he] at h
    exact h
  refine SetLike.ext fun σ => ⟨?_, sub σ⟩
  intro h
  exact (p.mem_or_not_mem σ).resolve_right fun hn =>
    ((q i).not_mem_iff σ).mp (sub _ hn) h

end JointFoundations.FND03
