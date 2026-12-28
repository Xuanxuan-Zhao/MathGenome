import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DefinitionCodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v
namespace JointFoundations.FND03
open private template templateCount formulaCount from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_01

namespace SuperCount
open Imaginary Imaginary.RealComparison Imaginary.Transfer
variable {L : Language.{u,v}} {T : L.Theory} {M : Type (max u v)}
  [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v}}

private lemma formulaBound (C : Set (Point L M)) (hc : #C ≤ tau L) (k : ℕ) :
    #(L.Formula (Slots (Imaginary.names C (reals L (Fin k))))) ≤ tau L := by
  have ht : ℵ₀ ≤ tau L := le_max_right _ _
  apply formulaCount L _ _ (by simp)
  rw [lift_id]
  apply Order.lt_succ_iff.mp
  apply (hasCardinalLT_iff_cardinal_mk_lt _ _).mp
  apply smallSlots (ht.trans (Order.le_succ _))
  apply (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
  apply Order.lt_succ_of_le
  rw [mk_sum]
  simp only [lift_uzero, mk_fin, lift_natCast]
  exact add_le_of_le ht (natCast_lt_aleph0.le.trans ht) hc

private lemma globalBound (amb : IsAmbient T M κ) (hs : Stable T) (hk : tau L < κ)
    (A : Set M) (ha : A.Finite) (m : ℕ) :
    #{q : TypesOver L (Set.univ : Set M) m // ¬ TypeForksOver L κ A q} ≤ 2 ^ tau L := by
  classical
  let U := (Set.univ : Set M)
  let Q := {q : TypesOver L U m // ¬ TypeForksOver L κ A q}
  let C := Imaginary.closure (realBase L A)
  let I := Σ k : ℕ, L.Formula (Fin m ⊕ Fin k)
  let σ (i : I) := reals L (Fin i.1)
  have ht : ℵ₀ ≤ tau L := le_max_right _ _
  let := ha.to_subtype
  have hA := (lt_aleph0_of_finite A).trans_le ht
  have hc : #C ≤ tau L := by
    refine (Imaginary.bound _).trans ?_
    rw [lift_id]
    exact add_le_of_le ht (mk_range_le.trans hA.le) le_rfl
  have ex (q : Q) (i : I) : ∃ ψ : Over C (σ i), ∀ b : Tuple M (σ i),
      b ∈ region ψ ↔ instanceSentence i.2 (fun j => (⟨b j,Set.mem_univ _⟩ : U)) ∈ q.val := by
    obtain ⟨_,_,_,_,_,_,h⟩ := realDefinitionCodes amb hs (by simpa using hk)
      (hA.trans hk) q.val q.property i.2
    exact h
  choose ψ hψ using ex
  let F (q : Q) (i : I) := pull (ψ q i)
  have inj : Function.Injective F := by
    intro p q h
    apply Subtype.ext
    apply SetLike.ext
    intro s
    obtain ⟨χ,rfl⟩ := Formula.equivSentence.surjective s
    obtain ⟨k,φ,b,hb⟩ := template (A := U) χ
    rw [hb,hb]
    let i : I := ⟨k,φ⟩
    let a : Tuple M (σ i) := fun j => (b j).val
    refine (hψ p i a).symm.trans (Iff.trans ?_ (hψ q i a))
    rw [holds_region, holds_region]
    obtain ⟨x,hx⟩ := representatives _ (args C a)
    rw [← hx, ← pull_ok, ← pull_ok]
    exact iff_of_eq (congrArg (fun θ => θ.Realize x) (congrFun h i))
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_pi]
  refine (prod_le_prod _ (fun _ : I => tau L) (fun i => formulaBound C hc i.1)).trans ?_
  rw [prod_const', ← power_self_eq ht]
  exact power_le_power_left (aleph0_pos.trans_le ht).ne' (templateCount L m)

private lemma ambientBound (amb : IsAmbient T M κ) (hs : Superstable T) (hk : tau L < κ)
    (B : Set M) (hb : #B < κ) (m : ℕ) :
    #(TypesOver L B m) ≤ #B + 2 ^ tau L := by
  classical
  let A (s : Finset B) : Set M := Subtype.val '' (s : Set B)
  let Q (s : Finset B) := {q : TypesOver L (Set.univ : Set M) m //
    ¬ TypeForksOver L κ (A s) q}
  let f (x : Σ s, Q s) : TypesOver L B m := restrictParameters (Set.subset_univ B) x.2.val
  have onto : Function.Surjective f := by
    intro p
    obtain ⟨D,sub,fin,h⟩ := hs.2 M κ amb B hb m p
    obtain ⟨q,eq,nf⟩ := extend_nonforking (Set.subset_univ B) p h
    let s := (fin.preimage (Subtype.val_injective.injOn (s := (Subtype.val : B → M) ⁻¹' D))).toFinset
    have e : A s = D := by
      ext x
      simp [A,s]
      exact fun d => sub d
    refine ⟨⟨s,q,?_⟩,eq⟩
    rw [e]
    exact nf
  let K := #B + 2 ^ tau L
  have hi : ℵ₀ ≤ K := (show ℵ₀ ≤ tau L from le_max_right _ _).trans
    ((cantor _).le.trans le_add_self)
  have hf : #(Finset B) ≤ K :=
    (mk_le_of_surjective List.toFinset_surjective).trans
      ((mk_list_le_max B).trans (max_le hi le_self_add))
  refine (mk_le_of_surjective onto).trans ?_
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => K) (fun s =>
    (globalBound amb hs.1 hk (A s) (s.finite_toSet.image _) m).trans le_add_self)).trans ?_
  rw [sum_const']
  exact (mul_le_mul' hf le_rfl).trans (Cardinal.mul_eq_self hi).le

end SuperCount

theorem superstableTypeBound {L : Language.{u,v}} {T : L.Theory}
    (ht : CompleteWithInfiniteModel T) (hs : Superstable T)
    (M : Theory.ModelType.{u,v,max u v} T) (B : Set M) (n : ℕ) :
    #(TypesOver L B n) ≤ #B + 2 ^ tau L := by
  let κ := Order.succ (max #B (tau L))
  have hk : tau L < κ := Order.lt_succ_of_le (le_max_right _ _)
  have hi := (show ℵ₀ ≤ tau L from le_max_right _ _).trans_lt hk
  let s (p : TypesOver L B n) := Formula.equivSentence ⁻¹' p.toTheory
  have part (p) : IsPartialTypeOver L B (s p) := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  obtain ⟨P,SP,np,e,a,hr⟩ := realizeFamily L (fun _ => B) (fun _ => Fin n) s part
  obtain ⟨N,SN,nn,⟨g⟩,sat,hom⟩ := ambientExtension L P κ hi.le
  let d := g.comp e
  let C := d '' B
  have hc : #C < κ := mk_image_le.trans_lt (Order.lt_succ_of_le (le_max_left _ _))
  have amb : IsAmbient T N κ := ⟨ht,(d.theory_model_iff T).mp inferInstance,hi,sat,
    fun D hD f hf => hom D f hf (by simpa using hD)⟩
  let F (p : TypesOver L B n) := (namedTheory L C).typeOf (g ∘ a p)
  have inj : Function.Injective F := by
    intro p q h
    obtain ⟨f,hf,ha⟩ := transportTuple hi.le hom C (by simpa using hc) _ _ h
    let := constantsOn.structure (fun b : B => e b.val)
    have sub (σ) (hσ : σ ∈ p) : σ ∈ q := by
      obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
      let ψ : L.Formula (B ⊕ Fin n) := BoundedFormula.constantsVarsEquiv φ
      let x (r : TypesOver L B n) := Sum.elim (fun b : B => e b.val) (a r)
      have hp : ψ.Realize (x p) := BoundedFormula.realize_constantsVarsEquiv.mpr (hr p φ hσ)
      have he : (f.toElementaryEmbedding.comp g) ∘ x p = g ∘ x q := by
        funext j
        cases j with
        | inl b => exact hf ⟨d b.val,b.val,b.property,rfl⟩
        | inr j => exact ha j
      have hq := ((f.toElementaryEmbedding.comp g).map_formula ψ (x p)).mpr hp
      rw [he,g.map_formula] at hq
      obtain ⟨r,rh⟩ := extensionTupleType e B (a q)
      have u (θ) (hθ : θ ∈ q) : θ ∈ r := by
        obtain ⟨χ,rfl⟩ := Formula.equivSentence.surjective θ
        exact (rh χ).mpr (hr q χ hθ)
      exact (q.mem_or_not_mem _).resolve_right fun hn =>
        (r.not_mem_iff _).mp (u _ hn) ((rh φ).mpr (BoundedFormula.realize_constantsVarsEquiv.mp hq))
    exact SetLike.ext fun σ => ⟨sub σ,fun hq => (p.mem_or_not_mem σ).resolve_right fun hn =>
      (q.not_mem_iff σ).mp (sub _ hn) hq⟩
  exact (mk_le_of_injective inj).trans ((SuperCount.ambientBound amb hs hk C hc n).trans
    (add_le_add mk_image_le le_rfl))
end JointFoundations.FND03
