import Mathlib.Basic.Finite.Sigma
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ProductsWithoutBinaryAbsorbers

/-! Projection of binary absorbing and central restrictions (BR02). -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe u v

/-- The same binary term absorbs the projection after restricting the coordinates in `K`. -/
theorem restrictedProjection_absorbsWith
    {I : Type v} [Finite I] {A : I → Type u} {n : Nat}
    (w : ∀ i, (Fin n → A i) → A i)
    (R : Set (∀ i, A i)) (K : Set I) (U : ∀ i, Set (A i)) (j : I)
    (t : Term (oneOperationSignature n) (Fin 2))
    (_hw : ∀ i, Tame.IsIdempotentOperation (w i))
    (hR : IsSubuniverse (Algebra.pi (fun i => oneOperationAlgebra (w i))) R)
    (honto : ∀ a : A j, ∃ r ∈ R, r j = a)
    (hne : (R ∩ K.pi U).Nonempty)
    (hclosed : ∀ i ∈ K, IsSubuniverse (oneOperationAlgebra (w i)) (U i))
    (habs : ∀ i ∈ K, AbsorbsWith (oneOperationAlgebra (w i)) (U i) t) :
    let P := (fun r : ∀ i, A i => r j) '' (R ∩ K.pi U)
    IsSubuniverse (oneOperationAlgebra (w j)) P ∧ P.Nonempty ∧
      AbsorbsWith (oneOperationAlgebra (w j)) P t := by
  classical
  let M (i : I) := oneOperationAlgebra (w i)
  dsimp only
  refine ⟨?_, hne.image _, by decide, ?_⟩
  · intro σ a ha
    change ∀ k, ∃ r ∈ R ∩ K.pi U, r j = a k at ha
    choose r hr heq using ha
    refine ⟨(Algebra.pi M).op σ r, ⟨hR σ r (fun k => (hr k).1), ?_⟩, ?_⟩
    · intro i hi
      exact hclosed i hi σ _ (fun k => (hr k).2 i hi)
    · change (M j).op σ (fun k => r k j) = (M j).op σ a
      rw [funext heq]
  · intro e a ha
    have hLift (k : Fin 2) : ∃ r ∈ R, r j = a k ∧ (k ≠ e → r ∈ K.pi U) := by
      by_cases hk : k = e
      · obtain ⟨r, hr, heq⟩ := honto (a k)
        exact ⟨r, hr, heq, fun h => (h hk).elim⟩
      · obtain ⟨r, hr, heq⟩ := ha k hk
        exact ⟨r, hr.1, heq, fun _ => hr.2⟩
    choose r hr heq hmem using hLift
    have heval (i : I) :
        (t.eval (Algebra.pi M) r) i = t.eval (M i) (fun k => r k i) :=
      (Hom.piProj M i).map_eval r t
    refine ⟨t.eval (Algebra.pi M) r, ⟨hR.eval_mem t r hr, ?_⟩, ?_⟩
    · intro i hi
      rw [heval i]
      exact (habs i hi).2 e _ (fun k hk => hmem k hk i hi)
    · change (t.eval (Algebra.pi M) r) j = t.eval (M j) a
      rw [heval j, funext heq]

private theorem oneException_apply {I : Type v} {B : I → Type u} {n : Nat}
    (p : Fin n) (x y : ∀ i, B i) (i : I) :
    (fun k => oneException p x y k i) = oneException p (x i) (y i) := by
  funext k
  by_cases hk : k = p <;> simp [oneException, hk]

/-- The arity bound also handles the product indexed by the empty type. -/
private theorem isSpecialWNU_pi {I : Type v} {B : I → Type u} {n : Nat}
    (v : ∀ i, (Fin n → B i) → B i)
    (hn : 2 ≤ n) (hv : ∀ i, IsSpecialWNU (v i)) :
    IsSpecialWNU (fun (a : Fin n → ∀ i, B i) i => v i (fun k => a k i)) := by
  refine ⟨⟨hn, ⟨Nat.lt_of_lt_of_le (by decide) hn, ?_⟩, ?_⟩, ?_⟩
  · intro x
    exact funext fun i => (hv i).1.2.1.2 (x i)
  · intro x y p q
    funext i
    simpa only [oneException_apply] using (hv i).1.2.2 (x i) (y i) p q
  · intro p x y
    funext i
    simpa only [oneException_apply] using (hv i).2 p (x i) (y i)

/-- The projection after central restrictions is a center. -/
theorem restrictedProjection_isCenter
    {I : Type v} [Finite I] {A : I → Type u} [∀ i, Finite (A i)] {n : Nat}
    (w : ∀ i, (Fin n → A i) → A i)
    (R : Set (∀ i, A i)) (K : Set I) (U : ∀ i, Set (A i)) (j : I)
    (hw : ∀ i, IsSpecialWNU (w i))
    (hR : IsSubuniverse (Algebra.pi (fun i => oneOperationAlgebra (w i))) R)
    (honto : ∀ a : A j, ∃ r ∈ R, r j = a)
    (hne : (R ∩ K.pi U).Nonempty)
    (hcenter : ∀ i ∈ K, IsOneOperationCenter (w i) (U i)) :
    IsOneOperationCenter (w j) ((fun r : ∀ i, A i => r j) '' (R ∩ K.pi U)) := by
  classical
  let M (i : I) := oneOperationAlgebra (w i)
  have witnesses (i : K) :=
    ((isOneOperationCenter_iff (w i) (U i)).mp (hcenter i i.property)).2
  choose B hfinite hnonempty v L hv hno hcompat hsub hrows using witnesses

  let fintypeB (i : K) : Fintype (B i) := @Fintype.ofFinite _ (hfinite i)
  let Slot := Σ i : K, Fin (Fintype.card (B i))
  let D := ∀ q : Slot, B q.1
  let vProduct (a : Fin n → D) : D := fun q => v q.1 (fun k => a k q)
  have : Finite Slot := inferInstanceAs (Finite (Σ i : K, Fin (Fintype.card (B i))))
  have : ∀ q : Slot, Nonempty (B q.1) := fun q => hnonempty q.1
  have : Finite D := by
    change Finite (∀ q : Slot, B q.1)
    infer_instance
  have : Nonempty D := ⟨fun q => Classical.choice (hnonempty q.1)⟩
  have hvProduct : IsSpecialWNU vProduct :=
    isSpecialWNU_pi (fun (q : Slot) => v q.1) (hw j).1.1 (fun q => hv q.1)
  have hnoProduct : HasNoProperBinaryAbsorber (oneOperationAlgebra vProduct) :=
    noProperBinaryAbsorberPi (fun (q : Slot) => oneOperationAlgebra (v q.1)) ()
      (fun q _ => (hv q.1).1.2.1.2) (fun q => hv q.1) (fun q => hno q.1)

  let G : Set (A j × D) :=
    {p | ∃ r ∈ R, r j = p.1 ∧ ∀ q : Slot, (r q.1.val, p.2 q) ∈ L q.1}
  have hG : IsCompatibleRelation (M j) (oneOperationAlgebra vProduct) G := by
    intro σ a ha
    change ∀ k, ∃ r ∈ R, r j = (a k).1 ∧
      ∀ q : Slot, (r q.1.val, (a k).2 q) ∈ L q.1 at ha
    choose r hr hproj hentry using ha
    refine ⟨(Algebra.pi M).op σ r, hR σ r hr, ?_, ?_⟩
    · change (M j).op σ (fun k => r k j) = (M j).op σ (fun k => (a k).1)
      rw [funext hproj]
    · intro q
      exact hcompat q.1 σ (fun k => (r k q.1.val, (a k).2 q)) (fun k => hentry k q)
  have hfull (r : ∀ i, A i) (hr : r ∈ R ∩ K.pi U) (b : D) : (r j, b) ∈ G := by
    refine ⟨r, hr.1, rfl, fun q => ?_⟩
    have hu := hr.2 q.1.val q.1.property
    rw [hrows q.1] at hu
    exact hu (b q)
  have hsG : IsSubdirect G := by
    apply (isSubdirect_iff G).mpr
    constructor
    · intro a
      obtain ⟨r, hr, hproj⟩ := honto a
      have hrow (i : K) : ∃ b, (r i, b) ∈ L i :=
        ((isSubdirect_iff (L i)).mp (hsub i)).1 (r i)
      choose b hb using hrow
      exact ⟨fun q => b q.1, r, hr, hproj, fun q => hb q.1⟩
    · intro b
      obtain ⟨r, hr⟩ := hne
      exact ⟨r j, hfull r hr b⟩

  have hP : (fun r : ∀ i, A i => r j) '' (R ∩ K.pi U) = fullRows G := by
    ext a
    constructor
    · rintro ⟨r, hr, rfl⟩ b
      exact hfull r hr b
    · intro ha
      let enumerate (i : K) : Fin (Fintype.card (B i)) ≃ B i :=
        (Fintype.equivFin (B i)).symm
      let bAll : D := fun q => enumerate q.1 q.2
      obtain ⟨r, hr, hproj, hentry⟩ := ha bAll
      refine ⟨r, ⟨hr, ?_⟩, hproj⟩
      intro i hi
      let q : K := ⟨i, hi⟩
      change r i ∈ U q
      rw [hrows q]
      intro b
      have hb := hentry ⟨q, (enumerate q).symm b⟩
      change (r i, enumerate q ((enumerate q).symm b)) ∈ L q at hb
      rwa [Equiv.apply_symm_apply] at hb
  rw [hP]
  exact isCenter_of_witness (w := ()) (N := oneOperationAlgebra vProduct)
    (fun _ => (hw j).1.2.1.2) (hw j) hvProduct hnoProduct hG hsG

end TopicsUA.CSP
