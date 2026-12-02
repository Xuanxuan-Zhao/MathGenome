import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Set.Finite.Lemmas
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Restrictions.CentralObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterAbsorption
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterDiagonal

namespace TopicsUA.CSP

open UniversalAlgebra

universe i u

/-- A relation is essential for a family of restrictions if it misses the
restricted product but meets the product after removing any one restriction. -/
def IsEssentialFor {I : Type i} {A : I → Type u}
    (R : Set (∀ j, A j)) (C : ∀ j, Set (A j)) : Prop :=
  (∀ a ∈ R, ¬ ∀ j, a j ∈ C j) ∧
    ∀ j, ∃ a ∈ R, ∀ l, l ≠ j → a l ∈ C l

private structure EndEssential {A D B : Type u} {l : Nat}
    (R : Set (A × (Fin l → D) × B)) (C : Set A) (U : Set D) (V : Set B) : Prop where
  misses : ∀ a d b, (a, d, b) ∈ R → a ∈ C → (∀ j, d j ∈ U) → b ∉ V
  left : ∃ a d b, (a, d, b) ∈ R ∧ (∀ j, d j ∈ U) ∧ b ∈ V
  middle : ∀ j : Fin l, ∃ a d b, (a, d, b) ∈ R ∧ a ∈ C ∧
    (∀ k, k ≠ j → d k ∈ U) ∧ b ∈ V
  right : ∃ a d b, (a, d, b) ∈ R ∧ a ∈ C ∧ (∀ j, d j ∈ U)

private abbrev endProduct {n l : Nat} {A D B : Type u}
    (w : (Fin n → A) → A) (v : (Fin n → D) → D) (z : (Fin n → B) → B) :
    Algebra (oneOperationSignature n) (A × (Fin l → D) × B) :=
  (oneOperationAlgebra w).prod
    ((Algebra.pi fun _ : Fin l => oneOperationAlgebra v).prod (oneOperationAlgebra z))

private theorem leftFiber_closed {n : Nat} {B : Type u} {z : (Fin n → B) → B}
    (hz : ∀ b, z (fun _ => b) = b) {Q : Set (B × B)}
    (hQ : IsSubuniverse ((oneOperationAlgebra z).prod (oneOperationAlgebra z)) Q) (b : B) :
    IsSubuniverse (oneOperationAlgebra z) {a | (a, b) ∈ Q} := by
  intro σ x hx
  have h := hQ σ (fun j => (x j, b)) hx
  change (z x, z (fun _ => b)) ∈ Q at h
  rw [hz] at h
  exact h

private theorem rightFiber_closed {n : Nat} {B : Type u} {z : (Fin n → B) → B}
    (hz : ∀ b, z (fun _ => b) = b) {Q : Set (B × B)}
    (hQ : IsSubuniverse ((oneOperationAlgebra z).prod (oneOperationAlgebra z)) Q) (a : B) :
    IsSubuniverse (oneOperationAlgebra z) {b | (a, b) ∈ Q} := by
  intro σ x hx
  have h := hQ σ (fun j => (a, x j)) hx
  change (z (fun _ => a), z x) ∈ Q at h
  rw [hz] at h
  exact h

/-- Joining two copies along a generated square doubles the middle coordinates. -/
private theorem double_endEssential {n l : Nat} {A D B : Type u}
    [Finite A] [Finite D] [Finite B]
    {w : (Fin n → A) → A} {v : (Fin n → D) → D} {z : (Fin n → B) → B}
    {C : Set A} {U : Set D} {V : Set B} (hV : IsOneOperationCenter z V) (hne : V.Nonempty)
    {R : Set (A × (Fin l → D) × B)} (hR : IsSubuniverse (endProduct w v z) R)
    (hE : EndEssential R C U V) :
    ∃ Q : Set (A × (Fin (l + l) → D) × A),
      IsSubuniverse (endProduct w v w) Q ∧ EndEssential Q C U C := by
  classical
  let M := oneOperationAlgebra z
  have hz (b : B) : z (fun _ => b) = b := hV.1 () b
  -- Restrict to a smallest compatible essential subrelation.
  let admissible : Set (Set (A × (Fin l → D) × B)) :=
    {T | T ⊆ R ∧ IsSubuniverse (endProduct w v z) T ∧ EndEssential T C U V}
  obtain ⟨T, hT, hmin⟩ := Set.exists_min_image admissible Set.ncard (Set.toFinite _)
    ⟨R, Set.Subset.rfl, hR, hE⟩
  obtain ⟨hTR, hTclosed, hTE⟩ := hT
  let E : Set B := {b | ∃ a d, (a, d, b) ∈ T ∧ a ∈ C ∧ (∀ j, d j ∈ U)}
  let G (b : B) := generatedSubuniverse M (insert b V)
  have last_mem_generated {e : B} (he : e ∈ E) {a : A} {d : Fin l → D} {b : B}
      (ht : (a, d, b) ∈ T) : b ∈ G e := by
    have hgen := generatedSubuniverse_isSubuniverse M (insert e V)
    have hVgen : V ⊆ G e := fun _ hb =>
      subset_generatedSubuniverse M _ (Set.mem_insert_of_mem _ hb)
    have hegen : e ∈ G e := subset_generatedSubuniverse M _ (Set.mem_insert _ _)
    -- Each omission witness can survive the restriction to the generated last entries.
    let T' : Set (A × (Fin l → D) × B) := {p ∈ T | p.2.2 ∈ G e}
    have hsub : T' ⊆ T := fun _ hp => hp.1
    have hT' : T' ∈ admissible := by
      refine ⟨hsub.trans hTR, ?_, ?_⟩
      · intro σ x hx
        exact ⟨hTclosed σ x (fun j => (hx j).1),
          hgen σ (fun j => (x j).2.2) (fun j => (hx j).2)⟩
      · refine ⟨fun a d b hp => hTE.misses a d b hp.1, ?_, ?_, ?_⟩
        · obtain ⟨a, d, b, hp, hd, hb⟩ := hTE.left
          exact ⟨a, d, b, ⟨hp, hVgen hb⟩, hd, hb⟩
        · intro j
          obtain ⟨a, d, b, hp, ha, hd, hb⟩ := hTE.middle j
          exact ⟨a, d, b, ⟨hp, hVgen hb⟩, ha, hd, hb⟩
        · obtain ⟨a, d, hp, ha, hd⟩ := he
          exact ⟨a, d, e, ⟨hp, hegen⟩, ha, hd⟩
    have heq : T' = T := Set.eq_of_subset_of_ncard_le hsub (hmin T' hT')
    have hp : (a, d, b) ∈ T' := by rwa [heq]
    exact hp.2
  obtain ⟨a₀, d₀, b₀, hp₀, ha₀, hd₀⟩ := hTE.right
  have hb₀ : b₀ ∈ E := ⟨a₀, d₀, hp₀, ha₀, hd₀⟩
  let generators : Set (B × B) := V ×ˢ V ∪ ({b₀} ×ˢ V) ∪ (V ×ˢ {b₀})
  let J := generatedSubuniverse (M.prod M) generators
  have hJ : IsSubuniverse (M.prod M) J := generatedSubuniverse_isSubuniverse _ _
  have cross₁ {b : B} (hb : b ∈ V) {c : B} (hc : c ∈ G b₀) : (c, b) ∈ J := by
    apply generatedSubuniverse_least (leftFiber_closed hz hJ b) _ hc
    intro x hx
    apply subset_generatedSubuniverse (M.prod M) generators
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Or.inl (Or.inr ⟨rfl, hb⟩)
    · exact Or.inl (Or.inl ⟨hx, hb⟩)
  have cross₂ {b : B} (hb : b ∈ V) {c : B} (hc : c ∈ G b₀) : (b, c) ∈ J := by
    apply generatedSubuniverse_least (rightFiber_closed hz hJ b) _ hc
    intro x hx
    apply subset_generatedSubuniverse (M.prod M) generators
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Or.inr ⟨hb, rfl⟩
    · exact Or.inl (Or.inl ⟨hb, hx⟩)
  -- A pair of last-coordinate witnesses would force the excluded diagonal.
  have avoids {e f : B} (he : e ∈ E) (hf : f ∈ E) (hef : (e, f) ∈ J) : False := by
    obtain ⟨a, d, ht, _, _⟩ := (show e ∈ E from he)
    obtain ⟨a', d', ht', _, _⟩ := (show f ∈ E from hf)
    have hb₀f : (b₀, f) ∈ J := by
      refine generatedSubuniverse_least (leftFiber_closed hz hJ f) ?_
        (last_mem_generated he hp₀)
      intro c hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact hef
      · exact cross₂ hc (last_mem_generated hb₀ ht')
    have hb₀b₀ : (b₀, b₀) ∈ J := by
      refine generatedSubuniverse_least (rightFiber_closed hz hJ b₀) ?_
        (last_mem_generated hf hp₀)
      intro c hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact hb₀f
      · exact cross₁ hc (last_mem_generated hb₀ hp₀)
    exact hV.diagonal_not_mem_generated hne (hTE.misses a₀ d₀ b₀ hp₀ ha₀ hd₀) hb₀b₀
  -- Join the two copies and keep the left endpoint and middle of each copy.
  let Q : Set (A × (Fin (l + l) → D) × A) := {p |
    ∃ b c, (p.1, p.2.1 ∘ Fin.castAdd l, b) ∈ T ∧
      (p.2.2, p.2.1 ∘ Fin.natAdd l, c) ∈ T ∧ (b, c) ∈ J}
  have pack {a a' : A} {d d' : Fin l → D} {b c : B}
      (h₁ : (a, d, b) ∈ T) (h₂ : (a', d', c) ∈ T) (hbc : (b, c) ∈ J) :
      (a, Fin.addCases d d', a') ∈ Q := by
    have hleft : Fin.addCases d d' ∘ Fin.castAdd l = d := by
      funext j
      exact Fin.addCases_left (motive := fun _ : Fin (l + l) => D) (left := d) (right := d') j
    have hright : Fin.addCases d d' ∘ Fin.natAdd l = d' := by
      funext j
      exact Fin.addCases_right (motive := fun _ : Fin (l + l) => D) (left := d) (right := d') j
    exact ⟨b, c, by rwa [hleft], by rwa [hright], hbc⟩
  have hb₀G : b₀ ∈ G b₀ := subset_generatedSubuniverse M _ (Set.mem_insert _ _)
  refine ⟨Q, ?_, ?_⟩
  · intro σ x hx
    choose b c h₁ h₂ hbc using hx
    exact ⟨z b, z c, hTclosed σ _ h₁, hTclosed σ _ h₂,
      hJ σ (fun j => (b j, c j)) hbc⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a d a' hq ha hd ha'
      obtain ⟨b, c, h₁, h₂, hbc⟩ := hq
      exact avoids ⟨a, _, h₁, ha, fun j => hd _⟩ ⟨a', _, h₂, ha', fun j => hd _⟩ hbc
    · obtain ⟨a, d, b, ht, hd, hb⟩ := hTE.left
      exact ⟨a, Fin.addCases d d₀, a₀, pack ht hp₀ (cross₂ hb hb₀G),
        fun j => Fin.addCases (fun i => by simpa only [Fin.addCases_left, Fin.addCases_right] using hd i)
          (fun i => by simpa only [Fin.addCases_left, Fin.addCases_right] using hd₀ i) j, ha₀⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · obtain ⟨a, d, b, ht, ha, hd, hb⟩ := hTE.middle i
        refine ⟨a, Fin.addCases d d₀, a₀, pack ht hp₀ (cross₂ hb hb₀G), ha, ?_, ha₀⟩
        refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_)
        · simpa only [Fin.addCases_left, Fin.addCases_right] using hd j (fun e => hj (congrArg (Fin.castAdd l) e))
        · simpa only [Fin.addCases_left, Fin.addCases_right] using hd₀ j
      · obtain ⟨a, d, b, ht, ha, hd, hb⟩ := hTE.middle i
        refine ⟨a₀, Fin.addCases d₀ d, a, pack hp₀ ht (cross₁ hb hb₀G), ha₀, ?_, ha⟩
        refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_)
        · simpa only [Fin.addCases_left, Fin.addCases_right] using hd₀ j
        · simpa only [Fin.addCases_left, Fin.addCases_right] using hd j (fun e => hj (congrArg (Fin.natAdd l) e))
    · obtain ⟨a, d, b, ht, hd, hb⟩ := hTE.left
      exact ⟨a₀, Fin.addCases d₀ d, a, pack hp₀ ht (cross₁ hb hb₀G), ha₀,
        fun j => Fin.addCases (fun i => by simpa only [Fin.addCases_left, Fin.addCases_right] using hd₀ i)
          (fun i => by simpa only [Fin.addCases_left, Fin.addCases_right] using hd i) j⟩

/-- An absorbing term gives a strict upper bound on the number of middle coordinates. -/
private theorem EndEssential.lt_absorbing_arity {n l r : Nat} {A D B : Type u}
    {w : (Fin n → A) → A} {v : (Fin n → D) → D} {z : (Fin n → B) → B}
    {C : Set A} {U : Set D} {V : Set B} {R : Set (A × (Fin l → D) × B)}
    (hR : IsSubuniverse (endProduct w v z) R) (hE : EndEssential R C U V)
    (hC : IsSubuniverse (oneOperationAlgebra w) C)
    (hU : IsSubuniverse (oneOperationAlgebra v) U)
    (hV : IsSubuniverse (oneOperationAlgebra z) V)
    {t : Term (oneOperationSignature n) (Fin r)} (ht : AbsorbsWith (oneOperationAlgebra v) U t) :
    l < r := by
  classical
  by_contra! hrl
  let e := Fin.castLE hrl
  choose a d b hp ha hd hb using fun i : Fin r => hE.middle (e i)
  let x (i : Fin r) : A × (Fin l → D) × B := (a i, d i, b i)
  let M := endProduct (l := l) w v z
  let out := t.eval M x
  have hout : out ∈ R := hR.eval_mem t x hp
  let left : Hom M (oneOperationAlgebra w) := ⟨Prod.fst, fun _ _ => rfl⟩
  let middle (j : Fin l) : Hom M (oneOperationAlgebra v) := ⟨fun p => p.2.1 j, fun _ _ => rfl⟩
  let right : Hom M (oneOperationAlgebra z) := ⟨fun p => p.2.2, fun _ _ => rfl⟩
  have hleft : out.1 ∈ C := by
    change left (t.eval M x) ∈ C
    rw [left.map_eval]
    exact hC.eval_mem t _ ha
  have hright : out.2.2 ∈ V := by
    change right (t.eval M x) ∈ V
    rw [right.map_eval]
    exact hV.eval_mem t _ hb
  have hmiddle (j : Fin l) : out.2.1 j ∈ U := by
    change middle j (t.eval M x) ∈ U
    rw [(middle j).map_eval]
    by_cases h : ∃ i : Fin r, e i = j
    · obtain ⟨i, rfl⟩ := h
      exact ht.2 i _ (fun k hk => hd k _ (fun he => hk ((Fin.castLE_injective hrl he).symm)))
    · exact hU.eval_mem t _ (fun i => hd i j (fun he => h ⟨i, he.symm⟩))
  exact hE.misses out.1 out.2.1 out.2.2 (by simpa only [Prod.mk.eta] using hout)
    hleft hmiddle hright

private theorem not_endEssential_one {n : Nat} {A D B : Type u} [Finite A] [Finite D] [Finite B]
    {w : (Fin n → A) → A} {v : (Fin n → D) → D} {z : (Fin n → B) → B}
    {C : Set A} {U : Set D} {V : Set B} {R : Set (A × (Fin 1 → D) × B)}
    (hR : IsSubuniverse (endProduct w v z) R)
    (hC : IsOneOperationCenter w C) (hCne : C.Nonempty)
    (hU : Absorbs (oneOperationAlgebra v) U)
    (hV : IsOneOperationCenter z V) (hVne : V.Nonempty) :
    ¬ EndEssential R C U V := by
  intro hE
  obtain ⟨R₂, hR₂, hE₂⟩ := double_endEssential hV hVne hR hE
  have arbitrarilyMany (m : Nat) :
      ∃ l, 0 < l ∧ m ≤ l ∧ ∃ Q : Set (A × (Fin l → D) × A),
        IsSubuniverse (endProduct w v w) Q ∧ EndEssential Q C U C := by
    induction m with
    | zero =>
      exact ⟨2, by decide, Nat.zero_le _, R₂, hR₂, hE₂⟩
    | succ m ih =>
      obtain ⟨l, hl, hml, Q, hQ, hQE⟩ := ih
      obtain ⟨Q', hQ', hQE'⟩ := double_endEssential hC hCne hQ hQE
      exact ⟨l + l, by omega, by omega, Q', hQ', hQE'⟩
  obtain ⟨r, t, ht⟩ := hU.2.2
  obtain ⟨l, _, hrl, Q, hQ, hQE⟩ := arbitrarilyMany r
  exact (hQE.lt_absorbing_arity hQ hC.isSubuniverse hU.1 hC.isSubuniverse ht).not_ge hrl

/-- A compatible relation on at least three factors cannot be essential for
a family of nonempty centers. -/
theorem not_isEssentialFor_of_centers {k n : Nat} {A : Fin k → Type u} [∀ j, Finite (A j)]
    {w : ∀ j, (Fin n → A j) → A j} {C : ∀ j, Set (A j)} {R : Set (∀ j, A j)}
    (hk : 3 ≤ k) (hR : IsSubuniverse (Algebra.pi (fun j => oneOperationAlgebra (w j))) R)
    (hC : ∀ j, IsOneOperationCenter (w j) (C j)) (hne : ∀ j, (C j).Nonempty) :
    ¬ IsEssentialFor R C := by
  classical
  intro hE
  -- Restrict all other coordinates to their centers and retain the first three.
  let p : Fin k := ⟨0, by omega⟩
  let q : Fin k := ⟨1, by omega⟩
  let r : Fin k := ⟨2, by omega⟩
  have hpq : p ≠ q := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have hpr : p ≠ r := fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
  have hqr : q ≠ r := fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)
  let M := Algebra.pi (fun j => oneOperationAlgebra (w j))
  let N := endProduct (l := 1) (w p) (w q) (w r)
  let π : Hom M N := ⟨fun a => (a p, fun _ => a q, a r), fun _ _ => rfl⟩
  let R₀ : Set (∀ j, A j) := {a ∈ R | ∀ j, j ≠ p → j ≠ q → j ≠ r → a j ∈ C j}
  let T : Set (A p × (Fin 1 → A q) × A r) := π '' R₀
  have hR₀ : IsSubuniverse M R₀ := by
    intro σ a ha
    exact ⟨hR σ a (fun i => (ha i).1),
      fun j hjp hjq hjr => (hC j).isSubuniverse σ _ (fun i => (ha i).2 j hjp hjq hjr)⟩
  have hT : IsSubuniverse N T := by
    intro σ a ha
    choose x hx hπ using ha
    refine ⟨M.op σ x, hR₀ σ x hx, ?_⟩
    rw [π.map_op]
    exact congrArg (N.op σ) (funext hπ)
  apply not_endEssential_one hT (hC p) (hne p) ((hC q).absorbs (hne q)) (hC r) (hne r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨a, ⟨haR, haother⟩, hπ⟩
    change (a p, (fun _ : Fin 1 => a q), a r) = _ at hπ
    cases hπ
    intro hap haq har
    apply hE.1 a haR
    intro j
    by_cases hjp : j = p
    · exact hjp.symm ▸ hap
    by_cases hjq : j = q
    · exact hjq.symm ▸ haq 0
    by_cases hjr : j = r
    · exact hjr.symm ▸ har
    exact haother j hjp hjq hjr
  · obtain ⟨a, haR, ha⟩ := hE.2 p
    exact ⟨a p, fun _ => a q, a r, ⟨a, ⟨haR, fun j hjp _ _ => ha j hjp⟩, rfl⟩,
      fun _ => ha q hpq.symm, ha r hpr.symm⟩
  · intro i
    obtain ⟨a, haR, ha⟩ := hE.2 q
    exact ⟨a p, fun _ => a q, a r, ⟨a, ⟨haR, fun j _ hjq _ => ha j hjq⟩, rfl⟩,
      ha p hpq, fun j hj => (hj (Subsingleton.elim j i)).elim, ha r hqr.symm⟩
  · obtain ⟨a, haR, ha⟩ := hE.2 r
    exact ⟨a p, fun _ => a q, a r, ⟨a, ⟨haR, fun j _ _ hjr => ha j hjr⟩, rfl⟩,
      ha p hpr, fun _ => ha q hqr⟩

end TopicsUA.CSP
