import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.MinimalAxioms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open scoped BigOperators

universe u

variable {A : Type u} {m : ℕ} {w : (Fin m → A) → A}
variable {ω : Set (A × A)} {R : Set ((A × A) × (A × A))}

private abbrev equalityCongruence (w : (Fin m → A) → A) :
    Congruence (oneOperationAlgebra w) := ⊥

private abbrev BridgeClosure (w : (Fin m → A) → A)
    (R : Set ((A × A) × (A × A))) :=
  IsSubuniverse ((oneOperationAlgebra w).prod (oneOperationAlgebra w) |>.prod
    ((oneOperationAlgebra w).prod (oneOperationAlgebra w))) R

private theorem bridge_apply (h : BridgeClosure w R) {a b c d : Fin m → A}
    (habcd : ∀ i, ((a i, b i), (c i, d i)) ∈ R) :
    ((w a, w b), (w c, w d)) ∈ R :=
  h () (fun i => ((a i, b i), (c i, d i))) habcd

private theorem bridge_test (h : IsBridge (equalityCongruence w) (equalityCongruence w) R)
    {a b c d : A} (habcd : ((a, b), (c, d)) ∈ R) :
    a = b ↔ c = d :=
  (Congruence.bot_rel_iff a b).symm.trans
    ((h.2.2.2.2.2.2 _ _ habcd).trans (Congruence.bot_rel_iff c d))

private theorem bridge_diagonal (h : HasFullDiagonal R) (a b : A) :
    ((a, a), (b, b)) ∈ R := by
  change (a, b) ∈ Spec.diagonal R
  rw [h]
  exact Set.mem_univ _

private theorem strict_pair (h : ω ∈ strictExtensions (equalityCongruence w)) :
    ∃ a b : A, (a, b) ∈ ω ∧ a ≠ b := by
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset h.2.2
  exact ⟨a, b, hab, fun he => hne ((Congruence.bot_rel_iff a b).2 he)⟩

private theorem diagonal_mem (h : ω ∈ strictExtensions (equalityCongruence w)) (a : A) :
    (a, a) ∈ ω :=
  h.2.2.le ((Congruence.bot_rel_iff a a).2 rfl)

/-- In the oriented two-element case, bridge compatibility makes essentiality
of a slot independent of the other inputs. Such a slot forces a projection. -/
private theorem two_element_impossible (hw : IsWNU w)
    (hR : IsBridge (equalityCongruence w) (equalityCongruence w) R)
    (hleft : leftProjection R = ω) (hdiag : HasFullDiagonal R)
    (hrefl : IsPairwiseReflexive R ω)
    {a b : A} (hab : a ≠ b) (hall : ∀ x : A, x = a ∨ x = b)
    (habω : (a, b) ∈ ω) (hbaω : (b, a) ∉ ω) : False := by
  classical
  have closed := hR.2.2.1
  have compare (i : Fin m) (x y : Fin m → A) :
      ((w (Function.update x i a), w (Function.update x i b)),
        (w (Function.update y i a), w (Function.update y i b))) ∈ R := by
    apply bridge_apply closed
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hrefl _ habω
    · simpa [Function.update_of_ne hj] using bridge_diagonal hdiag (x j) (y j)
  have independent (i : Fin m) (h : ∀ x : Fin m → A,
      w (Function.update x i a) = w (Function.update x i b)) (x : Fin m → A) :
      w x = w (Function.update x i b) := by
    rcases hall (x i) with ha | hb'
    · simpa only [← ha, Function.update_eq_self] using h x
    · rw [← hb', Function.update_eq_self]
  have essential : ∃ i : Fin m, ∃ x : Fin m → A,
      w (Function.update x i a) ≠ w (Function.update x i b) := by
    by_contra! h
    let vec (s : Finset (Fin m)) (i : Fin m) : A := if i ∈ s then b else a
    have step (s : Finset (Fin m)) : w (vec s) = a := by
      induction s using Finset.induction_on with
      | empty => simpa [vec] using hw.2.1.2 a
      | insert i s _ ih =>
        have hinsert : Function.update (vec s) i b = vec (insert i s) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [vec]
          · simp [vec, hj]
        rw [← hinsert, ← independent i (h i), ih]
    apply hab
    simpa [vec, hw.2.1.2] using (step Finset.univ).symm
  obtain ⟨i, x, hx⟩ := essential
  have outputs (y : Fin m → A) :
      w (Function.update y i a) = a ∧ w (Function.update y i b) = b := by
    have hne := mt (bridge_test hR (compare i x y)).2 hx
    have hmem : (w (Function.update y i a), w (Function.update y i b)) ∈ ω := by
      rw [← hleft]
      exact mem_leftProjection.mpr ⟨_, compare i y y⟩
    rcases hall (w (Function.update y i a)) with ha | hb'
    all_goals rcases hall (w (Function.update y i b)) with ha' | hb''
    · exact (hne (ha.trans ha'.symm)).elim
    · exact ⟨ha, hb''⟩
    · exact (hbaω (hb' ▸ ha' ▸ hmem)).elim
    · exact (hne (hb'.trans hb''.symm)).elim
  have proj (y : Fin m → A) : w y = y i := by
    rcases hall (y i) with ha | hb'
    · simpa only [← ha, Function.update_eq_self] using (outputs y).1
    · simpa only [← hb', Function.update_eq_self] using (outputs y).2
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hw.1
  obtain ⟨j, hj⟩ := exists_ne i
  have he := hw.2.2 a b i j
  rw [proj, proj] at he
  exact hab (by simpa [oneException, Ne.symm hj] using he.symm)

private theorem pairProjection_full (hw : IsWNU w)
    (hmin : IsMinimalExtension (equalityCongruence w) ω)
    (hR : IsBridge (equalityCongruence w) (equalityCongruence w) R)
    (hleft : leftProjection R = ω) (hdiag : HasFullDiagonal R)
    (hrefl : IsPairwiseReflexive R ω)
    (hsub : ∀ U : Set A, IsSubuniverse (oneOperationAlgebra w) U →
      ∀ a b : A, a ∈ U → b ∈ U → (a, b) ∈ ω → a ≠ b → U = Set.univ) :
    ω = Set.univ := by
  classical
  have hω := hmin.1
  obtain ⟨a, b, hab, hne⟩ := strict_pair hω
  have row {x y : A} (hxy : (x, y) ∈ ω) (hne : x ≠ y) (z : A) : (x, z) ∈ ω := by
    have hclosed : IsSubuniverse (oneOperationAlgebra w) {t | (x, t) ∈ ω} := by
      intro s v hv
      have h := hω.1 s (fun i => (x, v i)) hv
      change (w (fun _ => x), w v) ∈ ω at h
      rwa [hw.2.1.2 x] at h
    have h := hsub _ hclosed x y (diagonal_mem hω x) hxy hxy hne
    exact show z ∈ {t | (x, t) ∈ ω} from h.symm ▸ Set.mem_univ z
  have col {x y : A} (hxy : (x, y) ∈ ω) (hne : x ≠ y) (z : A) : (z, y) ∈ ω := by
    have hclosed : IsSubuniverse (oneOperationAlgebra w) {t | (t, y) ∈ ω} := by
      intro s v hv
      have h := hω.1 s (fun i => (v i, y)) hv
      change (w v, w (fun _ => y)) ∈ ω at h
      rwa [hw.2.1.2 y] at h
    have h := hsub _ hclosed x y hxy (diagonal_mem hω y) hxy hne
    exact show z ∈ {t | (t, y) ∈ ω} from h.symm ▸ Set.mem_univ z
  by_cases hex : ∃ c : A, c ≠ a ∧ c ≠ b
  · obtain ⟨c, hca, hcb⟩ := hex
    apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    by_cases hxb : x = b
    · subst x
      exact row (col (row hab hne c) (Ne.symm hca) b) (Ne.symm hcb) y
    · exact row (col hab hne x) hxb y
  · have hall (x : A) : x = a ∨ x = b := by
      by_contra! h
      exact hex ⟨x, h⟩
    by_cases hba : (b, a) ∈ ω
    · apply Set.eq_univ_of_forall
      rintro ⟨x, y⟩
      rcases hall x with rfl | rfl
      · exact row hab hne y
      · exact row hba hne.symm y
    · exact (two_element_impossible hw hR hleft hdiag hrefl hne hall hab hba).elim


private theorem full_section {V : Set (A × A)}
    (hmin : IsMinimalExtension (equalityCongruence w) Set.univ)
    (hV : IsSubuniverse ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) V)
    (hdiag : ∀ a : A, (a, a) ∈ V) {a b : A} (hab : (a, b) ∈ V) (hne : a ≠ b) :
    ∀ p : A × A, p ∈ V := by
  have hstrict : V ∈ strictExtensions (equalityCongruence w) := by
    refine ⟨hV, ?_, ?_⟩
    · intro x x' y y' hx hy hxy
      cases (Congruence.bot_rel_iff x x').mp hx
      cases (Congruence.bot_rel_iff y y').mp hy
      exact hxy
    · change congruenceGraph (⊥ : Congruence (oneOperationAlgebra w)) ⊂ V
      rw [congruenceGraph_bot, Set.ssubset_iff_exists]
      refine ⟨?_, (a, b), hab, hne⟩
      rintro ⟨x, y⟩ (hxy : x = y)
      subst y
      exact hdiag x
  intro p
  exact hmin.2 V hstrict (Set.subset_univ _) (Set.mem_univ p)

/-- Idempotence permits fixing either entry of the right pair. Each projected
section contains the diagonal and a strict pair from pairwise reflexivity. -/
private theorem complete_right_pair (hid : ∀ a : A, w (fun _ => a) = a)
    (hmin : IsMinimalExtension (equalityCongruence w) Set.univ)
    (hR : BridgeClosure w R) (hdiag : HasFullDiagonal R)
    (hrefl : IsPairwiseReflexive R Set.univ) (hn : Nontrivial A) (a b c : A) :
    (∃ d : A, ((a, b), (c, d)) ∈ R) ∧ (∃ d : A, ((a, b), (d, c)) ∈ R) := by
  classical
  obtain ⟨d, hdc⟩ := exists_ne c
  constructor
  · let V : Set (A × A) := {p | ∃ z : A, (p, (c, z)) ∈ R}
    have hV : IsSubuniverse ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) V := by
      intro s v hv
      choose zs hzs using hv
      refine ⟨w zs, ?_⟩
      have h := bridge_apply hR (a := fun i => (v i).1) (b := fun i => (v i).2)
        (c := fun _ => c) (d := zs) hzs
      rwa [hid c] at h
    exact full_section hmin hV (fun x => ⟨c, bridge_diagonal hdiag x c⟩)
      (a := c) (b := d) ⟨d, hrefl _ (Set.mem_univ (c, d))⟩ hdc.symm (a, b)
  · let V : Set (A × A) := {p | ∃ z : A, (p, (z, c)) ∈ R}
    have hV : IsSubuniverse ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) V := by
      intro s v hv
      choose zs hzs using hv
      refine ⟨w zs, ?_⟩
      have h := bridge_apply hR (a := fun i => (v i).1) (b := fun i => (v i).2)
        (c := zs) (d := fun _ => c) hzs
      rwa [hid c] at h
    exact full_section hmin hV (fun x => ⟨c, bridge_diagonal hdiag x c⟩)
      (a := d) (b := c) ⟨d, hrefl _ (Set.mem_univ (d, c))⟩ hdc (a, b)

private theorem complete_right_unique (hid : ∀ a : A, w (fun _ => a) = a)
    (hR : IsBridge (equalityCongruence w) (equalityCongruence w) R)
    (hsub : ∀ U : Set A, IsSubuniverse (oneOperationAlgebra w) U →
      ∀ a b : A, a ∈ U → b ∈ U → a ≠ b → U = Set.univ)
    (hn : Nontrivial A) {a b c d d' : A}
    (hd : ((a, b), (c, d)) ∈ R) (hd' : ((a, b), (c, d')) ∈ R) : d = d' := by
  by_contra hne
  let U : Set A := {z | ((a, b), (c, z)) ∈ R}
  have hclosed : IsSubuniverse (oneOperationAlgebra w) U := by
    intro s v hv
    have h := bridge_apply hR.2.2.1 (a := fun _ => a) (b := fun _ => b)
      (c := fun _ => c) (d := v) hv
    rwa [hid a, hid b, hid c] at h
  have hall := hsub U hclosed d d' hd hd' hne
  have hc : ((a, b), (c, c)) ∈ R := show c ∈ U from hall.symm ▸ Set.mem_univ _
  obtain ⟨z, hz⟩ := exists_ne c
  have hcz : ((a, b), (c, z)) ∈ R := show z ∈ U from hall.symm ▸ Set.mem_univ _
  exact hz (((bridge_test hR hcz).mp ((bridge_test hR hc).mpr rfl)).symm)

/-- The compatible addition section initially has only a two-sided identity.
The WNU and special identities let us recover the individual coordinates before
using commutativity or associativity. -/
private theorem sum_group_of_section (hm : 3 ≤ m) (hw : IsSpecialWNU w)
    (o : A) (add : A → A → A)
    (left_id : ∀ x : A, add o x = x) (right_id : ∀ x : A, add x o = x)
    (hadd : ∀ x y : Fin m → A, w (fun i => add (x i) (y i)) = add (w x) (w y))
    (hinv : ∀ x : A, ∃ y : A, add x y = o) :
    ∃ G : AddCommGroup A, letI := G; ∀ v : Fin m → A, w v = ∑ i, v i := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h02 : i₀ ≠ i₂ := fun h => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
  have h12 : i₁ ≠ i₂ := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
  let vec (s : Finset (Fin m)) (v : Fin m → A) (i : Fin m) : A :=
    if i ∈ s then v i else o
  have insert_vec (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) (v : Fin m → A) :
      vec (insert i s) v = (fun j => add (oneException i o (v i) j) (vec s v j)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [vec, oneException, hi, right_id]
    · simp [vec, oneException, hji, left_id]
  let h (x : A) := w (oneException i₀ o x)
  have hs (i : Fin m) (x : A) : w (oneException i o x) = h x := hw.1.2.2 o x i i₀
  have hinj : Function.Injective h := by
    intro x y hxy
    have step (s : Finset (Fin m)) :
        w (vec s (fun _ => x)) = w (vec s (fun _ => y)) := by
      induction s using Finset.induction_on with
      | empty => simp [vec]
      | insert i s hi ih =>
        rw [insert_vec s i hi, insert_vec s i hi, hadd, hadd, hs, hs, hxy, ih]
    simpa [vec, hw.1.2.1.2] using step Finset.univ
  have single (i : Fin m) (x : A) : w (oneException i o x) = x := by
    rw [hs]
    exact hinj (hw.2 i₀ o x)
  have comm (x y : A) : add x y = add y x := by
    have pointwise :
        (fun j => add (oneException i₀ o x j) (oneException i₁ o y j)) =
        (fun j => add (oneException i₁ o y j) (oneException i₀ o x j)) := by
      funext j
      by_cases h₀ : j = i₀
      · subst j
        simp [oneException, h01, left_id, right_id]
      · simp [oneException, h₀, left_id, right_id]
    simpa only [hadd, single] using congrArg w pointwise
  have assoc (x y z : A) : add (add x y) z = add x (add y z) := by
    have pointwise :
        (fun j => add (add (oneException i₀ o x j) (oneException i₁ o y j))
          (oneException i₂ o z j)) =
        (fun j => add (oneException i₀ o x j)
          (add (oneException i₁ o y j) (oneException i₂ o z j))) := by
      funext j
      by_cases h₀ : j = i₀
      · subst j
        simp [oneException, h01, h02, left_id, right_id]
      · by_cases h₁ : j = i₁
        · subst j
          simp [oneException, h₀, h12, left_id, right_id]
        · simp [oneException, h₀, h₁, left_id]
    simpa only [hadd, single] using congrArg w pointwise
  let zeroInst : Zero A := ⟨o⟩
  let addInst : Add A := ⟨add⟩
  let negInst : Neg A := ⟨fun x => (hinv x).choose⟩
  let G : AddCommGroup A :=
    { AddGroup.ofRightAxioms assoc right_id (fun x => (hinv x).choose_spec) with
      add_comm := comm }
  refine ⟨G, ?_⟩
  let groupInst := G
  intro v
  have sum_vec (s : Finset (Fin m)) : w (vec s v) = ∑ i ∈ s, v i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      change w (vec ∅ v) = o
      simpa [vec] using hw.1.2.1.2 o
    | insert i s hi ih =>
      rw [insert_vec s i hi, hadd, single, ih, Finset.sum_insert hi]
      rfl
  simpa [vec] using sum_vec Finset.univ

private theorem bridge_sum_group (hm : 3 ≤ m) (hw : IsSpecialWNU w)
    (hmin : IsMinimalExtension (equalityCongruence w) Set.univ)
    (hR : IsBridge (equalityCongruence w) (equalityCongruence w) R)
    (hdiag : HasFullDiagonal R) (hrefl : IsPairwiseReflexive R Set.univ)
    (hsub : ∀ U : Set A, IsSubuniverse (oneOperationAlgebra w) U →
      ∀ a b : A, a ∈ U → b ∈ U → a ≠ b → U = Set.univ) (hn : Nontrivial A) :
    ∃ G : AddCommGroup A, letI := G; ∀ v : Fin m → A, w v = ∑ i, v i := by
  classical
  obtain ⟨o, _⟩ := hn.exists_pair_ne
  have hid := hw.1.2.1.2
  have complete := complete_right_pair hid hmin hR.2.2.1 hdiag hrefl hn
  let add (x y : A) : A := (complete o x y).1.choose
  have graph (x y : A) : ((o, x), (y, add x y)) ∈ R :=
    (complete o x y).1.choose_spec
  have unique {x y z : A} (h : ((o, x), (y, z)) ∈ R) : add x y = z :=
    complete_right_unique hid hR hsub hn (graph x y) h
  refine sum_group_of_section hm hw o add
    (fun y => unique (bridge_diagonal hdiag o y))
    (fun x => unique (hrefl _ (Set.mem_univ (o, x)))) ?_ ?_
  · intro x y
    have h := bridge_apply hR.2.2.1 (a := fun _ => o) (b := x) (c := y)
      (d := fun i => add (x i) (y i)) (fun i => graph (x i) (y i))
    rw [hid o] at h
    exact (unique h).symm
  · intro x
    obtain ⟨y, hy⟩ := (complete o x o).2
    exact ⟨y, unique hy⟩

/-- Terminal case of the prime-linear bridge theorem. -/
theorem primeTerminal {A : Type u} [Finite A] {m : ℕ} (w : (Fin m → A) → A) (ω : Set (A × A))
    (R : Set ((A × A) × (A × A))) (hm : 3 ≤ m) (hw : IsSpecialWNU w)
    (hmin : IsMinimalExtension (⊥ : Congruence (oneOperationAlgebra w)) ω)
    (hR : IsBridge (⊥ : Congruence (oneOperationAlgebra w))
      (⊥ : Congruence (oneOperationAlgebra w)) R)
    (hleft : leftProjection R = ω) (_hright : rightProjection R = ω)
    (hdiag : HasFullDiagonal R) (hrefl : IsPairwiseReflexive R ω)
    (hsub : ∀ U : Set A, IsSubuniverse (oneOperationAlgebra w) U →
      ∀ a b : A, a ∈ U → b ∈ U → (a, b) ∈ ω → a ≠ b → U = Set.univ) :
    ω = Set.univ ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
        let F := oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)
        Nonempty (AlgIso (oneOperationAlgebra w) F) ∧
          ∃ Z : Set ((A × A) × ZMod p),
            IsCompatibleRelation ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) F Z ∧
            leftProjection Z = ω ∧
            ∀ a b z, ((a, b), z) ∈ Z → (a = b ↔ z = 0) := by
  classical
  have hfull := pairProjection_full hw.1 hmin hR hleft hdiag hrefl hsub
  refine ⟨hfull, ?_⟩
  obtain ⟨a, b, _, hab⟩ := strict_pair hmin.1
  have hn : Nontrivial A := ⟨a, b, hab⟩
  have hsub' (U : Set A) (hU : IsSubuniverse (oneOperationAlgebra w) U) (x y : A)
      (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) : U = Set.univ :=
    hsub U hU x y hx hy (hfull.symm ▸ Set.mem_univ (x, y)) hne
  obtain ⟨G, hsum⟩ := bridge_sum_group hm hw (hfull ▸ hmin) hR hdiag
    (hfull ▸ hrefl) hsub' hn
  let groupInst := G
  have subgroup_full (H : AddSubgroup A) {x : A} (hx : x ∈ H) (hne : x ≠ 0) :
      H = ⊤ := by
    have hclosed : IsSubuniverse (oneOperationAlgebra w) (H : Set A) := by
      change ∀ (_ : Unit) (xs : Fin m → A), (∀ i, xs i ∈ H) → w xs ∈ H
      intro s xs hxs
      rw [hsum]
      exact H.sum_mem (fun i _ => hxs i)
    exact SetLike.coe_injective (hsub' _ hclosed x 0 hx H.zero_mem hne)
  have hsimple : IsSimpleAddGroup A := by
    refine { toNontrivial := hn, eq_bot_or_eq_top_of_normal := fun H _ => ?_ }
    by_cases he : H = ⊥
    · exact Or.inl he
    · have hex : ∃ x ∈ H, x ≠ (0 : A) := by
        by_contra! hall
        apply he
        ext x
        rw [AddSubgroup.mem_bot]
        exact ⟨hall x, fun hx => hx.symm ▸ H.zero_mem⟩
      obtain ⟨x, hx, hne⟩ := hex
      exact Or.inr (subgroup_full H hx hne)
  let p := Nat.card A
  have hp : p.Prime := AddCommGroup.is_simple_iff_prime_card.mp hsimple
  obtain ⟨g, hg⟩ := exists_ne (0 : A)
  have generates (x : A) : x ∈ AddSubgroup.zmultiples g := by
    rw [subgroup_full _ (AddSubgroup.mem_zmultiples g) hg]
    exact AddSubgroup.mem_top _
  let e : A ≃+ ZMod p := (zmodAddEquivOfGenerator generates (n := p) rfl).symm
  have map_w (x : Fin m → A) : e (w x) = ∑ i, e (x i) := by
    rw [hsum, map_sum]
  have hm1 : (m : ZMod p) = 1 := by
    have h := map_w (fun _ => e.symm 1)
    simpa [hw.1.2.1.2] using h.symm
  have hdvd : p ∣ m - 1 := by
    apply (ZMod.natCast_eq_zero_iff (m - 1) p).mp
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, hm1, sub_self]
  refine ⟨p, hp, hdvd, ⟨⟨e.toEquiv, fun _ => map_w⟩⟩, ?_⟩
  let Z : Set ((A × A) × ZMod p) := {q | q.2 = e q.1.2 - e q.1.1}
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro s xs hxs
    change (∑ i, (xs i).2) =
      e (w (fun i => (xs i).1.2)) - e (w (fun i => (xs i).1.1))
    rw [map_w, map_w, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hxs i)
  · rw [hfull]
    apply Set.eq_univ_of_forall
    intro q
    exact mem_leftProjection.mpr ⟨e q.2 - e q.1, rfl⟩
  · intro x y z hz
    change z = e y - e x at hz
    rw [hz, sub_eq_zero]
    exact ⟨fun he => congrArg e he.symm, fun he => (e.injective he).symm⟩

end TopicsUA.CSP.Bridges
