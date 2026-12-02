import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.FinCases
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers

/-! Relations in which the other coordinates determine each coordinate uniquely. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe u

variable {A : Type u} {m n : Nat} {w : (Fin m → A) → A}

/-- A section at three coordinates, with all other coordinates fixed to the same value. -/
private theorem ternarySection
    (hid : ∀ a : A, w (fun _ => a) = a)
    {R : Set (Fin n → A)}
    (hR : IsSubuniverse (Algebra.pi fun _ : Fin n => oneOperationAlgebra w) R)
    (hsingle : ∀ (i : Fin n) (t : Fin n → A), ∃! s, s ∈ R ∧ ∀ j ≠ i, s j = t j)
    (b : A) (e : Fin 3 ↪ Fin n) :
    ∃ T : Set (Fin 3 → A),
      IsSubuniverse (Algebra.pi fun _ : Fin 3 => oneOperationAlgebra w) T ∧
      ∀ (i : Fin 3) (t : Fin 3 → A), ∃! s, s ∈ T ∧ ∀ j ≠ i, s j = t j := by
  classical
  let extend (t : Fin 3 → A) : Fin n → A := Function.extend e t (fun _ => b)
  have hinside (t : Fin 3 → A) (j : Fin 3) : extend t (e j) = t j :=
    e.injective.extend_apply t _ j
  have houtside (t : Fin 3 → A) (j : Fin n) (hj : ¬ ∃ k, e k = j) :
      extend t j = b := Function.extend_apply' t _ j hj
  refine ⟨{t | extend t ∈ R}, ?_, ?_⟩
  · intro σ a ha
    have h := hR () (fun i => extend (a i)) ha
    change (fun j => w (fun i => extend (a i) j)) ∈ R at h
    change extend (fun j => w (fun i => a i j)) ∈ R
    have heq : extend (fun j => w (fun i => a i j)) =
        fun j => w (fun i => extend (a i) j) := by
      funext j
      by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        simp only [hinside]
      · simp only [houtside _ _ hj, hid]
    rwa [heq]
  · intro i t
    obtain ⟨s, ⟨hs, hagree⟩, huniq⟩ := hsingle (e i) (extend t)
    let v : Fin 3 → A := fun j => s (e j)
    have hv : extend v = s := by
      funext j
      by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        exact hinside v k
      · rw [houtside _ _ hj, hagree j (fun h => hj ⟨i, h.symm⟩), houtside _ _ hj]
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · change extend v ∈ R
      rwa [hv]
    · intro j hj
      change s (e j) = t j
      rw [hagree (e j) (fun h => hj (e.injective h)), hinside]
    · rintro v' ⟨hv'R, hv'agree⟩
      have hh : extend v' = s := huniq (extend v') ⟨hv'R, by
        intro j hj
        by_cases h : ∃ k, e k = j
        · obtain ⟨k, rfl⟩ := h
          rw [hinside, hinside, hv'agree k (fun h' => hj (congrArg e h'))]
        · rw [houtside _ _ h, houtside _ _ h]⟩
      funext j
      rw [← hinside v' j, hh]

/-- The ternary section is the graph of a binary operation with bijective translations. -/
private theorem quasigroupOfTernarySection
    {T : Set (Fin 3 → A)}
    (hT : IsSubuniverse (Algebra.pi fun _ : Fin 3 => oneOperationAlgebra w) T)
    (hsingle : ∀ (i : Fin 3) (t : Fin 3 → A), ∃! s, s ∈ T ∧ ∀ j ≠ i, s j = t j)
    (b : A) :
    ∃ r : A → A → A,
      (∀ x, Function.Bijective (r x)) ∧
      (∀ y, Function.Bijective (fun x => r x y)) ∧
      ∀ x y : Fin m → A, r (w x) (w y) = w (fun i => r (x i) (y i)) := by
  classical
  have tuple (s : Fin 3 → A) : ![s 0, s 1, s 2] = s := by
    funext j
    fin_cases j <;> rfl
  have complete (i : Fin 3) (t : Fin 3 → A) :
      ∃! x : A, Function.update t i x ∈ T := by
    obtain ⟨s, ⟨hs, hagree⟩, huniq⟩ := hsingle i t
    have heq : Function.update t i (s i) = s := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Function.update_of_ne hj, hagree j hj]
    refine ⟨s i, ?_, ?_⟩
    · change Function.update t i (s i) ∈ T
      rwa [heq]
    · intro x hx
      have hh := huniq (Function.update t i x)
        ⟨hx, fun j hj => Function.update_of_ne hj _ _⟩
      simpa only [Function.update_self] using congrFun hh i
  have update0 (x y z : A) : Function.update (![b, y, z] : Fin 3 → A) 0 x = ![x, y, z] := by
    funext j
    fin_cases j <;> simp [Function.update, Fin.ext_iff]
  have update1 (x y z : A) : Function.update (![x, b, z] : Fin 3 → A) 1 y = ![x, y, z] := by
    funext j
    fin_cases j <;> simp [Function.update, Fin.ext_iff]
  have update2 (x y z : A) : Function.update (![x, y, b] : Fin 3 → A) 2 z = ![x, y, z] := by
    funext j
    fin_cases j <;> simp [Function.update, Fin.ext_iff]
  have hex (x y : A) : ∃! z, ![z, x, y] ∈ T := by
    simpa only [update0] using complete 0 ![b, x, y]
  choose r hr huniq using hex
  have graph (x y z : A) : ![z, x, y] ∈ T ↔ z = r x y :=
    ⟨huniq x y z, fun h => h.symm ▸ hr x y⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x
    apply (Function.bijective_iff_existsUnique _).2
    intro z
    simpa only [update2, graph, eq_comm (a := z)] using complete 2 ![z, x, b]
  · intro y
    apply (Function.bijective_iff_existsUnique _).2
    intro z
    simpa only [update1, graph, eq_comm (a := z)] using complete 1 ![z, b, y]
  · intro x y
    have h := hT () (fun i => ![r (x i) (y i), x i, y i]) (fun i => hr (x i) (y i))
    let s : Fin 3 → A := fun j => w (fun i => (![r (x i) (y i), x i, y i] : Fin 3 → A) j)
    have hs : s ∈ T := h
    have hh := (graph (s 1) (s 2) (s 0)).mp (tuple s ▸ hs)
    exact hh.symm

/-- Normalize both translations at a common element to make a two-sided identity. -/
private theorem normalizeQuasigroup (hid : ∀ a : A, w (fun _ => a) = a)
    (r : A → A → A)
    (hl : ∀ x, Function.Bijective (r x))
    (hr : ∀ y, Function.Bijective (fun x => r x y))
    (hmap : ∀ x y : Fin m → A, r (w x) (w y) = w (fun i => r (x i) (y i)))
    (b : A) :
    ∃ (f : A → A → A) (o : A),
      (∀ x, f o x = x) ∧ (∀ x, f x o = x) ∧
      (∀ y, Function.Surjective (fun x => f x y)) ∧
      ∀ x y : Fin m → A, f (w x) (w y) = w (fun i => f (x i) (y i)) := by
  classical
  let p := Equiv.ofBijective (fun x => r x b) (hr b)
  let q := Equiv.ofBijective (r b) (hl b)
  let f (x y : A) := r (p.symm x) (q.symm y)
  have hp (x : Fin m → A) : p (w x) = w (fun i => p (x i)) := by
    change r (w x) b = w (fun i => r (x i) b)
    simpa only [hid b] using hmap x (fun _ => b)
  have hq (x : Fin m → A) : q (w x) = w (fun i => q (x i)) := by
    change r b (w x) = w (fun i => r b (x i))
    simpa only [hid b] using hmap (fun _ => b) x
  have mapInverse (e : A ≃ A) (he : ∀ x : Fin m → A, e (w x) = w (fun i => e (x i)))
      (x : Fin m → A) : e.symm (w x) = w (fun i => e.symm (x i)) := by
    apply e.injective
    rw [Equiv.apply_symm_apply, he]
    simp only [Equiv.apply_symm_apply]
  refine ⟨f, r b b, ?_, ?_, ?_, ?_⟩
  · intro x
    change r (p.symm (p b)) (q.symm x) = x
    rw [Equiv.symm_apply_apply]
    exact q.apply_symm_apply x
  · intro x
    change r (p.symm x) (q.symm (q b)) = x
    rw [Equiv.symm_apply_apply]
    exact p.apply_symm_apply x
  · intro y
    exact (hr (q.symm y)).surjective.comp p.symm.surjective
  · intro x y
    change r (p.symm (w x)) (q.symm (w y)) =
      w (fun i => r (p.symm (x i)) (q.symm (y i)))
    rw [mapInverse p hp, mapInverse q hq, hmap]

/-- A proper compatible binary relation with a full row and column is subdirect. -/
private theorem fullRowAndColumn {Q : Set (A × A)}
    (hproper : Q ≠ Set.univ)
    (hQ : IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) Q)
    (o : A) (hrow : ∀ y, (o, y) ∈ Q) (hcol : ∀ x, (x, o) ∈ Q) :
    ∃ Q : Set (A × A), Q ≠ Set.univ ∧
      IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) Q ∧
      IsSubdirect Q ∧ (fullRows Q).Nonempty :=
  ⟨Q, hproper, hQ, (isSubdirect_iff Q).2 ⟨fun x => ⟨o, hcol x⟩, fun y => ⟨o, hrow y⟩⟩,
    ⟨o, hrow⟩⟩

private theorem alternativesOfNormalizedOperation
    (hid : ∀ a : A, w (fun _ => a) = a) (f : A → A → A) (o : A)
    (hleft : ∀ x, f o x = x) (hright : ∀ x, f x o = x)
    (hsurj : ∀ y, Function.Surjective (fun x => f x y))
    (hmap : ∀ x y : Fin m → A, f (w x) (w y) = w (fun i => f (x i) (y i))) :
    (∃ Q : Set (A × A), Q ≠ Set.univ ∧
      IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) Q ∧
      IsSubdirect Q ∧ (fullRows Q).Nonempty) ∨
    ∃ G : AddCommGroup A,
      letI := G
      IsSubuniverse (Algebra.pi fun _ : Fin 4 => oneOperationAlgebra w)
        {t | t 0 + t 1 = t 2 + t 3} := by
  classical
  by_cases hcomm : ∀ x y, f x y = f y x
  · by_cases hassoc : ∀ x y z, f (f x y) z = f x (f y z)
    · right
      choose inv hinv using fun x => hsurj x o
      let G : AddCommGroup A :=
        { @AddGroup.ofLeftAxioms A ⟨f⟩ ⟨inv⟩ ⟨o⟩ hassoc hleft hinv with add_comm := hcomm }
      refine ⟨G, ?_⟩
      intro σ t ht
      change ∀ i, f (t i 0) (t i 1) = f (t i 2) (t i 3) at ht
      change f (w (fun i => t i 0)) (w (fun i => t i 1)) =
        f (w (fun i => t i 2)) (w (fun i => t i 3))
      simpa only [← hmap] using congrArg w (funext ht)
    · left
      push Not at hassoc
      obtain ⟨a, b, c, hfail⟩ := hassoc
      let Q : Set (A × A) := {z | f (f a z.1) z.2 = f a (f z.1 z.2)}
      refine fullRowAndColumn (Q := Q) (w := w) ?_ ?_ o ?_ ?_
      · intro h
        exact hfail (Set.eq_univ_iff_forall.mp h (b, c))
      · intro σ t ht
        change ∀ i, f (f a (t i).1) (t i).2 = f a (f (t i).1 (t i).2) at ht
        change f (f a (w (fun i => (t i).1))) (w (fun i => (t i).2)) =
          f a (f (w (fun i => (t i).1)) (w (fun i => (t i).2)))
        simpa only [← hmap, hid] using congrArg w (funext ht)
      · intro z
        change f (f a o) z = f a (f o z)
        rw [hright, hleft]
      · intro y
        change f (f a y) o = f a (f y o)
        rw [hright, hright]
  · left
    push Not at hcomm
    obtain ⟨b, c, hfail⟩ := hcomm
    let Q : Set (A × A) := {z | f z.1 z.2 = f z.2 z.1}
    refine fullRowAndColumn (Q := Q) (w := w) ?_ ?_ o ?_ ?_
    · intro h
      exact hfail (Set.eq_univ_iff_forall.mp h (b, c))
    · intro σ t ht
      change ∀ i, f (t i).1 (t i).2 = f (t i).2 (t i).1 at ht
      change f (w (fun i => (t i).1)) (w (fun i => (t i).2)) =
        f (w (fun i => (t i).2)) (w (fun i => (t i).1))
      simpa only [← hmap] using congrArg w (funext ht)
    · intro y
      change f o y = f y o
      rw [hleft, hright]
    · intro x
      change f x o = f o x
      rw [hleft, hright]

/-- A proper compatible relation with full proper projections and singleton fibers
yields a proper full-row subdirect binary relation or a compatible equal-sums relation. -/
theorem singletonFibersAlternatives {A : Type u} [Finite A] {m n : Nat}
    (w : (Fin m → A) → A) (R : Set (Fin n → A))
    (_hm : 3 ≤ m) (hid : ∀ a : A, w (fun _ => a) = a) (hn : 3 ≤ n)
    (hR : IsSubuniverse (Algebra.pi fun _ : Fin n => oneOperationAlgebra w) R)
    (hproper : R ≠ Set.univ)
    (_hproj : ∀ I : Set (Fin n), I ≠ Set.univ → ∀ t : Fin n → A,
      ∃ s ∈ R, ∀ i ∈ I, s i = t i)
    (hsingle : ∀ (i : Fin n) (t : Fin n → A), ∃! s, s ∈ R ∧ ∀ j ≠ i, s j = t j) :
    (∃ Q : Set (A × A), Q ≠ Set.univ ∧
      IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) Q ∧
      IsSubdirect Q ∧ (fullRows Q).Nonempty) ∨
    ∃ G : AddCommGroup A,
      letI := G
      IsSubuniverse (Algebra.pi fun _ : Fin 4 => oneOperationAlgebra w)
        {t | t 0 + t 1 = t 2 + t 3} := by
  classical
  obtain ⟨t, _⟩ := (Set.ne_univ_iff_exists_notMem R).mp hproper
  let e : Fin 3 ↪ Fin n := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  let b := t (e 0)
  obtain ⟨T, hT, hsingleT⟩ := ternarySection hid hR hsingle b e
  obtain ⟨r, hl, hr, hmap⟩ := quasigroupOfTernarySection hT hsingleT b
  obtain ⟨f, o, hleft, hright, hsurj, hfmap⟩ := normalizeQuasigroup hid r hl hr hmap b
  exact alternativesOfNormalizedOperation hid f o hleft hright hsurj hfmap

end TopicsUA.CSP
