import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Domains.MultipleFiber

/-! The multiple-fiber alternative for a finite idempotent algebra. -/

namespace TopicsUA.CSP

open UniversalAlgebra Function

variable {A I T : Type*} {m : Nat}

private def HasProperFullRow (w : (Fin m → A) → A) : Prop :=
  ∃ B : Set (A × A), B ≠ Set.univ ∧
    IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) B ∧
    IsSubdirect B ∧ (fullRows B).Nonempty

private theorem subdirect_of_full_row_column {B : Set (A × A)} {r : A}
    (hrow : ∀ b, (r, b) ∈ B) (hcol : ∀ a, (a, r) ∈ B) : IsSubdirect B :=
  (isSubdirect_iff B).2 ⟨fun a => ⟨r, hcol a⟩, fun b => ⟨r, hrow b⟩⟩

/-- Pairs lying with all the fixed entries in some common fiber. -/
private def commonFiber (C : A → T → Prop) (fixed : Set A) : Set (A × A) :=
  {z | ∃ t, (∀ c ∈ fixed, C c t) ∧ C z.1 t ∧ C z.2 t}

private theorem commonFiber_empty_eq_univ {C : A → T → Prop} :
    commonFiber C ∅ = Set.univ ↔ ∀ a b, ∃ t, C a t ∧ C b t := by
  rw [Set.eq_univ_iff_forall]
  simp [commonFiber, Prod.forall]

private theorem commonFiber_compatible {w : (Fin m → A) → A} {v : (Fin m → T) → T}
    (hw : ∀ a, w (fun _ => a) = a) {C : A → T → Prop}
    (hC : ∀ a t, (∀ i, C (a i) (t i)) → C (w a) (v t)) (fixed : Set A) :
    IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w)
      (commonFiber C fixed) := by
  classical
  intro σ z hz
  have h (i : Fin m) : ∃ t, (∀ c ∈ fixed, C c t) ∧ C (z i).1 t ∧ C (z i).2 t := hz i
  choose t ht using h
  refine ⟨v t, ?_, hC _ _ (fun i => (ht i).2.1), hC _ _ (fun i => (ht i).2.2)⟩
  intro c hc
  simpa only [hw c] using hC (fun _ => c) t (fun i => (ht i).1 c hc)

/-- If each pair shares a fiber, either there is one fiber containing the entire carrier,
or fixing all but two entries of a minimum-size obstruction gives a proper binary relation. -/
private theorem full_fiber_or_full_row [Finite A] [Nonempty A] {w : (Fin m → A) → A}
    {v : (Fin m → T) → T} (hw : ∀ a, w (fun _ => a) = a) {C : A → T → Prop}
    (hC : ∀ a t, (∀ i, C (a i) (t i)) → C (w a) (v t))
    (hpairs : ∀ a b, ∃ t, C a t ∧ C b t) :
    (∃ t, ∀ a, C a t) ∨ HasProperFullRow w := by
  classical
  let _ := Fintype.ofFinite A
  by_cases hall : ∃ t, ∀ a, C a t
  · exact Or.inl hall
  right
  let bad : Set (Finset A) := {U | ¬ ∃ t, ∀ a ∈ U, C a t}
  have hbad : bad.Nonempty := ⟨Finset.univ, by simpa [bad] using hall⟩
  obtain ⟨U, hU⟩ := bad.toFinite.exists_minimalFor Finset.card bad hbad
  have hsmall (V : Finset A) (hV : V.card < U.card) : ∃ t, ∀ a ∈ V, C a t := by
    by_contra h
    exact (Nat.not_le_of_gt hV) (hU.le_of_le (show V ∈ bad from h) hV.le)
  have hcard : 2 < U.card := by
    by_contra! hle
    obtain ⟨p, q, hpq⟩ : ∃ p q : A, U ⊆ {p, q} := by
      have hcases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
      rcases hcases with h | h | h
      · exact ⟨Classical.arbitrary A, Classical.arbitrary A, by simp [Finset.card_eq_zero.1 h]⟩
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
        exact ⟨p, p, by simp⟩
      · obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.1 h
        exact ⟨p, q, le_rfl⟩
    obtain ⟨t, ht₁, ht₂⟩ := hpairs p q
    apply hU.prop
    refine ⟨t, fun a ha => ?_⟩
    have h : a = p ∨ a = q := by simpa using hpq ha
    rcases h with rfl | rfl
    · exact ht₁
    · exact ht₂
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 hcard
  let V := (U.erase p).erase q
  have hrV : r ∈ V := Finset.mem_erase.2 ⟨hqr.symm, Finset.mem_erase.2 ⟨hpr.symm, hr⟩⟩
  let B := commonFiber C (V : Set A)
  have hpqB : (p, q) ∉ B := by
    rintro ⟨t, ht, hpt, hqt⟩
    apply hU.prop
    refine ⟨t, fun a ha => ?_⟩
    by_cases hap : a = p
    · simpa only [hap] using hpt
    by_cases haq : a = q
    · simpa only [haq] using hqt
    exact ht a (Finset.mem_erase.2 ⟨haq, Finset.mem_erase.2 ⟨hap, ha⟩⟩)
  have hrowcol (b : A) : (r, b) ∈ B ∧ (b, r) ∈ B := by
    have hlt : (insert b V).card < U.card := by
      calc
        (insert b V).card ≤ V.card + 1 := Finset.card_insert_le _ _
        _ = (U.erase p).card := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hpq.symm, hq⟩)
        _ < U.card := Finset.card_erase_lt_of_mem hp
    obtain ⟨t, ht⟩ := hsmall (insert b V) hlt
    have htV (a) (ha : a ∈ V) := ht a (Finset.mem_insert_of_mem ha)
    have htb := ht b (Finset.mem_insert_self b V)
    exact ⟨⟨t, htV, htV r hrV, htb⟩, ⟨t, htV, htb, htV r hrV⟩⟩
  refine ⟨B, fun h => hpqB (h ▸ Set.mem_univ _), commonFiber_compatible hw hC _, ?_, ?_⟩
  · exact subdirect_of_full_row_column (fun b => (hrowcol b).1) (fun b => (hrowcol b).2)
  · exact ⟨r, fun b => (hrowcol b).1⟩

private def IsProperTolerance (w : (Fin m → A) → A) (S : Set (A × A)) : Prop :=
  S ≠ Set.univ ∧ IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) S ∧
    (∀ a, (a, a) ∈ S) ∧ (∀ a b, (a, b) ∈ S → (b, a) ∈ S) ∧
    (∃ a b, a ≠ b ∧ (a, b) ∈ S)

/-- A proper reflexive symmetric compatible binary relation with an off-diagonal pair
can be enlarged to a proper congruence, or used to obtain a proper relation with a full row. -/
private theorem of_reflexive_symmetric [Finite A] {w : (Fin m → A) → A}
    (hw : ∀ a, w (fun _ => a) = a) (hex : ∃ S, IsProperTolerance w S) :
    (∃ θ : Congruence (oneOperationAlgebra w), ⊥ < θ ∧ θ < ⊤) ∨ HasProperFullRow w := by
  classical
  let good : Set (Set (A × A)) := {S | IsProperTolerance w S}
  obtain ⟨S, hS⟩ := good.toFinite.exists_maximal hex
  obtain ⟨hproper, hcompat, hrefl, hsymm, ha, hb, hab, habS⟩ := hS.prop
  let C (a b : A) := (a, b) ∈ S
  have hC (a t : Fin m → A) (h : ∀ i, C (a i) (t i)) : C (w a) (w t) :=
    hcompat () (fun i => (a i, t i)) h
  let P := commonFiber C ∅
  have hSP : S ⊆ P := fun ⟨a, b⟩ h => ⟨b, by simp, h, hrefl b⟩
  by_cases hP : P = Set.univ
  · right
    have : Nonempty A := ⟨ha⟩
    rcases full_fiber_or_full_row hw hC (commonFiber_empty_eq_univ.1 hP) with ⟨r, hr⟩ | h
    · exact ⟨S, hproper, hcompat,
        subdirect_of_full_row_column (fun b => hsymm b r (hr b)) hr,
        ⟨r, fun b => hsymm b r (hr b)⟩⟩
    · exact h
  left
  have hPS : P ⊆ S := by
    apply hS.le_of_ge _ hSP
    refine ⟨hP, commonFiber_compatible hw hC _, fun a => hSP (hrefl a), ?_,
      ha, hb, hab, hSP habS⟩
    intro a b
    rintro ⟨t, ht, h₁, h₂⟩
    exact ⟨t, ht, h₂, h₁⟩
  let θ : Congruence (oneOperationAlgebra w) :=
    Congruence.ofSetoid
      { r := C
        iseqv :=
          ⟨hrefl, fun {a b} => hsymm a b,
            fun {a b c} h₁ h₂ => hPS ⟨b, by simp, h₁, hsymm b c h₂⟩⟩ }
      (fun _ => hC)
  refine ⟨θ, bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · intro h
    have hrel : θ ha hb := habS
    rw [h, Congruence.bot_rel_iff] at hrel
    exact hab hrel
  · intro h
    apply hproper
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    show θ a b
    rw [h]
    exact Congruence.top_rel a b

/-- A full fiber of a proper relation yields a binary section with a full row. -/
private theorem full_row_of_full_fiber [Finite I] [DecidableEq I] {w : (Fin m → A) → A}
    (hw : ∀ a, w (fun _ => a) = a) {R : Set (I → A)}
    (hR : ∀ x : Fin m → I → A, (∀ s, x s ∈ R) → (fun j => w (fun s => x s j)) ∈ R)
    (hproper : R ≠ Set.univ) (i : I)
    (hproj : ∀ x : I → A, ∃ y ∈ R, ∀ j ≠ i, y j = x j)
    {b : I → A} (hb : ∀ a, update b i a ∈ R) : HasProperFullRow w := by
  classical
  let bad : Set (Set I) := {D | i ∈ D ∧ ∃ x ∉ R, ∀ j ∉ D, x j = b j}
  have hbad : bad.Nonempty := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem R).1 hproper
    exact ⟨Set.univ, Set.mem_univ i, x, hx, by simp⟩
  obtain ⟨D, hD⟩ := bad.toFinite.exists_minimal hbad
  obtain ⟨hi, x, hx, hxb⟩ := hD.prop
  have hj : ∃ j ∈ D, j ≠ i := by
    by_contra! h
    have hx' : update b i (x i) = x := by
      funext j
      by_cases hej : j = i
      · subst j
        simp
      · rw [update_of_ne hej, hxb j (fun hj => hej (h j hj))]
    exact hx (hx' ▸ hb (x i))
  obtain ⟨j, hj, hji⟩ := hj
  have hsmaller (y : I → A) (hy : ∀ k ∉ D \ {j}, y k = b k) : y ∈ R := by
    by_contra hyn
    have hbad' : D \ {j} ∈ bad := ⟨⟨hi, hji.symm⟩, y, hyn, hy⟩
    have hle : D ⊆ D \ {j} := hD.le_of_le hbad' Set.sdiff_subset
    exact (hle hj).2 rfl
  let tuple (a c : A) := update (update x j a) i c
  let B : Set (A × A) := {z | tuple z.1 z.2 ∈ R}
  have hmiss : (x j, x i) ∉ B := by
    change update (update x j (x j)) i (x i) ∉ R
    simpa only [update_eq_self] using hx
  have hrow (c : A) : (b j, c) ∈ B := by
    apply hsmaller
    intro k hk
    have hki : k ≠ i := fun e => hk (e ▸ ⟨hi, hji.symm⟩)
    by_cases hkj : k = j
    · subst k
      simp [tuple, update_of_ne hji]
    · have hkD : k ∉ D := fun h => hk ⟨h, hkj⟩
      simpa only [tuple, update_of_ne hki, update_of_ne hkj] using hxb k hkD
  have hleft (a : A) : ∃ c, (a, c) ∈ B := by
    obtain ⟨y, hy, hxy⟩ := hproj (update x j a)
    refine ⟨y i, ?_⟩
    have he : tuple a (y i) = y := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [tuple]
      · simp only [tuple, update_of_ne hk, hxy k hk]
    change tuple a (y i) ∈ R
    rwa [he]
  refine ⟨B, fun h => hmiss (h ▸ Set.mem_univ _), ?_,
    (isSubdirect_iff B).2 ⟨hleft, fun c => ⟨b j, hrow c⟩⟩, ⟨b j, hrow⟩⟩
  intro σ z hz
  have hc := hR (fun s => tuple (z s).1 (z s).2) hz
  change tuple (w (fun s => (z s).1)) (w (fun s => (z s).2)) ∈ R
  convert hc using 1
  funext k
  by_cases hki : k = i
  · subst k
    simp [tuple]
  by_cases hkj : k = j
  · subst k
    simp [tuple, update_of_ne hji]
  simp [tuple, update_of_ne hki, update_of_ne hkj, hw]

/-- A compatible proper relation with full proper projections and a nonsingleton fiber
forces a nonidentity proper congruence or a proper subdirect binary relation with a full row. -/
theorem multipleFiber {A : Type*} [Finite A] {m n : Nat} (w : (Fin m → A) → A)
    (R : Set (Fin n → A)) (_hm : 3 ≤ m) (hn : 2 ≤ n) (hw : ∀ a, w (fun _ => a) = a)
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin n => oneOperationAlgebra w)) R)
    (hproper : R ≠ Set.univ)
    (hproj : ∀ (i : Fin n) (x : Fin n → A), ∃ y ∈ R, ∀ j ≠ i, y j = x j)
    (hmultiple : ∃ (i : Fin n) (x y : Fin n → A), x ∈ R ∧ y ∈ R ∧
      x i ≠ y i ∧ ∀ j ≠ i, x j = y j) :
    (∃ θ : Congruence (oneOperationAlgebra w), ⊥ < θ ∧ θ < ⊤) ∨
    (∃ B : Set (A × A), B ≠ Set.univ ∧
      IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) B ∧
      IsSubdirect B ∧ (fullRows B).Nonempty) := by
  classical
  obtain ⟨i, x, y, hx, hy, hne, hxy⟩ := hmultiple
  have : Nonempty A := ⟨x i⟩
  let C (a : A) (t : Fin n → A) := update t i a ∈ R
  let v (t : Fin m → Fin n → A) (j : Fin n) := w (fun s => t s j)
  have hC (a : Fin m → A) (t : Fin m → Fin n → A) (h : ∀ s, C (a s) (t s)) :
      C (w a) (v t) := by
    have hc : (fun j => w (fun s => update (t s) i (a s) j)) ∈ R := hR () _ h
    change update (v t) i (w a) ∈ R
    convert hc using 1
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [v, update_of_ne hj]
  let P := commonFiber C ∅
  by_cases hP : P = Set.univ
  · right
    rcases full_fiber_or_full_row hw hC (commonFiber_empty_eq_univ.1 hP) with ⟨b, hb⟩ | h
    · exact full_row_of_full_fiber hw (hR ()) hproper i (hproj i) hb
    · exact h
  apply of_reflexive_symmetric hw
  refine ⟨P, hP, commonFiber_compatible hw hC _, ?_, ?_, x i, y i, hne, ?_⟩
  · intro a
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨t, ht, hta⟩ := hproj j (fun _ => a)
    have hCa : C a t := by
      change update t i a ∈ R
      rw [← hta i hji.symm, update_eq_self]
      exact ht
    exact ⟨t, by simp, hCa, hCa⟩
  · intro a b
    rintro ⟨t, ht, h₁, h₂⟩
    exact ⟨t, ht, h₂, h₁⟩
  · have he : update x i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simpa only [update_of_ne hj] using hxy j hj
    refine ⟨x, by simp, by simpa [C] using hx, ?_⟩
    change update x i (y i) ∈ R
    rwa [he]

end TopicsUA.CSP
