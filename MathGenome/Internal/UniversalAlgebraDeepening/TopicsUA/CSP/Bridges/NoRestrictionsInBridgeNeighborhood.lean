import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.NoRestrictionsInBridgeNeighborhood
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CentralObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.Projections
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-! V203: a linked bridge neighborhood has no proper absorbing or central restriction. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra Relation

universe u

variable {A : Type u} {n : Nat} {w : (Fin n → A) → A}

local notation "Alg" => oneOperationAlgebra

private abbrev Quad (A : Type u) := (A × A) × (A × A)

private abbrev Holds (R : Set (Quad A)) (a b c d : A) : Prop :=
  ((a, b), (c, d)) ∈ R

private structure Neighborhood (w : (Fin n → A) → A)
    (R : Set (Quad A)) (ω : Set (A × A)) : Prop where
  closed : IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R
  loop : ∀ a, Holds R a a a a
  equalPairs : ∀ {a b c d}, Holds R a b c d → (a = b ↔ c = d)
  left_mem : ∀ {a b c d}, Holds R a b c d → (a, b) ∈ ω
  right_mem : ∀ {a b c d}, Holds R a b c d → (c, d) ∈ ω
  normalized : ∀ {a b}, (a, b) ∈ ω →
    Holds R a b a b ∧ Holds R a a b b ∧ Holds R b b a a

private def reversePairs {A : Type u} (p : Quad A) : Quad A :=
  (p.1.swap, p.2.swap)

private theorem Neighborhood.reverse {R : Set (Quad A)} {ω : Set (A × A)}
    (h : Neighborhood w R ω) :
    Neighborhood w (reversePairs ⁻¹' R) (Prod.swap ⁻¹' ω) where
  closed σ xs hxs := h.closed σ (fun i => reversePairs (xs i)) hxs
  loop := h.loop
  equalPairs hp := by simpa only [eq_comm] using h.equalPairs hp
  left_mem hp := h.left_mem hp
  right_mem hp := h.right_mem hp
  normalized hab := by
    obtain ⟨hdiag, hfwd, hbwd⟩ := h.normalized (show (_, _) ∈ ω from hab)
    exact ⟨hdiag, hbwd, hfwd⟩

private def inducedOperation {D : Set A} (hD : IsSubuniverse (Alg w) D) :
    (Fin n → D) → D :=
  hD.algebra.op ()

private theorem inducedOperation_specialWNU {D : Set A}
    (hD : IsSubuniverse (Alg w) D) (hw : IsSpecialWNU w) :
    IsSpecialWNU (inducedOperation hD) := by
  have exception (i : Fin n) (x y : D) :
      (fun j => (oneException i x y j).val) = oneException i x.val y.val := by
    funext j
    by_cases hj : j = i <;> simp [oneException, hj]
  refine ⟨⟨hw.1.1, ⟨hw.1.2.1.1, fun x => Subtype.ext (hw.1.2.1.2 x.val)⟩, ?_⟩, ?_⟩
  · intro x y i j
    apply Subtype.ext
    change w (fun k => (oneException i x y k).val) =
      w (fun k => (oneException j x y k).val)
    rw [exception, exception]
    exact hw.1.2.2 _ _ _ _
  · intro i x y
    apply Subtype.ext
    change w (fun k => (oneException i x (inducedOperation hD (oneException i x y)) k).val) =
      w (fun k => (oneException i x y k).val)
    rw [exception, exception]
    change w (oneException i x.val (w (fun k => (oneException i x y k).val))) =
      w (oneException i x.val y.val)
    rw [exception]
    exact hw.2 _ _ _

private def inducedPairs (D : Set A) (ω : Set (A × A)) : Set (D × D) :=
  {p | (p.1.val, p.2.val) ∈ ω}

private def inducedQuads (D : Set A) (R : Set (Quad A)) : Set (Quad D) :=
  {p | Holds R p.1.1.val p.1.2.val p.2.1.val p.2.2.val}

private theorem Neighborhood.induced {D : Set A} (hD : IsSubuniverse (Alg w) D)
    {R : Set (Quad A)} {ω : Set (A × A)} (h : Neighborhood w R ω) :
    Neighborhood (inducedOperation hD) (inducedQuads D R) (inducedPairs D ω) where
  closed σ xs hxs :=
    h.closed σ (fun i => (((xs i).1.1.val, (xs i).1.2.val),
      ((xs i).2.1.val, (xs i).2.2.val))) hxs
  loop a := h.loop a.val
  equalPairs hp := by
    constructor
    · intro hab
      exact Subtype.ext ((h.equalPairs hp).mp (congrArg Subtype.val hab))
    · intro hcd
      exact Subtype.ext ((h.equalPairs hp).mpr (congrArg Subtype.val hcd))
  left_mem hp := h.left_mem hp
  right_mem hp := h.right_mem hp
  normalized hab := h.normalized hab

private theorem boundaryEdge {ω : Set (A × A)} (hconn : Spec.NeighborhoodConnected ω)
    {S : Set A} {x y : A} (hx : x ∉ S) (hy : y ∈ S) :
    ∃ a b, a ∉ S ∧ b ∈ S ∧ ((a, b) ∈ ω ∨ (b, a) ∈ ω) := by
  have walk := hconn x y
  induction walk with
  | refl => exact (hx hy).elim
  | @tail b c _ hbc ih =>
      by_cases hb : b ∈ S
      · exact ih hb
      · exact ⟨b, c, hb, hy, hbc⟩

private theorem connected_of_full_row {ω : Set (A × A)} {D : Set A}
    (a : D) (hrow : ∀ x : D, (a.val, x.val) ∈ ω) :
    Spec.NeighborhoodConnected (inducedPairs D ω) := by
  intro x y
  have hx : Relation.SymmGen (fun x y : D => (x, y) ∈ inducedPairs D ω) x a :=
    Or.inr (hrow x)
  have hy : Relation.SymmGen (fun x y : D => (x, y) ∈ inducedPairs D ω) a y :=
    Or.inl (hrow y)
  exact (ReflTransGen.single hx).tail hy

private theorem preimage_binaryAbsorber {D S : Set A}
    (hD : IsSubuniverse (Alg w) D) (hS : IsBinaryAbsorber (Alg w) S)
    (hne : (Subtype.val ⁻¹' S : Set D).Nonempty) :
    IsBinaryAbsorber (Alg (inducedOperation hD)) (Subtype.val ⁻¹' S) := by
  obtain ⟨hclosed, _, t, ht⟩ := hS
  refine ⟨fun σ xs hxs => hclosed σ (fun i => (xs i).val) hxs, hne, t, ht.1, ?_⟩
  intro i xs hxs
  change (hD.inclusion (t.eval hD.algebra xs)) ∈ S
  rw [hD.inclusion.map_eval]
  exact ht.2 i _ hxs

private theorem preimage_center [Finite A] {D S : Set A}
    (hD : IsSubuniverse (Alg w) D) (hS : IsOneOperationCenter w S)
    (hne : (Subtype.val ⁻¹' S : Set D).Nonempty) :
    IsOneOperationCenter (inducedOperation hD) (Subtype.val ⁻¹' S) := by
  obtain ⟨hw, B, hfin, hnonempty, v, L, hv, hno, hL, hsd, hrows⟩ :=
    (isOneOperationCenter_iff w S).mp hS
  let L' : Set (D × B) := {p | (p.1.val, p.2) ∈ L}
  refine (isOneOperationCenter_iff _ _).mpr
    ⟨inducedOperation_specialWNU hD hw, B, hfin, hnonempty, v, L', hv, hno, ?_, ?_, ?_⟩
  · intro σ xs hxs
    exact hL σ (fun i => ((xs i).1.val, (xs i).2)) hxs
  · obtain ⟨hleft, _⟩ := (isSubdirect_iff L).mp hsd
    obtain ⟨b, hb⟩ := hne
    apply (isSubdirect_iff L').mpr
    refine ⟨fun a => hleft a.val, fun z => ⟨b, ?_⟩⟩
    change b.val ∈ S at hb
    rw [hrows] at hb
    exact hb z
  · rw [hrows]
    rfl

private def IsRestriction [Finite A] (w : (Fin n → A) → A) (S : Set A) : Prop :=
  IsBinaryAbsorber (Alg w) S ∨ (IsOneOperationCenter w S ∧ S.Nonempty)

private theorem IsRestriction.preimage [Finite A] {D S : Set A}
    (hS : IsRestriction w S) (hD : IsSubuniverse (Alg w) D)
    (hne : (Subtype.val ⁻¹' S : Set D).Nonempty) :
    IsRestriction (inducedOperation hD) (Subtype.val ⁻¹' S) := by
  rcases hS with hba | ⟨hc, _⟩
  · exact Or.inl (preimage_binaryAbsorber hD hba hne)
  · exact Or.inr ⟨preimage_center hD hc hne, hne⟩

private theorem Neighborhood.pairs_closed {R : Set (Quad A)} {ω : Set (A × A)}
    (h : Neighborhood w R ω) : IsCompatibleRelation (Alg w) (Alg w) ω := by
  intro σ xs hxs
  exact h.left_mem (h.closed σ (fun i => (xs i, xs i))
    (fun i => (h.normalized (hxs i)).1))

private theorem Neighborhood.section_closed {R : Set (Quad A)} {ω : Set (A × A)}
    (h : Neighborhood w R ω) (hw : IsSpecialWNU w) (a b : A) :
    IsCompatibleRelation (Alg w) (Alg w) {p | Holds R a p.1 p.2 b} := by
  intro σ xs hxs
  have hmem := h.closed σ (fun i => ((a, (xs i).1), ((xs i).2, b))) hxs
  change Holds R (w fun _ => a) (w fun i => (xs i).1)
      (w fun i => (xs i).2) (w fun _ => b) at hmem
  rw [hw.1.2.1.2, hw.1.2.1.2] at hmem
  exact hmem

private theorem image_restriction [Finite A] {L : Set (A × A)} {S : Set A}
    (hw : IsSpecialWNU w) (hL : IsCompatibleRelation (Alg w) (Alg w) L)
    (honto : ∀ y, ∃ x, (x, y) ∈ L) (hne : (rightNeighbors L S).Nonempty) :
    (IsBinaryAbsorber (Alg w) S → IsBinaryAbsorber (Alg w) (rightNeighbors L S)) ∧
    (IsOneOperationCenter w S → IsOneOperationCenter w (rightNeighbors L S)) := by
  let V : Set (Fin 2 → A) := {v | (v 0, v 1) ∈ L}
  let K : Set (Fin 2) := {0}
  let U : Fin 2 → Set A := fun _ => S
  have hV : IsSubuniverse (Algebra.pi (fun _ : Fin 2 => Alg w)) V := by
    intro σ xs hxs
    exact hL σ (fun i => (xs i 0, xs i 1)) hxs
  have hontoV (y : A) : ∃ v ∈ V, v 1 = y := by
    obtain ⟨x, hx⟩ := honto y
    exact ⟨![x, y], hx, rfl⟩
  have himage : (fun v : Fin 2 → A => v 1) '' (V ∩ K.pi U) = rightNeighbors L S := by
    ext y
    constructor
    · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
      exact ⟨v 0, hs 0 rfl, hv⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨![x, y], ⟨hxy, ?_⟩, rfl⟩
      intro i hi
      have hi0 : i = 0 := hi
      subst i
      exact hx
  have hnonempty : (V ∩ K.pi U).Nonempty := by
    obtain ⟨_, hy⟩ := hne
    rw [← himage] at hy
    obtain ⟨v, hv, _⟩ := hy
    exact ⟨v, hv⟩
  constructor
  · rintro ⟨hS, _, t, ht⟩
    rw [← himage]
    obtain ⟨hclosed, hne, habs⟩ := restrictedProjection_absorbsWith
      (fun _ : Fin 2 => w) V K U 1 t (fun _ => hw.1.2.1)
      hV hontoV hnonempty (fun _ _ => hS) (fun _ _ => ht)
    exact ⟨hclosed, hne, t, habs⟩
  · intro hS
    rw [← himage]
    exact restrictedProjection_isCenter (fun _ : Fin 2 => w) V K U 1
      (fun _ => hw) hV hontoV hnonempty (fun _ _ => hS)

private theorem binary_section_meets {L : Set (A × A)} {S : Set A} {a b : A}
    (hL : IsCompatibleRelation (Alg w) (Alg w) L)
    (hS : IsBinaryAbsorber (Alg w) S) (hb : b ∈ S)
    (hba : (b, a) ∈ L) (hab : (a, b) ∈ L) :
    ∃ x, x ∈ S ∧ x ∈ rightNeighbors L S := by
  obtain ⟨_, _, t, ht⟩ := (isBinaryAbsorber_iff _ _).mp hS
  let M := Alg w
  let args : Fin 2 → A × A := ![(b, a), (a, b)]
  let p := t.eval (M.prod M) args
  have hp : p ∈ L := hL.eval_mem t args (Fin.forall_fin_two.mpr ⟨hba, hab⟩)
  have hfst : p.1 = t.eval M ![b, a] := by
    change Hom.prodFst M M p = _
    rw [Hom.map_eval]
    congr 1
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hsnd : p.2 = t.eval M ![a, b] := by
    change Hom.prodSnd M M p = _
    rw [Hom.map_eval]
    congr 1
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  exact ⟨p.2, hsnd ▸ (ht b hb a).2, p.1, hfst ▸ (ht b hb a).1, hp⟩

private theorem central_section [Finite A] {R : Set (Quad A)} {ω : Set (A × A)}
    (h : Neighborhood w R ω) (hw : IsSpecialWNU w) {S C : Set A} {a b : A}
    (hS : IsOneOperationCenter w S) (hC : IsOneOperationCenter w C)
    (ha : a ∈ C) (hb : b ∈ S) (hab : (a, b) ∈ ω)
    (hdisj : ∀ x ∈ C, x ∉ S) (honto : ∀ x, ∃ y, Holds R a x y b) :
    ∃ T : Set A, IsOneOperationCenter w T ∧ T.Nonempty ∧ T ⊆ C ∧ a ∉ T := by
  let V : Set (Fin 3 → A) := {v | Holds R a (v 0) (v 1) (v 2)}
  let U : Fin 3 → Set A := ![C, C, S]
  have hV : IsSubuniverse (Algebra.pi (fun _ : Fin 3 => Alg w)) V := by
    intro σ xs hxs
    have hmem := h.closed σ (fun i => ((a, xs i 0), (xs i 1, xs i 2))) hxs
    change Holds R (w fun _ => a) (w fun i => xs i 0)
      (w fun i => xs i 1) (w fun i => xs i 2) at hmem
    rw [hw.1.2.1.2] at hmem
    exact hmem
  have hcenter : ∀ i, IsOneOperationCenter w (U i) := by
    intro i
    fin_cases i
    · exact hC
    · exact hC
    · exact hS
  have hnonempty : ∀ i, (U i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨a, ha⟩
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
  -- A missing triple would make the section essential for the three centers.
  have hmeet : (V ∩ (Set.univ : Set (Fin 3)).pi U).Nonempty := by
    by_contra hempty
    apply not_isEssentialFor_of_centers (w := fun _ : Fin 3 => w)
      (R := V) (C := U) (by decide) hV hcenter hnonempty
    refine ⟨fun v hv hentries => hempty ⟨v, hv, fun i _ => hentries i⟩, ?_⟩
    obtain ⟨hdiag, hfwd, _⟩ := h.normalized hab
    intro i
    fin_cases i
    · refine ⟨![b, a, b], hdiag, ?_⟩
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact ha
      · exact hb
    · refine ⟨![a, b, b], hfwd, ?_⟩
      intro j hj
      fin_cases j
      · exact ha
      · exact (hj rfl).elim
      · exact hb
    · refine ⟨![a, a, a], h.loop a, ?_⟩
      intro j hj
      fin_cases j
      · exact ha
      · exact ha
      · exact (hj rfl).elim
  let T : Set A := (fun v : Fin 3 → A => v 0) '' (V ∩ (Set.univ : Set (Fin 3)).pi U)
  have hproj (x : A) : ∃ v ∈ V, v 0 = x := by
    obtain ⟨y, hy⟩ := honto x
    exact ⟨![x, y, b], hy, rfl⟩
  refine ⟨T, restrictedProjection_isCenter (fun _ : Fin 3 => w) V Set.univ U 0
      (fun _ => hw) hV hproj hmeet (fun i _ => hcenter i), hmeet.image _, ?_, ?_⟩
  · rintro _ ⟨v, ⟨_, hentries⟩, rfl⟩
    exact hentries 0 (Set.mem_univ _)
  · rintro ⟨v, ⟨hv, hentries⟩, h0⟩
    have heq : v 1 = v 2 := (h.equalPairs hv).mp h0.symm
    have hy : v 1 ∈ C := hentries 1 (Set.mem_univ _)
    have hz : v 2 ∈ S := hentries 2 (Set.mem_univ _)
    exact hdisj _ hy (heq.symm ▸ hz)

private theorem noRestriction_of_card (k : Nat) :
    ∀ {A : Type u} [Finite A] {n : Nat} {w : (Fin n → A) → A}
      {R : Set (Quad A)} {ω : Set (A × A)} {S : Set A},
      Nat.card A = k → IsSpecialWNU w → Neighborhood w R ω →
      Spec.NeighborhoodConnected ω → IsRestriction w S → S ≠ Set.univ → False := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A inst n w R ω S hcard hw h hconn hS hproper
    have hSne : S.Nonempty := hS.elim (fun hba => hba.2.1) (fun hc => hc.2)
    obtain ⟨y, hy⟩ := hSne
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hproper
    obtain ⟨a, b, ha, hb, hedge⟩ := boundaryEdge hconn hx hy
    have oriented : ∃ (R' : Set (Quad A)) (ω' : Set (A × A)),
        Neighborhood w R' ω' ∧ Spec.NeighborhoodConnected ω' ∧ (a, b) ∈ ω' := by
      rcases hedge with hab | hba
      · exact ⟨R, ω, h, hconn, hab⟩
      · refine ⟨_, _, h.reverse, ?_, hba⟩
        intro p q
        exact ReflTransGen.mono (fun _ _ e => e.symm) p q (hconn p q)
    obtain ⟨R', ω', h', hconn', hab⟩ := oriented
    clear h hconn
    have descend {D : Set A} (hD : IsSubuniverse (Alg w) D)
        {d : A} (hd : d ∈ D) (hrow : ∀ z ∈ D, (d, z) ∈ ω')
        {e : A} (he : e ∉ D) {T : Set D} (hT : IsRestriction (inducedOperation hD) T)
        (hTproper : T ≠ Set.univ) : False :=
      ih (Nat.card D) (hcard ▸ Finite.card_subtype_lt he) rfl
        (inducedOperation_specialWNU hD hw) (h'.induced hD)
        (connected_of_full_row ⟨d, hd⟩ fun z => hrow z.val z.property) hT hTproper
    have full_of_connected_subalgebra {D : Set A} (hD : IsSubuniverse (Alg w) D)
        (haD : a ∈ D) (hbD : b ∈ D) (hrow : ∀ z ∈ D, (a, z) ∈ ω') :
        D = Set.univ := by
      by_contra hDproper
      obtain ⟨e, he⟩ := (Set.ne_univ_iff_exists_notMem _).mp hDproper
      exact descend hD haD hrow he (hS.preimage hD ⟨⟨b, hbD⟩, hb⟩)
        ((Set.ne_univ_iff_exists_notMem _).mpr ⟨⟨a, haD⟩, ha⟩)
    -- The row contains both endpoints and is connected through a.
    have hrow : ∀ z, (a, z) ∈ ω' := by
      let D : Set A := {z | (a, z) ∈ ω'}
      have hD : IsSubuniverse (Alg w) D := by
        intro σ zs hzs
        have hmem := h'.pairs_closed σ (fun i => (a, zs i)) hzs
        change (w fun _ => a, w zs) ∈ ω' at hmem
        rw [hw.1.2.1.2] at hmem
        exact hmem
      have haD : a ∈ D := h'.left_mem (h'.loop a)
      have hfull := full_of_connected_subalgebra hD haD hab (fun _ hz => hz)
      intro z
      change z ∈ D
      rw [hfull]
      trivial
    let L : Set (A × A) := {p | Holds R' a p.1 p.2 b}
    have hL : IsCompatibleRelation (Alg w) (Alg w) L := h'.section_closed hw a b
    obtain ⟨hdiag, hfwd, _⟩ := h'.normalized hab
    have hLba : (b, a) ∈ L := hdiag
    have hLab : (a, b) ∈ L := hfwd
    -- The full row supplies the same connecting edges on each section projection.
    have hleft : leftProjection L = Set.univ :=
      full_of_connected_subalgebra (leftProjection_compatible hL)
        (mem_leftProjection.mpr ⟨b, hLab⟩) (mem_leftProjection.mpr ⟨a, hLba⟩)
        (fun z _ => hrow z)
    have hright : rightProjection L = Set.univ :=
      full_of_connected_subalgebra (rightProjection_compatible hL)
        (mem_rightProjection.mpr ⟨b, hLba⟩) (mem_rightProjection.mpr ⟨a, hLab⟩)
        (fun z _ => hrow z)
    have hontoLeft : ∀ x, ∃ y, (x, y) ∈ L := fun x =>
      mem_leftProjection.mp (hleft.symm ▸ Set.mem_univ x)
    have hontoRight : ∀ y, ∃ x, (x, y) ∈ L := fun y =>
      mem_rightProjection.mp (hright.symm ▸ Set.mem_univ y)
    let C := rightNeighbors L S
    have haC : a ∈ C := ⟨b, hb, hLba⟩
    have hbC : b ∉ C := by
      rintro ⟨z, hz, hzb⟩
      have heq : a = z := (h'.equalPairs hzb).mpr rfl
      exact ha (heq.symm ▸ hz)
    have his := image_restriction hw hL hontoRight ⟨a, haC⟩ (S := S)
    have descend_intersection (hC : IsSubuniverse (Alg w) C) (hSC : ∃ z, z ∈ S ∧ z ∈ C) :
        False := by
      obtain ⟨z, hzS, hzC⟩ := hSC
      exact descend hC haC (fun z _ => hrow z) hbC
        (hS.preimage hC ⟨⟨z, hzC⟩, hzS⟩) ((Set.ne_univ_iff_exists_notMem _).mpr ⟨⟨a, haC⟩, ha⟩)
    rcases hS with hba | ⟨hc, _⟩
    · exact descend_intersection (his.1 hba).1 (binary_section_meets hL hba hb hLba hLab)
    · have hC := his.2 hc
      by_cases hSC : ∃ z, z ∈ S ∧ z ∈ C
      · exact descend_intersection hC.isSubuniverse hSC
      · have hdisj : ∀ z ∈ C, z ∉ S := fun z hzC hzS => hSC ⟨z, hzS, hzC⟩
        obtain ⟨T, hT, ⟨z, hz⟩, hTC, haT⟩ :=
          central_section h' hw hc hC haC hb hab hdisj hontoLeft
        let hclosed := hC.isSubuniverse
        have hne : (Subtype.val ⁻¹' T : Set C).Nonempty := ⟨⟨z, hTC hz⟩, hz⟩
        exact descend hclosed haC (fun z _ => hrow z) hbC
          (Or.inr ⟨preimage_center hclosed hT hne, hne⟩)
          ((Set.ne_univ_iff_exists_notMem _).mpr ⟨⟨a, haC⟩, haT⟩)

/-- A compatible bridge neighborhood with connected pair projection has no proper
nonempty binary absorber or center. -/
theorem noRestrictionsInBridgeNeighborhood {A : Type u} [Finite A] [Nonempty A]
    {n : Nat} {w : (Fin n → A) → A}
    {R : Set ((A × A) × (A × A))} {ω : Set (A × A)}
    (hw : IsSpecialWNU w)
    (hR : IsCompatibleRelation ((Alg w).prod (Alg w)) ((Alg w).prod (Alg w)) R)
    (hloop : IsReflexive R)
    (htest : ∀ a b c d, ((a, b), (c, d)) ∈ R → (a = b ↔ c = d))
    (hleft : leftProjection R = ω) (hright : rightProjection R = ω)
    (hnormal : ∀ a b, (a, b) ∈ ω →
      ((a, b), (a, b)) ∈ R ∧ ((a, a), (b, b)) ∈ R ∧ ((b, b), (a, a)) ∈ R)
    (hconn : Spec.NeighborhoodConnected ω) :
    HasNoProperBinaryAbsorber (Alg w) ∧ HasNoProperCenter (Alg w) () := by
  classical
  have h : Neighborhood w R ω := by
    refine ⟨hR, fun a => hloop (show (a, a) ∈ Set.diagonal A from rfl), htest _ _ _ _, ?_, ?_,
      hnormal _ _⟩
    · intro a b c d hp
      exact hleft ▸ mem_leftProjection.mpr ⟨(c, d), hp⟩
    · intro a b c d hp
      exact hright ▸ mem_rightProjection.mpr ⟨(a, b), hp⟩
  have hfull (S : Set A) (hS : IsRestriction w S) : S = Set.univ :=
    Classical.byContradiction (noRestriction_of_card (Nat.card A) rfl hw h hconn hS)
  exact ⟨fun S hS => hfull S (Or.inl hS), fun S hS hne => hfull S (Or.inr ⟨hS, hne⟩)⟩

end TopicsUA.CSP.Bridges
