import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.FullDiagonal
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.TableProjections

/-! Transport along the constraint bridge graph and along incidence walks (BL03). -/

namespace TopicsUA.CSP.TableInstance

open UniversalAlgebra Bridges
open Bridges.FullDiagonalSpec (bridgeGraph hasReflexiveRowBridge)

universe s u v w

variable {V : Type v} {D : V → Type u} {n : ℕ}

private theorem bridge_inv {S : UniversalAlgebra.Signature.{s}} {A : Type u} {B : Type w}
    {M : Algebra S A} {N : Algebra S B} {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (h : IsBridge σ τ R) :
    IsBridge τ σ (SetRel.inv R) := by
  obtain ⟨hσ, hτ, hc, hs, hl, hr, ht⟩ := h
  have hleft : leftProjection (SetRel.inv R) = rightProjection R := by
    ext p
    rw [mem_leftProjection, mem_rightProjection]
    rfl
  have hright : rightProjection (SetRel.inv R) = leftProjection R := by
    ext p
    rw [mem_rightProjection, mem_leftProjection]
    rfl
  refine ⟨hτ, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · intro op a ha
    exact hc op (fun i => ((a i).2, (a i).1)) ha
  · intro _ _ _ _ _ _ _ _ hb hb' ha ha' hp
    exact hs ha ha' hb hb' hp
  · change congruenceGraph τ ⊂ leftProjection (SetRel.inv R)
    rwa [hleft]
  · change congruenceGraph σ ⊂ rightProjection (SetRel.inv R)
    rwa [hright]
  · intro p q hp
    exact (ht q p hp).symm

private theorem hasReflexiveRowBridge_symm {f : DomainOperations D n} {I : TableInstance D}
    {k l : I.Index} (h : hasReflexiveRowBridge f I k l) : hasReflexiveRowBridge f I l k := by
  obtain ⟨x, hk, hl, σ, τ, R, hσ, hτ, hR, hd⟩ := h
  refine ⟨x, hl, hk, τ, σ, SetRel.inv R, hτ, hσ, bridge_inv hR, ?_⟩
  rintro ⟨a, b⟩ hab
  change a = b at hab
  subst b
  exact hd (show (a, a) ∈ Set.diagonal _ from rfl)

private theorem bridgeGraph_adj (f : DomainOperations D n) (I : TableInstance D)
    (k l : I.Index) : (bridgeGraph f I).Adj k l ↔ k ≠ l ∧ hasReflexiveRowBridge f I k l :=
  ⟨fun ⟨hne, h⟩ => ⟨hne, h.elim id hasReflexiveRowBridge_symm⟩,
    fun ⟨hne, h⟩ => ⟨hne, Or.inl h⟩⟩

private theorem diagonal_mem_comp {A : Type u} {B : Type v} {C : Type w}
    {R : Set ((A × A) × (B × B))} {T : Set ((B × B) × (C × C))}
    {a : A} {b : B} {c : C} (hab : (a, b) ∈ diagonal R) (hbc : (b, c) ∈ diagonal T) :
    (a, c) ∈ diagonal (SetRel.comp R T) :=
  ⟨(b, b), hab, hbc⟩

private theorem diagonal_refl {A : Type u} {R : Set ((A × A) × (A × A))}
    (h : IsReflexive R) (a : A) : (a, a) ∈ diagonal R :=
  h (show (a, a) ∈ Set.diagonal A from rfl)

-- Reflexivity lets every pair already covered survive the next composition.
private theorem fullDiagonal_of_pairs {S : UniversalAlgebra.Signature.{s}} {A : Type u}
    {M : Algebra S A} {σ : Congruence M} [Finite A] (hσ : IsIrreducible σ)
    (hpair : ∀ p : A × A, ∃ R, IsBridge σ σ R ∧ IsReflexive R ∧ p ∈ diagonal R) :
    ∃ R, IsBridge σ σ R ∧ HasFullDiagonal R := by
  classical
  let := Fintype.ofFinite (A × A)
  have cover (s : Finset (A × A)) :
      ∃ R, IsBridge σ σ R ∧ IsReflexive R ∧ ∀ p ∈ s, p ∈ diagonal R := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨U, hU⟩ := hσ.2
      obtain ⟨hR, hr⟩ := IsLeastExtension.reflexiveSelfBridge hU
      exact ⟨extensionSelfBridge σ U, hR, hr, by simp⟩
    | insert p s _ ih =>
      obtain ⟨R, hR, hr, hsd⟩ := ih
      obtain ⟨T, hT, ht, hpd⟩ := hpair p
      refine ⟨SetRel.comp R T, (hR.comp_with_diagonal hT hσ).1, ?_, ?_⟩
      · rintro ⟨a, b⟩ hab
        change a = b at hab
        subst b
        exact diagonal_mem_comp (diagonal_refl hr a) (diagonal_refl ht a)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact diagonal_mem_comp (diagonal_refl hr q.1) hpd
        · exact diagonal_mem_comp (hsd q hqs) (diagonal_refl ht q.2)
  obtain ⟨R, hR, _, hdiag⟩ := cover Finset.univ
  exact ⟨R, hR, Set.eq_univ_of_forall fun p => hdiag p (Finset.mem_univ p)⟩

section Rows

variable (f : DomainOperations D n) (I : TableInstance D)
variable (hcycle : I.CycleConsistent)
variable (hcrit : ∀ k : I.Index, (I.table k).Critical (domainAlgebras f))
variable (hrect : ∀ (k : I.Index) (i : (I.table k).scope), (I.table k).RectangularAt i)

private def rowAt (k : I.Index) {x : V} (hx : x ∈ (I.table k).scope) :
    Congruence (domainAlgebras f x) :=
  (I.table k).rowCongruence (domainAlgebras f) ⟨x, hx⟩
    (hcrit k).1 (hcycle.1 k) (hrect k ⟨x, hx⟩)

local notation "θ" => rowAt f I hcycle hcrit hrect

private theorem rowAt_eq (k : I.Index) {x : V} (hx : x ∈ (I.table k).scope)
    (σ : Congruence (domainAlgebras f x))
    (hσ : ∀ a b, σ a b ↔ (I.table k).sameColumn ⟨x, hx⟩ a b) :
    σ = θ k hx :=
  Congruence.ext hσ

variable [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
variable (hwnu : SpecialWNUFamily f)
variable (hdummy : ∀ (k : I.Index) (i : (I.table k).scope), ¬ (I.table k).Dummy i)

include hwnu hdummy in
private theorem rowAt_irreducible (k : I.Index) {x : V} (hx : x ∈ (I.table k).scope) :
    IsIrreducible (θ k hx) := by
  obtain ⟨σ, hσ, hirr⟩ := (I.table k).rowCongruences_irreducible f hwnu (hcrit k)
    (hcycle.1 k) (hrect k) (hdummy k) ⟨x, hx⟩
  simpa only [rowAt_eq f I hcycle hcrit hrect k hx σ hσ] using hirr

include hwnu hdummy in
private theorem step_bridge {x y : V} (e : I.Step x y) :
    ∃ R, IsBridge (θ e.index e.left) (θ e.index e.right) R ∧
      ∀ ⦃a b⦄, e.rel a b → (a, b) ∈ diagonal R := by
  classical
  by_cases hxy : x = y
  · subst y
    obtain ⟨U, hU⟩ := (rowAt_irreducible f I hcycle hcrit hrect hwnu hdummy e.index e.left).2
    obtain ⟨hR, hdiag⟩ := IsLeastExtension.reflexiveSelfBridge hU
    refine ⟨_, hR, ?_⟩
    intro a b hab
    have he := (e.rel_self (hcycle.1 e.index) a b).mp hab
    subst b
    exact diagonal_refl hdiag a
  · have hij : (⟨x, e.left⟩ : (I.table e.index).scope) ≠ ⟨y, e.right⟩ :=
      fun h => hxy (congrArg Subtype.val h)
    obtain ⟨R, hR, hdiag⟩ := (I.table e.index).exists_rowCongruence_bridge
      (domainAlgebras f) (hcrit e.index) (hcycle.1 e.index)
      (hrect e.index _) (hrect e.index _) (hdummy e.index _) (hdummy e.index _) hij
    refine ⟨R, hR, ?_⟩
    intro a b hab
    rw [hdiag]
    exact hab

omit [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)] in
include hcycle hcrit hrect in
private theorem adj_bridge {k l : I.Index} (h : (bridgeGraph f I).Adj k l) :
    ∃ (x : V) (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope)
      (R : Set ((D x × D x) × (D x × D x))),
      IsBridge (θ k hk) (θ l hl) R ∧ IsReflexive R := by
  obtain ⟨x, hk, hl, σ, τ, R, hσ, hτ, hR, hd⟩ := ((bridgeGraph_adj f I k l).mp h).2
  rw [rowAt_eq f I hcycle hcrit hrect k hk σ hσ,
      rowAt_eq f I hcycle hcrit hrect l hl τ hτ] at hR
  exact ⟨x, hk, hl, R, hR, hd⟩

include hwnu hdummy in
private theorem bridge_of_graph_walk {k l : I.Index} (p : (bridgeGraph f I).Walk k l) :
    ∀ {x y : V} (hx : x ∈ (I.table k).scope) (hy : y ∈ (I.table l).scope),
      ∃ (q : I.Walk x y) (R : Set ((D x × D x) × (D y × D y))),
         IsBridge (θ k hx) (θ l hy) R ∧
        ∀ ⦃a b⦄, q.rel a b → (a, b) ∈ diagonal R := by
  induction p with
  | @nil k =>
    intro x y hx hy
    let e : I.Step x y := ⟨k, hx, hy⟩
    obtain ⟨R, hR, hdiag⟩ := step_bridge f I hcycle hcrit hrect hwnu hdummy e
    refine ⟨.cons e .nil, R, hR, ?_⟩
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := (Walk.rel_cons e .nil a b).mp hab
    change c = b at hcb
    subst b
    exact hdiag hac
  | @cons k m l h _ ih =>
    intro x y hx hy
    obtain ⟨z, hk, hm, R, hR, hdiagR⟩ := adj_bridge f I hcycle hcrit hrect h
    let e : I.Step x z := ⟨k, hx, hk⟩
    obtain ⟨T, hT, hdiagT⟩ := step_bridge f I hcycle hcrit hrect hwnu hdummy e
    obtain ⟨q, U, hU, hdiagU⟩ := ih hm hy
    have hk' := rowAt_irreducible f I hcycle hcrit hrect hwnu hdummy k hk
    have hm' := rowAt_irreducible f I hcycle hcrit hrect hwnu hdummy m hm
    have hTR := (hT.comp_with_diagonal hR hk').1
    refine ⟨.cons e q, _, (hTR.comp_with_diagonal hU hm').1, ?_⟩
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := (Walk.rel_cons e q a b).mp hab
    exact diagonal_mem_comp (diagonal_mem_comp (hdiagT hac) (diagonal_refl hdiagR c))
      (hdiagU hcb)

variable (hconn : (bridgeGraph f I).Connected)

include hwnu hdummy hconn in
private theorem reflexive_bridge_at {k l : I.Index} {x : V}
    (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope) :
    ∃ R, IsBridge (θ k hk) (θ l hl) R ∧ IsReflexive R := by
  obtain ⟨p⟩ := hconn.preconnected k l
  obtain ⟨q, R, hR, hdiag⟩ := bridge_of_graph_walk f I hcycle hcrit hrect hwnu hdummy p hk hl
  refine ⟨R, hR, ?_⟩
  rintro ⟨a, b⟩ hab
  change a = b at hab
  subst b
  exact hdiag (hcycle.2 x q a)

include hwnu hdummy hconn in
private theorem bridge_of_walk {x y : V} (p : I.Walk x y) :
    ∀ {k l : I.Index} (hx : x ∈ (I.table k).scope) (hy : y ∈ (I.table l).scope),
      ∃ R, IsBridge (θ k hx) (θ l hy) R ∧
        ∀ ⦃a b⦄, p.rel a b → (a, b) ∈ diagonal R := by
  induction p with
  | nil =>
    intro k l hx hy
    obtain ⟨R, hR, hdiag⟩ := reflexive_bridge_at f I hcycle hcrit hrect hwnu hdummy hconn hx hy
    refine ⟨R, hR, ?_⟩
    intro a b hab
    change a = b at hab
    subst b
    exact diagonal_refl hdiag a
  | cons e p ih =>
    intro k l hx hy
    obtain ⟨R, hR, hdiagR⟩ :=
      reflexive_bridge_at f I hcycle hcrit hrect hwnu hdummy hconn hx e.left
    obtain ⟨T, hT, hdiagT⟩ := step_bridge f I hcycle hcrit hrect hwnu hdummy e
    obtain ⟨U, hU, hdiagU⟩ := ih e.right hy
    have hleft := rowAt_irreducible f I hcycle hcrit hrect hwnu hdummy e.index e.left
    have hright := rowAt_irreducible f I hcycle hcrit hrect hwnu hdummy e.index e.right
    have hRT := (hR.comp_with_diagonal hT hleft).1
    refine ⟨_, (hRT.comp_with_diagonal hU hright).1, ?_⟩
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := (Walk.rel_cons e p a b).mp hab
    exact diagonal_mem_comp (diagonal_mem_comp (diagonal_refl hdiagR a) (hdiagT hac))
      (hdiagU hcb)

end Rows

/-- In a cycle-consistent, linked instance of critical rectangular tables with
no dummy coordinates, connectivity of the bridge graph gives a full-diagonal
self-bridge at every row congruence. -/
theorem exists_fullDiagonal_rowSelfBridge
    [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (I : TableInstance D)
    (hwnu : SpecialWNUFamily f) (hcycle : I.CycleConsistent) (hlinked : I.Linked)
    (hcrit : ∀ k : I.Index, (I.table k).Critical (domainAlgebras f))
    (hrect : ∀ (k : I.Index) (i : (I.table k).scope), (I.table k).RectangularAt i)
    (hdummy : ∀ (k : I.Index) (i : (I.table k).scope), ¬ (I.table k).Dummy i)
    (hconn : (Bridges.FullDiagonalSpec.bridgeGraph f I).Connected)
    (k : I.Index) (i : (I.table k).scope) :
    ∃ (σ : Congruence (domainAlgebras f i.val))
      (R : Set ((D i.val × D i.val) × (D i.val × D i.val))),
      (∀ a b, σ a b ↔ (I.table k).sameColumn i a b) ∧
      IsBridge σ σ R ∧ HasFullDiagonal R := by
  let σ := rowAt f I hcycle hcrit hrect k i.property
  have hσ : IsIrreducible σ := rowAt_irreducible f I hcycle hcrit hrect hwnu hdummy k i.property
  suffices hex : ∃ R, IsBridge σ σ R ∧ HasFullDiagonal R by
    obtain ⟨R, hR, hfull⟩ := hex
    exact ⟨σ, R, fun _ _ => Iff.rfl, hR, hfull⟩
  apply fullDiagonal_of_pairs hσ
  rintro ⟨a, b⟩
  obtain ⟨p, hp⟩ := hlinked i.val a b
  obtain ⟨R, hR, hdiag⟩ :=
    bridge_of_walk f I hcycle hcrit hrect hwnu hdummy hconn p i.property i.property
  refine ⟨R, hR, ?_, hdiag hp⟩
  rintro ⟨c, d⟩ hcd
  change c = d at hcd
  subst d
  exact hdiag (hcycle.2 i.val p c)

end TopicsUA.CSP.TableInstance
