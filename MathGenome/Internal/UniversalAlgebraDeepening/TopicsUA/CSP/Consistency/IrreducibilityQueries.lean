import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.IrreducibilityQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.IrreducibilityQueries

open UniversalAlgebra
open IrreducibilityQueriesSpec
open TableInstance

set_option linter.unusedSectionVars false

universe u v
variable {V : Type v} {D : V → Type u}

abbrev run := @IrreducibilityQueriesSpec.run
abbrev pinQuery := @IrreducibilityQueriesSpec.pinQuery
abbrev failures := @IrreducibilityQueriesSpec.failures
abbrev failureRecords := @IrreducibilityQueriesSpec.failureRecords

private theorem transport_iff [∀ x, DecidableEq (D x)] {d : Nat}
    (T : ExplicitTable D) (i j : T.scope) (f : Label d (D i.val)) (g : Label d (D j.val))
    (hs : T.toTable.Subdirect) :
    transport T i j f = some g ↔ ∀ a b, T.toTable.binary i j a b → f a = g b := by
  let pairs := T.rows.image fun r => (r j, f (r i))
  let h : Label d (D j.val) := fun b =>
    (pairs.filter fun p => p.1 = b).sup Prod.snd
  change (if ∀ r ∈ T.rows, f (r i) = h (r j) then some h else none) = some g ↔ _
  constructor
  · split
    · intro he a b hab
      have e : h = g := Option.some.inj he
      obtain ⟨r, hr, eri, erj⟩ := hab
      simpa [e, eri, erj] using ‹∀ r ∈ T.rows, f (r i) = h (r j)› r hr
    · simp
  · intro hg
    have eq : h = g := by
      funext b
      obtain ⟨r, hr, hb⟩ := (T.toTable.subdirect_iff.mp hs) j b
      have existsPair : (pairs.filter fun p => p.1 = b).Nonempty :=
        ⟨(r j, f (r i)), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, hb⟩⟩
      calc
        h b = (pairs.filter fun p => p.1 = b).sup (fun _ => g b) := by
          apply Finset.sup_congr rfl
          intro p hp
          obtain ⟨hp, e⟩ := Finset.mem_filter.mp hp
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
          exact hg _ b ⟨t, ht, rfl, e⟩
        _ = g b := Finset.sup_const existsPair _
    have test : ∀ r ∈ T.rows, f (r i) = h (r j) :=
      fun r hr => eq.symm ▸ hg _ _ ⟨r, hr, rfl, rfl⟩
    rw [if_pos test, eq]

theorem transportCorrect : IrreducibilityQueriesSpec.transportCorrect := by
  intro V D _ d n w T i j f hs hc
  refine ⟨fun g => transport_iff T i j f g hs, ?_⟩
  intro g hg
  have he := (transport_iff T i j f g hs).mp hg
  have hl (a : D i.val) : ∃ b, T.toTable.binary i j a b := by
    obtain ⟨r, hr, ha⟩ := T.toTable.subdirect_iff.mp hs i a
    exact ⟨r j, r, hr, ha, rfl⟩
  have hr (b : D j.val) : ∃ a, T.toTable.binary i j a b := by
    obtain ⟨r, hr, hb⟩ := T.toTable.subdirect_iff.mp hs j b
    exact ⟨r i, r, hr, rfl, hb⟩
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro b ⟨b', rfl⟩
    obtain ⟨a, ha⟩ := hr b'
    exact ⟨a, he _ _ ha⟩
  · rintro a ⟨a', rfl⟩
    obtain ⟨b, h⟩ := hl a'
    exact ⟨b, (he _ _ h).symm⟩
  · intro hf b b' hh
    classical
    choose a ha using fun k => hr (b k)
    choose a' ha' using fun k => hr (b' k)
    have h₁ := T.toTable.binary_compatible (WalksSpec.domainAlgebras w) hc i j ()
      (fun k => (a k, b k)) ha
    have h₂ := T.toTable.binary_compatible (WalksSpec.domainAlgebras w) hc i j ()
      (fun k => (a' k, b' k)) ha'
    calc
      g (w j.val b) = f (w i.val a) := (he _ _ h₁).symm
      _ = f (w i.val a') := hf _ _ (fun k => (he _ _ (ha k)).trans
        ((hh k).trans (he _ _ (ha' k)).symm))
      _ = g (w j.val b') := he _ _ h₂

variable [DecidableEq V] [∀ x, DecidableEq (D x)]

private theorem explicit_solution_iff (tables : List (ExplicitTable D)) (a : ∀ x, D x) :
    a ∈ (explicitTableInstance tables).solutions ↔
    ∀ T ∈ tables, (fun i : T.scope => a i.val) ∈ T.rows := by
  rw [TableInstance.mem_solutions_iff]
  simp [explicitTableInstance, Table.holdsSpec, ExplicitTable.toTable]

private theorem holds_projectTable (U : Finset V) (T : ExplicitTable D)
    (a : ∀ x : U, D x.val) :
    (fun i : (projectTable U T).scope => a i.val) ∈ (projectTable U T).rows ↔
      ∃ r ∈ T.rows, ∀ x : U, (hx : x.val ∈ T.scope) → r ⟨x.val, hx⟩ = a x := by
  change (fun i : T.scope.subtype (· ∈ U) => a i.val) ∈
    T.rows.image (fun r (i : T.scope.subtype (· ∈ U)) => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, fun x hx => congrFun he ⟨x, Finset.mem_subtype.mpr hx⟩⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, funext fun i => he i.val (Finset.mem_subtype.mp i.property)⟩

private theorem projection_solution_iff (U : Finset V) (tables : List (ExplicitTable D))
    (a : ∀ x : U, D x.val) :
    a ∈ (projection U tables).solutions ↔
    ∀ T ∈ tables, ∃ r ∈ T.rows, ∀ x : U, (hx : x.val ∈ T.scope) → r ⟨x.val, hx⟩ = a x := by
  change a ∈ (explicitTableInstance (tables.map (projectTable U))).solutions ↔ _
  rw [explicit_solution_iff]
  simp only [List.forall_mem_map, holds_projectTable]

theorem projectSound : IrreducibilityQueriesSpec.projectSound := by
  intro V D _ _ tables U a ha
  apply (projection_solution_iff U tables _).mpr
  intro T ht
  exact ⟨fun i => a i.val, (explicit_solution_iff tables a).mp ha T ht, fun _ _ => rfl⟩

private theorem query_solvable_iff (q : Query D) :
    q.Solvable ↔ ∃ a ∈ (explicitTableInstance q.tables).solutions, ∀ x, a x ∈ q.caps x :=
  (explicitTableInstance q.tables).cap_solvable_iff _

theorem singletonQueries : IrreducibilityQueriesSpec.singletonQueries := by
  intro V D _ q oracle h
  classical
  rw [Query.reply, if_pos h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    query_solvable_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hn, ht⟩
    classical
    choose a ha using hn
    refine ⟨a, (explicit_solution_iff q.tables a).mpr ?_, ha⟩
    intro T hT
    obtain ⟨r, hr⟩ := ht T hT
    rw [Query.Rows, Finset.mem_filter] at hr
    have eq : r = fun i : T.scope => a i.val := by
      funext i
      exact Finset.card_le_one.mp (h i.val) _ (hr.2 i) _ (ha i.val)
    exact eq ▸ hr.1
  · rintro ⟨a, ha, hc⟩
    refine ⟨fun x => ⟨a x, hc x⟩, fun T hT => ⟨fun i => a i.val, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨(explicit_solution_iff q.tables a).mp ha T hT, fun i => hc i.val⟩

private theorem mem_reached [Fintype V] {d : Nat} {s : Labels D d} {x : V} :
    x ∈ reached s ↔ ∃ f, s x = some f := by
  simp [reached, Option.isSome_iff_exists]

private theorem lookup_map {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (s : Labels D d) (x : V) :
    lookupLabels (vars.map fun y => (⟨y, s y⟩ : Σ y, Option (Label d (D y)))) x = s x := by
  unfold lookupLabels
  rw [List.findSome?_map]
  let F : V → Option (Option (Label d (D x))) :=
    fun y => if h : y = x then some (h ▸ s y) else none
  change (vars.findSome? F).join = _
  cases e : vars.findSome? F with
  | none =>
    have hc := List.findSome?_eq_none_iff.mp e x (hv x)
    simp [F] at hc
  | some f =>
    obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some e
    by_cases hxy : y = x
    · subst y
      simpa [F] using hy.symm
    · simp [F, hxy] at hy

private theorem stages_zero {d : Nat} {vars : List V} (hv : ∀ x, x ∈ vars)
    (tables : List (ExplicitTable D)) (seed : Run D d) (y : V) :
    stages vars tables seed 0 y = initialLabel seed y :=
  lookup_map hv (initialLabel seed) y

private theorem stages_succ {d : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (seed : Run D d) (k : Nat) :
    stages vars tables seed (k+1) = round vars tables (stages vars tables seed k) := rfl

private theorem round_eq {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D)) (s : Labels D d) (x : V) :
    round vars tables s x = nextLabel vars tables s x :=
  lookup_map hv (nextLabel vars tables s) x

private theorem round_extends [Fintype V] {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D)) (s : Labels D d)
    {x : V} {f : Label d (D x)} (h : s x = some f) :
    round vars tables s x = some f := by
  rw [round_eq hv, nextLabel, h]
  rfl

private theorem inherit_stage [Fintype V] {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D)) (seed : Run D d)
    {i j : Nat} (hij : i ≤ j) {x : V} {f : Label d (D x)}
    (hi : stages vars tables seed i x = some f) :
    stages vars tables seed j x = some f := by
  induction hij with
  | refl => exact hi
  | step _ ih => exact round_extends hv tables _ ih

private theorem tableAt_mem (tables : List (ExplicitTable D))
    (k : (explicitTableInstance tables).Index) :
    ∃ T ∈ tables, (explicitTableInstance tables).table k = T.toTable := by
  obtain ⟨T, hT, he⟩ := List.mem_map.mp (List.get_mem (explicitTableInstance tables).constraints k)
  exact ⟨T, hT, he.symm⟩

private theorem carries_append {I : TableInstance D} {d : Nat} {x y z : V}
    {p : I.Walk x y} {q : I.Walk y z} {f : Label d (D x)} {g : Label d (D y)}
    {h : Label d (D z)} (hp : WalkCarries p f g) (hq : WalkCarries q g h) :
    WalkCarries (p.append q) f h := by
  intro a c hac
  obtain ⟨b, hab, hbc⟩ := (p.rel_append q a c).mp hac
  exact (hp _ _ hab).trans (hq _ _ hbc)

private theorem carries_unique {I : TableInstance D} (hc : I.CycleConsistent)
    {d : Nat} {x y : V} {p q : I.Walk x y} {f : Label d (D x)} {g h : Label d (D y)}
    (hp : WalkCarries p f g) (hq : WalkCarries q f h) : g = h := by
  funext b
  obtain ⟨a, ha, hb⟩ := (p.reverse.rel_append q b b).mp (hc.2 y (p.reverse.append q) b)
  exact (hp _ _ ((p.rel_reverse a b).mp ha)).symm.trans (hq _ _ hb)

private theorem exists_table_index (tables : List (ExplicitTable D)) {T : ExplicitTable D}
    (hT : T ∈ tables) :
    ∃ k : (explicitTableInstance tables).Index,
      (explicitTableInstance tables).table k = T.toTable := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_map.mpr ⟨T, hT, rfl⟩)
  exact ⟨i, hi⟩

private theorem oneStep_carries {I : TableInstance D} {d : Nat} {x y : V} (e : I.Step x y)
    {f : Label d (D x)} {g : Label d (D y)}
    (h : ∀ a b, e.rel a b → f a = g b) : WalkCarries (.cons e .nil) f g := by
  rintro a b ⟨c, hc, rfl⟩
  exact h a c hc

private theorem nextLabel_source {d : Nat} {vars : List V}
    {tables : List (ExplicitTable D)} {s : Labels D d} {y : V} {g : Label d (D y)}
    (hy : s y = none) (h : nextLabel vars tables s y = some g) :
    ∃ x ∈ vars, ∃ T ∈ tables, ∃ (hx : x ∈ T.scope) (hy : y ∈ T.scope)
      (f : Label d (D x)), s x = some f ∧ transport T ⟨x, hx⟩ ⟨y, hy⟩ f = some g := by
  rw [nextLabel, hy] at h
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨T, hT, h⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨x, hx, T, hT, ?_⟩
  unfold tryEdge at h
  split at h
  next hx =>
    split at h
    next hy =>
      cases e : s x with
      | none => simp [e] at h
      | some f => exact ⟨hx, hy, f, rfl, by simpa [e] using h⟩
    next => contradiction
  next => contradiction

private theorem mem_starts [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    {w : DomainOperations D n} {seed : Run D d} :
    seed ∈ starts w ↔ Proper seed.2 ∧ Preserved (w seed.1) seed.2 ∧
      ∀ g ∈ candidates (w seed.1), Refines seed.2 g → Refines g seed.2 := by
  simp [starts, maximalSeeds, candidates, and_assoc]

private theorem binary_table_eq {T U : Table D} (e : T = U) {x y : V}
    (hx : x ∈ T.scope) (hy : y ∈ T.scope) (a : D x) (b : D y) :
    T.binary ⟨x, hx⟩ ⟨y, hy⟩ a b ↔ U.binary ⟨x, e ▸ hx⟩ ⟨y, e ▸ hy⟩ a b := by
  subst U
  rfl

private theorem stages_labels [Fintype V] {d n : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (hc : (explicitTableInstance tables).CycleConsistent)
    (hT : (explicitTableInstance tables).Compatible (WalksSpec.domainAlgebras w))
    (seed : Run D d) (hseed : Preserved (w seed.1) seed.2) (i : Nat)
    {y : V} {g : Label d (D y)} (h : stages vars tables seed i y = some g) :
    (∃ p : (explicitTableInstance tables).Walk seed.1 y, WalkCarries p seed.2 g) ∧
    Set.range g = Set.range seed.2 ∧ Preserved (w y) g := by
  induction i generalizing y with
  | zero =>
    rw [stages_zero hv, initialLabel] at h
    split at h
    next e =>
      subst y
      cases Option.some.inj h
      exact ⟨⟨.nil, fun _ _ hab => congrArg seed.2 hab⟩, rfl, hseed⟩
    next => contradiction
  | succ i ih =>
    rw [stages_succ, round_eq hv] at h
    cases e : stages vars tables seed i y with
    | some f =>
      rw [nextLabel, e] at h
      cases Option.some.inj h
      exact ih e
    | none =>
      obtain ⟨x, _, T, hTmem, hx, hy, f, hf, hfg⟩ := nextLabel_source e h
      obtain ⟨⟨p, hp⟩, he, hpr⟩ := ih hf
      obtain ⟨k, hk⟩ := exists_table_index tables hTmem
      have hsub : T.toTable.Subdirect := hk ▸ hc.1 k
      have hcomp : T.toTable.Compatible (WalksSpec.domainAlgebras w) := hk ▸ hT k
      let edge : (explicitTableInstance tables).Step x y :=
        ⟨k, hk.symm ▸ hx, hk.symm ▸ hy⟩
      have erel (a : D x) (b : D y) (hr : edge.rel a b) : f a = g b := by
        apply (transport_iff T ⟨x, hx⟩ ⟨y, hy⟩ f g hsub).mp hfg a b
        exact (binary_table_eq hk edge.left edge.right a b).mp hr
      obtain ⟨hrange, hclosed⟩ := (transportCorrect w T ⟨x, hx⟩ ⟨y, hy⟩ f hsub hcomp).2 g hfg
      exact ⟨⟨_, carries_append hp (oneStep_carries edge erel)⟩, hrange.trans he, hclosed hpr⟩


private theorem seed_label {d : Nat} {vars : List V} (hv : ∀ x, x ∈ vars)
    (tables : List (ExplicitTable D)) (seed : Run D d) :
    stages vars tables seed 0 seed.1 = some seed.2 := by
  simp [stages_zero hv, initialLabel]

private theorem stages_solution_label [Fintype V] {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D))
    (hc : (explicitTableInstance tables).ArcConsistent)
    (seed : Run D d) (U : Finset V) (hs : seed.1 ∈ U)
    (a : ∀ x : U, D x.val) (ha : a ∈ (projection U tables).solutions)
    (k : Nat) (hU : reached (stages vars tables seed k) ⊆ U)
    {y : V} {g : Label d (D y)} (h : stages vars tables seed k y = some g) :
    g (a ⟨y, hU (mem_reached.mpr ⟨g, h⟩)⟩) = seed.2 (a ⟨seed.1, hs⟩) := by
  have hproj := (projection_solution_iff U tables a).mp ha
  induction k generalizing y with
  | zero =>
    rw [stages_zero hv, initialLabel] at h
    split at h
    next e =>
      subst y
      cases Option.some.inj h
      rfl
    next => contradiction
  | succ k ih =>
    have hmono : reached (stages vars tables seed k) ⊆ U := by
      intro x hx
      obtain ⟨f, hf⟩ := mem_reached.mp hx
      exact hU (mem_reached.mpr ⟨f, round_extends hv tables _ hf⟩)
    have hnext : nextLabel vars tables (stages vars tables seed k) y = some g := by
      simpa only [stages_succ, round_eq hv] using h
    cases he : stages vars tables seed k y with
    | some f =>
      rw [nextLabel, he] at hnext
      cases Option.some.inj hnext
      exact ih hmono he
    | none =>
      obtain ⟨x, _, T, hm, hx, hy, f, hf, hfg⟩ := nextLabel_source he hnext
      obtain ⟨j, hj⟩ := exists_table_index tables hm
      have hsub : T.toTable.Subdirect := hj ▸ hc j
      let x' : U := ⟨x, hmono (mem_reached.mpr ⟨f, hf⟩)⟩
      let y' : U := ⟨y, hU (mem_reached.mpr ⟨g, h⟩)⟩
      obtain ⟨r, hr, hrow⟩ := hproj T hm
      have hedge : T.toTable.binary ⟨x, hx⟩ ⟨y, hy⟩ (a x') (a y') :=
        ⟨r, hr, hrow x' hx, hrow y' hy⟩
      exact ((transport_iff T ⟨x, hx⟩ ⟨y, hy⟩ f g hsub).mp hfg _ _ hedge).symm.trans
        (ih hmono hf)

private theorem projected_labels_agree [Fintype V] {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D))
    (hc : (explicitTableInstance tables).ArcConsistent) (seed : Run D d)
    (x y : reached (run vars tables seed)) (a : ∀ z : reached (run vars tables seed), D z.val)
    (ha : a ∈ (projection (reached (run vars tables seed)) tables).solutions) :
    ((run vars tables seed y.val).map fun f => f (a y)) =
      ((run vars tables seed x.val).map fun f => f (a x)) := by
  have hs : seed.1 ∈ reached (run vars tables seed) :=
    mem_reached.mpr ⟨seed.2, inherit_stage hv tables seed (Nat.zero_le _) (seed_label hv tables seed)⟩
  obtain ⟨fx, hfx⟩ := mem_reached.mp x.property
  obtain ⟨fy, hfy⟩ := mem_reached.mp y.property
  rw [hfx, hfy]
  have hx := stages_solution_label hv tables hc seed _ hs a ha vars.length (fun _ h => h) hfx
  have hy := stages_solution_label hv tables hc seed _ hs a ha vars.length (fun _ h => h) hfy
  exact congrArg some (hy.trans hx.symm)

private theorem pin_cap_self [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (s : Labels D d) (tables : List (ExplicitTable D)) (x : reached s) (a b : D x.val) :
    b ∈ (pinQuery s tables x a).caps x ↔ b = a := by
  rw [show (pinQuery s tables x a).caps x = {a} from by
    exact dite_eq_left rfl]
  exact Finset.mem_singleton

private theorem pin_cap_other [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (s : Labels D d) (tables : List (ExplicitTable D)) (x y : reached s)
    (a : D x.val) (b : D y.val) (h : x ≠ y) :
    b ∈ (pinQuery s tables x a).caps y ↔
      (s y.val).map (fun f => f b) = (s x.val).map (fun f => f a) := by
  rw [show (pinQuery s tables x a).caps y =
    Finset.univ.filter (fun b => (s y.val).map (fun f => f b) = (s x.val).map (fun f => f a)) from
    dif_neg h]
  simp

theorem projectedSolutionCaps : IrreducibilityQueriesSpec.projectedSolutionCaps := by
  intro V D _ _ _ _ d n vars tables w r h seed _
  dsimp only
  intro x a ha y
  obtain ⟨_, hv, _, _, _, _, _, hc, _, _, _⟩ := h
  by_cases e : x = y
  · subst y
    exact (pin_cap_self _ _ _ _ _).mpr rfl
  · exact (pin_cap_other _ _ _ _ _ _ e).mpr (projected_labels_agree hv tables hc.1 seed x y a ha)

private theorem pin_solution [Fintype V] [∀ x, Fintype (D x)] {d : Nat} {vars : List V}
    (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D))
    (hc : (explicitTableInstance tables).ArcConsistent) (seed : Run D d)
    (x : reached (run vars tables seed)) (a : D x.val) :
    (pinQuery (run vars tables seed) tables x a).Solvable ↔
      a ∈ (projection (reached (run vars tables seed)) tables).solutionUnary x := by
  rw [query_solvable_iff]
  constructor
  · rintro ⟨b, hb, hbcap⟩
    refine ⟨b, hb, ?_⟩
    exact (pin_cap_self _ _ _ _ _).mp (hbcap x)
  · rintro ⟨b, hb, hbx⟩
    refine ⟨b, hb, ?_⟩
    intro y
    by_cases e : x = y
    · subst y
      exact (pin_cap_self _ _ _ _ _).mpr hbx
    · have he := projected_labels_agree hv tables hc seed x y b hb
      rw [hbx] at he
      exact (pin_cap_other _ _ _ _ _ _ e).mpr he

theorem pinProjection : IrreducibilityQueriesSpec.pinProjection := by
  intro V D _ _ _ _ d n vars tables w r h seed _ x a
  have hp := pin_solution h.2.1 tables h.2.2.2.2.2.2.2.1.1 seed x a
  refine ⟨hp, ?_⟩
  rintro ⟨b, hb, e⟩
  exact hp.mpr ⟨fun y => b y.val, projectSound tables _ b hb, e⟩

private theorem range_proper {X Y : Type u} {d : Nat} {f : Label d X} {g : Label d Y}
    (hr : Set.range g = Set.range f) (hp : Proper f) : Proper g := by
  obtain ⟨x, y, hxy⟩ := hp
  obtain ⟨x', hx'⟩ : f x ∈ Set.range g := hr.symm ▸ Set.mem_range_self x
  obtain ⟨y', hy'⟩ : f y ∈ Set.range g := hr.symm ▸ Set.mem_range_self y
  exact ⟨x', y', fun e => hxy (hx'.symm.trans (e.trans hy'))⟩

theorem pathIndependentLabels : IrreducibilityQueriesSpec.pathIndependentLabels := by
  intro V D _ _ _ _ d n vars tables w r h seed hseed k y g hg
  obtain ⟨_, hv, _, _, _, _, _, hc, ht, _, _⟩ := h
  obtain ⟨hproper, hpreserved, _⟩ := mem_starts.mp hseed
  obtain ⟨⟨p, hp⟩, hrange, hpres⟩ := stages_labels hv tables w hc ht seed hpreserved k hg
  refine ⟨⟨p, hp⟩, fun q f hq => carries_unique hc hq hp, hrange, range_proper hrange hproper, ?_⟩
  exact ⟨⟨Setoid.ker g, fun _ => hpres⟩, fun _ _ => Iff.rfl⟩

private theorem exists_different_label {X : Type u} {d : Nat} {f : Label d X}
    (hf : Proper f) (l : Fin (d + 1)) : ∃ a, f a ≠ l := by
  obtain ⟨a, b, hab⟩ := hf
  by_cases e : f a = l
  · exact ⟨b, fun hb => hab (e.trans hb.symm)⟩
  · exact ⟨a, e⟩

private theorem card_lt_of_missing {X : Type u} [Fintype X] [DecidableEq X]
    (C : Finset X) {a : X} (h : a ∉ C) : C.card < Fintype.card X := by
  apply Finset.card_lt_card
  exact ⟨Finset.subset_univ _, fun hall => h (hall (Finset.mem_univ a))⟩

theorem smallerQueries : IrreducibilityQueriesSpec.smallerQueries := by
  intro V D _ _ _ _ d n vars tables w r h seed hseed x a
  dsimp only
  intro y
  obtain ⟨_, hv, _, _, _, _, _, hc, hcomp, _, _⟩ := h
  obtain ⟨hp, hpres, _⟩ := mem_starts.mp hseed
  obtain ⟨fx, hx⟩ := mem_reached.mp x.property
  obtain ⟨fy, hy⟩ := mem_reached.mp y.property
  have hxrange := (stages_labels hv tables w hc hcomp seed hpres vars.length hx).2.1
  have hyrange := (stages_labels hv tables w hc hcomp seed hpres vars.length hy).2.1
  by_cases e : x = y
  · subst y
    obtain ⟨b, hb⟩ := exists_different_label (range_proper hxrange hp) (fx a)
    refine ⟨⟨a, (pin_cap_self _ _ _ _ _).mpr rfl⟩, card_lt_of_missing _ (a := b) ?_⟩
    exact fun hm => hb (congrArg fx ((pin_cap_self _ _ _ _ _).mp hm))
  · obtain ⟨b, hb⟩ : fx a ∈ Set.range fy :=
      (hyrange.trans hxrange.symm).symm ▸ Set.mem_range_self a
    obtain ⟨c, hc⟩ := exists_different_label (range_proper hyrange hp) (fx a)
    refine ⟨⟨b, (pin_cap_other _ _ _ _ _ _ e).mpr ?_⟩,
      card_lt_of_missing _ (a := c) ?_⟩
    · rw [hx, hy]
      exact congrArg some hb
    · intro hm
      have he := (pin_cap_other _ _ _ _ _ _ e).mp hm
      rw [hx, hy] at he
      exact hc (Option.some.inj he)


theorem queryCapsCompatible : IrreducibilityQueriesSpec.queryCapsCompatible := by
  intro V D _ _ _ _ d n vars tables w r h seed hseed x a
  dsimp only
  intro y σ t ht
  obtain ⟨_, hv, _, _, _, hn, hW, hc, hcomp, _, _⟩ := h
  have idem (b : D y.val) : w y.val (fun _ => b) = b := (hW.2 y.val).1.2.1.2 b
  let q := pinQuery (run vars tables seed) tables x a
  change ∀ j : Fin n, t j ∈ q.caps y at ht
  change w y.val t ∈ q.caps y
  by_cases e : x = y
  · subst y
    have hcst : t = fun _ => a := funext fun j => (pin_cap_self _ _ _ _ _).mp (ht j)
    exact (pin_cap_self _ _ _ _ _).mpr ((congrArg (w x.val) hcst).trans (idem a))
  · obtain ⟨fx, hx⟩ := mem_reached.mp x.property
    obtain ⟨fy, hy⟩ := mem_reached.mp y.property
    have hl (j : Fin n) : fy (t j) = fx a := by
      have he := (pin_cap_other _ _ _ _ _ _ e).mp (ht j)
      rw [hx, hy] at he
      exact Option.some.inj he
    have hp := (stages_labels hv tables w hc hcomp seed (mem_starts.mp hseed).2.1 vars.length hy).2.2
    let j₀ : Fin n := ⟨0, by omega⟩
    have hk := hp t (fun _ => t j₀) (fun j => (hl j).trans (hl j₀).symm)
    rw [idem] at hk
    apply (pin_cap_other _ _ _ _ _ _ e).mpr
    rw [hx, hy]
    exact congrArg some (hk.trans (hl j₀))

private theorem card_eq_length [Fintype V] {vars : List V} (hn : vars.Nodup)
    (hv : ∀ x, x ∈ vars) : Fintype.card V = vars.length := by
  have h : vars.toFinset = Finset.univ := by
    ext x
    simp [hv x]
  rw [← Finset.card_univ, ← h, List.toFinset_card_of_nodup hn]

private theorem round_fixed [Fintype V] {d : Nat} {vars : List V}
    (hn : vars.Nodup) (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D))
    (seed : Run D d) :
    round vars tables (run vars tables seed) = run vars tables seed := by
  let s := stages vars tables seed
  have ss (k : Nat) : reached (s k) ⊆ reached (s (k+1)) := by
    intro x hx
    obtain ⟨f, hf⟩ := mem_reached.mp hx
    exact mem_reached.mpr ⟨f, round_extends hv tables _ hf⟩
  have ht (k : Nat) (eq : reached (s k) = reached (s (k+1))) : s k = s (k+1) := by
    funext x
    cases ex : s k x with
    | some f => exact (round_extends hv tables _ ex).symm
    | none =>
      cases en : s (k+1) x with
      | none => rfl
      | some f =>
        obtain ⟨g, hg⟩ := mem_reached.mp (eq.symm ▸ mem_reached.mpr ⟨f, en⟩)
        rw [ex] at hg
        contradiction
  have carry (k : Nat) : s k = s (k+1) → s (k+1) = s (k+2) :=
    congrArg (round vars tables)
  have grow (k : Nat) (hf : s k ≠ s (k+1)) :
      k + 1 ≤ (reached (s k)).card := by
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨seed.1, mem_reached.mpr ⟨_, seed_label hv tables seed⟩⟩
    | succ k ih =>
      have hne (eq : reached (s (k+1)) ⊆ reached (s k)) : False :=
        hf (carry k (ht k (Finset.Subset.antisymm (ss k) eq)))
      exact lt_of_le_of_lt (ih (fun h => hf (carry k h)))
        (Finset.card_lt_card ⟨ss k, hne⟩)
  by_contra h
  have hbig := grow vars.length (fun he => h he.symm)
  have hsmall : (reached (s vars.length)).card ≤ vars.length :=
    (Finset.card_le_univ _).trans_eq (card_eq_length hn hv)
  omega

private theorem closed_under_transport [Fintype V] {d : Nat} {vars : List V}
    (hn : vars.Nodup) (hv : ∀ x, x ∈ vars) (tables : List (ExplicitTable D)) (seed : Run D d)
    {x y : V} {T : ExplicitTable D} (hT : T ∈ tables)
    {i : x ∈ T.scope} {j : y ∈ T.scope} {f : Label d (D x)} {g : Label d (D y)}
    (hf : run vars tables seed x = some f) (hg : transport T ⟨x, i⟩ ⟨y, j⟩ f = some g) :
    ∃ g', run vars tables seed y = some g' := by
  let s := run vars tables seed
  cases h : s y with
  | some g' => exact ⟨g', rfl⟩
  | none =>
    exfalso
    have he : nextLabel vars tables s y = none := by
      rw [← round_eq hv, round_fixed hn hv]
      exact h
    rw [nextLabel, h] at he
    have hnone := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp he x (hv x)) T hT
    simp [tryEdge, i, j, hf, hg, s] at hnone


private theorem exists_maximal_seed {X : Type u} [Fintype X] [DecidableEq X]
    {d n : Nat} (w : (Fin n → X) → X) (hcard : Fintype.card X ≤ d)
    (θ : Congruence (OperationIdentitiesSpec.algebra w)) (hθ : ∃ a b, ¬ θ a b) :
    ∃ f : Label d X, f ∈ maximalSeeds w ∧ ∀ a b, θ a b → f a = f b := by
  classical
  let Q := Quotient θ.toSetoid
  letI : Fintype Q := Fintype.ofFinite Q
  have hq : Function.Surjective (Quotient.mk θ.toSetoid) := Quotient.mk_surjective
  have hqcard := (Fintype.card_le_of_surjective _ hq).trans hcard
  let f₀ : Label d X := fun a =>
    Fin.castLE (Nat.le_succ_of_le hqcard) (Fintype.equivFin Q (Quotient.mk θ.toSetoid a))
  have f₀_kernel (a b : X) : f₀ a = f₀ b ↔ θ a b := by
    constructor
    · intro e
      apply Quotient.exact
      apply (Fintype.equivFin Q).injective
      exact Fin.ext (congrArg (fun z : Fin (d + 1) => z.val) e)
    · intro h
      exact congrArg (fun q : Q => Fin.castLE (Nat.le_succ_of_le hqcard) (Fintype.equivFin Q q))
        (Quotient.sound h)
  have proper : Proper f₀ := by
    obtain ⟨a, b, hab⟩ := hθ
    exact ⟨a, b, fun e => hab ((f₀_kernel a b).mp e)⟩
  have preserved : Preserved w f₀ := by
    intro a b hh
    exact (f₀_kernel _ _).mpr
      (θ.compatible () a b (fun i => (f₀_kernel _ _).mp (hh i)))
  let pool := (candidates (d := d) w).filter fun g => Refines f₀ g
  let kernel (f : Label d X) := (Finset.univ : Finset (X × X)).filter
    fun p => f p.1 = f p.2
  have f₀_mem : f₀ ∈ pool := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, proper, preserved⟩,
      fun _ _ h => h⟩
  obtain ⟨f, hf, hmax⟩ := pool.exists_max_image (fun g => (kernel g).card) ⟨f₀, f₀_mem⟩
  obtain ⟨hfcan, hle⟩ := Finset.mem_filter.mp hf
  refine ⟨f, Finset.mem_filter.mpr ⟨hfcan, ?_⟩, fun a b h => hle a b ((f₀_kernel a b).mpr h)⟩
  intro g hgc hfg a b hab
  have hg := hmax g (Finset.mem_filter.mpr ⟨hgc, fun a b e => hfg a b (hle a b e)⟩)
  have hsub : kernel f ⊆ kernel g := by
    intro p hp
    simp only [kernel, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hfg _ _ hp
  have e := Finset.eq_of_subset_of_card_le hsub hg
  have hm : (a, b) ∈ kernel g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  have hm' : (a, b) ∈ kernel f := e.symm ▸ hm
  exact (Finset.mem_filter.mp hm').2

private def occurrence {I : TableInstance D} (J : I.ProjectionInstance)
    (k : J.toInstance.Index) : I.ProjectedOccurrence J.retained :=
  J.occurrences.get ⟨k.val, by simpa [ProjectionInstance.toInstanceSpec] using k.isLt⟩

private theorem occurrence_table {I : TableInstance D} (J : I.ProjectionInstance)
    (k : J.toInstance.Index) : J.toInstance.table k = (occurrence J k).table := by
  simp [TableInstance.table, ProjectionInstance.toInstanceSpec, occurrence, List.get_eq_getElem]

private theorem projected_binary {I : TableInstance D} {U : Finset V}
    (c : I.ProjectedOccurrence U) (x y : c.scope) (a : D x.val.val) (b : D y.val.val) :
    c.table.binary x y a b ↔
      (I.table c.parent).binary ⟨x.val.val, c.included x⟩ ⟨y.val.val, c.included y⟩ a b := by
  constructor
  · rintro ⟨r, ⟨t, ht, he⟩, hx, hy⟩
    exact ⟨t, ht, (he x).trans hx, (he y).trans hy⟩
  · rintro ⟨r, hr, hx, hy⟩
    exact ⟨(fun i => r ⟨i.val.val, c.included i⟩), ⟨r, hr, fun _ => rfl⟩, hx, hy⟩

private def liftStep {I : TableInstance D} (J : I.ProjectionInstance)
    {x y : J.retained} (e : J.toInstance.Step x y) : I.Step x.val y.val :=
  let c := occurrence J e.index
  ⟨c.parent, c.included ⟨x, (congrArg (fun T => x ∈ T.scope) (occurrence_table J e.index)).mp e.left⟩,
    c.included ⟨y, (congrArg (fun T => y ∈ T.scope) (occurrence_table J e.index)).mp e.right⟩⟩

private theorem liftStep_rel {I : TableInstance D} (J : I.ProjectionInstance)
    {x y : J.retained} (e : J.toInstance.Step x y) (a : D x.val) (b : D y.val) :
    e.rel a b ↔ (liftStep J e).rel a b :=
  (binary_table_eq (occurrence_table J e.index) e.left e.right a b).trans
    (projected_binary (occurrence J e.index) ⟨x, _⟩ ⟨y, _⟩ a b)

private def liftWalk {I : TableInstance D} (J : I.ProjectionInstance) {x y : J.retained} :
    J.toInstance.Walk x y → I.Walk x.val y.val
  | .nil => .nil
  | .cons e p => .cons (liftStep J e) (liftWalk J p)

private theorem liftWalk_rel {I : TableInstance D} (J : I.ProjectionInstance)
    {x y : J.retained} (p : J.toInstance.Walk x y) (a : D x.val) (b : D y.val) :
    p.rel a b ↔ (liftWalk J p).rel a b := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (∃ c, e.rel a c ∧ p.rel c b) ↔ ∃ c, (liftStep J e).rel a c ∧ (liftWalk J p).rel c b
    exact exists_congr fun c => (liftStep_rel J e a c).and (ih c b)

private theorem projection_cycle {I : TableInstance D} (J : I.ProjectionInstance)
    (hc : I.CycleConsistent) : J.toInstance.CycleConsistent := by
  refine ⟨?_, fun x p a => (liftWalk_rel J p a a).mpr (hc.2 x.val (liftWalk J p) a)⟩
  intro k
  rw [occurrence_table]
  let c := occurrence J k
  apply c.table.subdirect_iff.mpr
  intro x a
  obtain ⟨r, hr, he⟩ := (I.table c.parent).subdirect_iff.mp (hc.1 c.parent)
    ⟨x.val.val, c.included x⟩ a
  exact ⟨fun i => r ⟨i.val.val, c.included i⟩, ⟨r, hr, fun _ => rfl⟩, he⟩

private theorem projection_compatible {I : TableInstance D} (J : I.ProjectionInstance)
    {n : Nat} (w : DomainOperations D n) (hI : I.Compatible (WalksSpec.domainAlgebras w)) :
    J.toInstance.Compatible (WalksSpec.domainAlgebras (fun x : J.retained => w x.val)) := by
  intro k
  rw [occurrence_table]
  let c := occurrence J k
  intro σ t ht
  classical
  change ∀ j, ∃ r ∈ (I.table c.parent).rows, ∀ i : c.scope,
    r ⟨i.val.val, c.included i⟩ = t j i at ht
  choose r hr he using ht
  refine ⟨_, hI c.parent σ r hr, fun i => ?_⟩
  exact congrArg (w i.val.val) (funext fun j => he j i)

private theorem projection_parent_row (tables : List (ExplicitTable D)) (U : Finset V)
    (a : ∀ x : U, D x.val) (ha : a ∈ (projection U tables).solutions)
    (k : (explicitTableInstance tables).Index) :
    ∃ r ∈ ((explicitTableInstance tables).table k).rows,
      ∀ x : U, (hx : x.val ∈ ((explicitTableInstance tables).table k).scope) →
        r ⟨x.val, hx⟩ = a x := by
  let P (T : Table D) := ∃ r ∈ T.rows, ∀ x : U, (hx : x.val ∈ T.scope) → r ⟨x.val, hx⟩ = a x
  obtain ⟨T, hT, he⟩ := tableAt_mem tables k
  exact (congrArg P he).mpr ((projection_solution_iff U tables a).mp ha T hT)

private theorem restrict_to_witness (tables : List (ExplicitTable D)) (U : Finset V)
    (J : (explicitTableInstance tables).ProjectionInstance) (hU : J.retained ⊆ U)
    (a : ∀ x : U, D x.val) (ha : a ∈ (projection U tables).solutions) :
    (fun x : J.retained => a ⟨x.val, hU x.property⟩) ∈ J.toInstance.solutions := by
  intro k
  let c := occurrence J k
  change (J.toInstance.table k).holds _
  rw [occurrence_table]
  obtain ⟨r, hr, hrow⟩ := projection_parent_row tables U a ha c.parent
  exact ⟨r, hr, fun i => hrow ⟨i.val.val, hU i.val.property⟩ (c.included i)⟩


private theorem walk_backward {X : Type*} {G : SimpleGraph X} {P : X → Prop}
    {x y : X} (p : G.Walk y x) (h : P x) (step : ∀ a b, G.Adj a b → P b → P a) : P y := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact step _ _ e (ih h)

private theorem witness_reached [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    {vars : List V} (hn : vars.Nodup) (hv : ∀ x, x ∈ vars)
    (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (hc : (explicitTableInstance tables).CycleConsistent)
    (hcomp : (explicitTableInstance tables).Compatible (WalksSpec.domainAlgebras w))
    (J : (explicitTableInstance tables).ProjectionInstance)
    (hs : J.toInstance.ScopeConnected) (x : J.retained) (f : Label d (D x.val))
    (hf : Preserved (w x.val) f)
    (hclosed : ∀ a b, LinkedComponentsSpec.closedWalkRel J.toInstance x a b → f a = f b) :
    J.retained ⊆ reached (run vars tables (⟨x.val, f⟩ : Run D d)) := by
  classical
  let I := explicitTableInstance tables
  let K := J.toInstance
  let seed : Run D d := ⟨x.val, f⟩
  let s := run vars tables seed
  change K.scopeGraph.Connected at hs
  have hK := projection_cycle J hc
  have hback (y : J.retained) (b : D y.val) :
      ∃ a : D x.val, K.valueGraph.Reachable ⟨y, b⟩ ⟨x, a⟩ :=
    K.value_propagates (hs y x) hK.1 b
  choose pre hpre using hback
  let label (y : J.retained) (b : D y.val) := f (pre y b)
  have label_eq (y : J.retained) (b : D y.val) (a : D x.val)
      (hp : K.valueGraph.Reachable ⟨x, a⟩ ⟨y, b⟩) : f a = label y b :=
    hclosed _ _ ((K.value_reachable_iff x x a (pre y b)).mp (hp.trans (hpre y b)))
  have at_root : label x = f := funext fun b => (label_eq x b b SimpleGraph.Reachable.rfl).symm
  have edge_label {y z : J.retained} (e : K.Step y z) (a : D y.val) (b : D z.val)
      (hab : e.rel a b) : label y a = label z b := by
    apply label_eq z b (pre y a)
    exact (hpre y a).symm.trans ((K.value_reachable_iff y z a b).mpr ⟨.cons e .nil, b, hab, rfl⟩)
  have advance {y z : J.retained} (e : K.Step y z)
      (hy : s y.val = some (label y)) : s z.val = some (label z) := by
    let l := liftStep J e
    obtain ⟨T, hT, hTe⟩ := tableAt_mem tables l.index
    have heL : y.val ∈ T.scope := (congrArg (fun t => y.val ∈ t.scope) hTe).mp l.left
    have heR : z.val ∈ T.scope := (congrArg (fun t => z.val ∈ t.scope) hTe).mp l.right
    have hsub : T.toTable.Subdirect := hTe ▸ hc.1 l.index
    have hbinary (a : D y.val) (b : D z.val)
        (hab : T.toTable.binary ⟨y.val, heL⟩ ⟨z.val, heR⟩ a b) :
        label y a = label z b :=
      edge_label e a b ((liftStep_rel J e a b).mpr
        ((binary_table_eq hTe l.left l.right a b).mpr hab))
    have ht := (transport_iff T ⟨y.val, heL⟩ ⟨z.val, heR⟩ (label y) (label z) hsub).mpr hbinary
    obtain ⟨g, hg⟩ := closed_under_transport hn hv tables seed hT hy ht
    obtain ⟨⟨p, hp⟩, _⟩ := stages_labels hv tables w hc hcomp seed hf vars.length hy
    obtain ⟨⟨q, hq⟩, _⟩ := stages_labels hv tables w hc hcomp seed hf vars.length hg
    have eq := carries_unique hc hq (carries_append hp (oneStep_carries l fun a b hab =>
      edge_label e a b ((liftStep_rel J e a b).mpr hab)))
    exact eq ▸ hg
  have hroot : s x.val = some (label x) := by
    rw [at_root]
    exact inherit_stage hv tables seed (Nat.zero_le _) (seed_label hv tables seed)
  intro y hy
  obtain ⟨p⟩ := hs ⟨y, hy⟩ x
  have hy' := walk_backward (P := fun y => s y.val = some (label y)) p hroot (by
    rintro y z ⟨_, ⟨e⟩⟩ h
    exact advance e.reverse h)
  exact mem_reached.mpr ⟨_, hy'⟩

private theorem completeness [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (hall : ∀ (seed : Run D d), seed ∈ starts w →
      ∀ (x : reached (run vars tables seed)) (a : D x.val), (pinQuery (run vars tables seed) tables x a).Solvable) :
    (explicitTableInstance tables).Irreducible := by
  classical
  obtain ⟨hn, hv, _, hd, _, _, _, hc, hcomp, _, _⟩ := h
  intro J hs hnot
  let K := J.toInstance
  have nh : ∃ x : J.retained, ∃ a b : D x.val, ¬ LinkedComponentsSpec.closedWalkRel K x a b := by
    by_contra nh
    apply hnot
    intro x a b
    by_contra h
    exact nh ⟨x, a, b, h⟩
  obtain ⟨x, a, b, hab⟩ := nh
  haveI : ∀ y : J.retained, Finite (D y.val) := fun _ => inferInstance
  obtain ⟨θ, hθ⟩ := LinkedComponents.closedWalkCongruence K
    (WalksSpec.domainAlgebras (fun y : J.retained => w y.val)) x (projection_cycle J hc)
    (projection_compatible J w hcomp)
  obtain ⟨f, hf, hkernel⟩ := exists_maximal_seed (w x.val) (hd x.val) θ
    ⟨a, b, fun h => hab ((hθ a b).mp h)⟩
  let seed : Run D d := ⟨x.val, f⟩
  have hseed : seed ∈ starts w := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hf⟩
  have hU := witness_reached hn hv tables w hc hcomp J hs x f (mem_starts.mp hseed).2.1
    (fun a b h => hkernel a b ((hθ a b).mpr h))
  intro y c
  let y' : reached (run vars tables seed) := ⟨y.val, hU y.property⟩
  obtain ⟨b, hb, he⟩ := (pin_solution hv tables hc.1 seed y' c).mp (hall seed hseed y' c)
  exact ⟨fun z => b ⟨z.val, hU z.property⟩, restrict_to_witness tables _ J hU b hb, he⟩

private theorem reply_correct (q : Query D) (oracle : Query D → Bool)
    (horacle : ¬ q.singletonOnly → (oracle q = true ↔ q.Solvable)) :
    q.reply oracle = true ↔ q.Solvable := by
  by_cases h : q.singletonOnly
  · exact singletonQueries q oracle h
  · simpa only [Query.reply, ite_eq_right h] using horacle h

theorem pinReplyCorrect : IrreducibilityQueriesSpec.pinReplyCorrect := by
  intro V D _ _ _ _ d n vars tables w r h seed hseed x a oracle
  dsimp only
  intro horacle
  let q := pinQuery (run vars tables seed) tables x a
  exact (reply_correct q oracle horacle).trans
    (pinProjection vars tables w r h seed hseed x a).1

theorem checkCorrect : IrreducibilityQueriesSpec.checkCorrect := by
  intro V D _ _ _ _ d n vars tables w r h oracle horacle
  dsimp only
  constructor
  · intro p hp hab
    obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpi, _⟩ := Finset.mem_filter.mp hp
    have hseed : p.1 ∈ starts w := (Finset.mem_product.mp hpi).1
    dsimp only at hb
    split at hb
    next hm =>
      let x : reached (run vars tables p.1) := ⟨p.2.1, hm⟩
      have hsat := (pinProjection vars tables w r h p.1 hseed x p.2.2).2 hab
      have hreply := reply_correct (pinQuery (run vars tables p.1) tables x p.2.2)
        oracle (horacle p.1 hseed x p.2.2)
      rw [hreply.mpr hsat] at hb
      contradiction
    next => contradiction
  · intro hbad
    apply completeness vars tables w r h
    intro seed hseed x a
    let p : Pin D d := (seed, ⟨x.val, a⟩)
    have hin : p ∈ pins vars tables w :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hseed, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp x.property).2⟩
    apply (reply_correct _ oracle (horacle seed hseed x a)).mp
    cases he : (pinQuery (run vars tables seed) tables x a).reply oracle
    · exfalso
      have hf : p ∈ failures vars tables w oracle := Finset.mem_filter.mpr ⟨hin, by
        dsimp only
        rw [dite_eq_left x.property]
        exact he⟩
      simpa [hbad] using hf
    · rfl


open scoped BigOperators

private theorem rows_bound [∀ x, Fintype (D x)] {d r : Nat}
    (hd : ∀ x, Fintype.card (D x) ≤ d)
    (T : ExplicitTable D) (har : T.scope.card ≤ r) (hpos : 1 ≤ d) :
    T.rows.card ≤ d^r := by
  calc
    T.rows.card ≤ Fintype.card (ScopeTuple D T.scope) := Finset.card_le_univ _
    _ = ∏ i : T.scope, Fintype.card (D i.val) := Fintype.card_pi
    _ ≤ ∏ _ : T.scope, d := Finset.prod_le_prod fun i _ => hd i.val
    _ = d ^ T.scope.card := by simp
    _ ≤ d ^ r := Nat.pow_le_pow_right hpos har

theorem enumerationBounds : IrreducibilityQueriesSpec.enumerationBounds := by
  intro V D _ _ _ _ d n vars tables w r h
  obtain ⟨hn, hv, hne, hd, htab, _, _, _, _, hs, _⟩ := h
  have hlen := card_eq_length hn hv
  have hp : 1 ≤ d := by
    obtain ⟨x⟩ := hs.nonempty
    haveI := hne x
    exact (Fintype.card_pos_iff.mpr (hne x)).trans_le (hd x)
  have hstarts : (starts (d := d) w).card ≤ vars.length * (d + 1)^d := by
    change (Finset.univ.sigma fun x => maximalSeeds (d := d) (w x)).card ≤ _
    rw [Finset.card_sigma]
    calc
      (∑ x : V, (maximalSeeds (d := d) (w x)).card) ≤ ∑ _ : V, (d+1)^d := by
        apply Finset.sum_le_sum
        intro x _
        calc
          (maximalSeeds (d := d) (w x)).card ≤ Fintype.card (D x → Fin (d+1)) := Finset.card_le_univ _
          _ = (d+1)^Fintype.card (D x) := by rw [Fintype.card_fun, Fintype.card_fin]
          _ ≤ (d+1)^d := Nat.pow_le_pow_right (Nat.succ_pos _) (hd x)
      _ = _ := by simp [hlen]
  have hvalues : Fintype.card (Σ x, D x) ≤ vars.length * d := by
    rw [Fintype.card_sigma, ← hlen]
    exact (Finset.sum_le_sum (g := fun _ => d) fun x _ => hd x).trans_eq (by simp)
  have hunfiltered : (starts (d := d) w).card * Fintype.card (Σ x, D x) ≤
      vars.length^2 * d * (d + 1)^d := by
    calc
      _ ≤ (vars.length * (d+1)^d) * (vars.length * d) := Nat.mul_le_mul hstarts hvalues
      _ = _ := by ring
  have hpins : (pins (d := d) vars tables w).card ≤ vars.length^2 * d * (d + 1)^d := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    have he := Finset.card_product (starts (d := d) w) (Finset.univ : Finset (Σ x, D x))
    exact he.trans_le hunfiltered
  refine ⟨hstarts, hpins, ?_, ?_, fun T hT => rows_bound hd T (htab T hT).2 hp, ?_⟩
  · calc
      _ ≤ ((vars.length^2 * d * (d+1)^d) + 2 * (vars.length^2 * d * (d+1)^d)) *
        propagationSlots vars tables :=
          Nat.mul_le_mul_right _ (Nat.add_le_add hunfiltered (Nat.mul_le_mul_left 2 hpins))
      _ = _ := by unfold propagationSlots; ring
  · intro seed k
    cases k <;> simp [storedStages]
  · intro seed x a
    dsimp only
    refine ⟨(Finset.card_le_univ _).trans_eq hlen, List.length_map _, ?_,
      fun y => (Finset.card_le_univ _).trans (hd y.val)⟩
    intro T hT
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hT
    refine ⟨?_, ?_⟩
    · change (E.scope.subtype _).card ≤ r
      exact ((Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _)).trans (htab E hE).2
    · exact Finset.card_image_le.trans (rows_bound hd E (htab E hE).2 hp)


private def scopeHom {I : TableInstance D} (J : I.ProjectionInstance) :
    J.toInstance.scopeGraph →g I.scopeGraph where
  toFun := Subtype.val
  map_rel' := fun ⟨hne, ⟨e⟩⟩ => ⟨fun h => hne (Subtype.ext h), ⟨liftStep J e⟩⟩

private def projectIndex (tables : List (ExplicitTable D)) (U : Finset V)
    (k : (explicitTableInstance tables).Index) : (projection U tables).Index :=
  ⟨k.val, by simpa [projection, explicitTableInstance] using k.isLt⟩

private def relabeledTable (U : Finset V) (T : Table D) : Table (fun x : U => D x.val) :=
  ⟨T.scope.subtype (· ∈ U), {a | ∃ r ∈ T.rows, ∀ i, r
    ⟨i.val.val, Finset.mem_subtype.mp i.property⟩ = a i}⟩

private theorem projectTable_eq (U : Finset V) (T : ExplicitTable D) :
    (projectTable U T).toTable = relabeledTable U T.toTable := by
  let p := T.scope.subtype (· ∈ U)
  let project : ScopeTuple D T.scope → ScopeTuple (fun x : U => D x.val) p :=
    fun r i => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩
  change Table.mk p (↑(T.rows.image project) : Set (ScopeTuple (fun x : U => D x.val) p)) =
    Table.mk p {a | ∃ r ∈ T.rows, ∀ i, project r i = a i}
  congr 1
  ext a
  exact Finset.mem_image.trans (exists_congr fun r => and_congr_right fun _ => funext_iff)

private theorem projection_table_eq (tables : List (ExplicitTable D)) (U : Finset V)
    (k : (explicitTableInstance tables).Index) :
    (projection U tables).table (projectIndex tables U k) =
      relabeledTable U ((explicitTableInstance tables).table k) := by
  have hk : k.val < tables.length := by simpa [explicitTableInstance] using k.isLt
  change (List.map ExplicitTable.toTable (tables.map (projectTable U))).get
      ⟨k.val, by simpa using hk⟩ =
    relabeledTable U ((List.map ExplicitTable.toTable tables).get ⟨k.val, by simpa using hk⟩)
  simp only [List.get_eq_getElem, List.getElem_map, projectTable_eq]

private theorem mem_projection_scope {tables : List (ExplicitTable D)} {U : Finset V}
    (k : (explicitTableInstance tables).Index) (x : U) :
    x ∈ ((projection U tables).table (projectIndex tables U k)).scope ↔
      x.val ∈ ((explicitTableInstance tables).table k).scope := by
  rw [projection_table_eq]
  exact Finset.mem_subtype

theorem nullaryProjectionFull : IrreducibilityQueriesSpec.nullaryProjectionFull := by
  intro V D _ _ U T hrows hscope
  refine Set.eq_univ_of_forall fun a => ?_
  obtain ⟨r, hr⟩ := hrows
  change a ∈ (projectTable U T).rows
  refine Finset.mem_image.mpr ⟨r, hr, funext fun i => ?_⟩
  have hi : i.val ∈ (projectTable U T).scope := i.property
  rw [hscope] at hi
  exact (Finset.notMem_empty i.val hi).elim

private def fullProjection (I : TableInstance D) (U : Finset V) : I.ProjectionInstance :=
  ⟨U, List.ofFn fun k =>
    ⟨k, (I.table k).scope.subtype (· ∈ U), fun i => Finset.mem_subtype.mp i.property⟩⟩

private theorem fullProjection_eq (tables : List (ExplicitTable D)) (U : Finset V) :
    projection U tables = (fullProjection (explicitTableInstance tables) U).toInstance := by
  let I := explicitTableInstance tables
  let J := fullProjection I U
  change projection U tables = J.toInstance
  suffices (projection U tables).constraints = J.toInstance.constraints by
    exact congrArg (TableInstance.mk (D := fun x : U => D x.val)) this
  apply List.ext_getElem
  · simp [projection, explicitTableInstance, ProjectionInstance.toInstanceSpec, J, fullProjection, I]
  · intro j h₁ h₂
    change (projection U tables).table ⟨j, h₁⟩ = J.toInstance.table ⟨j, h₂⟩
    let k : I.Index := ⟨j, by simpa [projection, explicitTableInstance, I] using h₁⟩
    change (projection U tables).table (projectIndex tables U k) = _
    rw [projection_table_eq, occurrence_table]
    change relabeledTable U (I.table k) = (occurrence J ⟨j, h₂⟩).table
    let c (k : I.Index) : I.ProjectedOccurrence U :=
      ⟨k, (I.table k).scope.subtype (· ∈ U), fun i => Finset.mem_subtype.mp i.property⟩
    have he : occurrence J ⟨j, h₂⟩ = c k := by
      change (List.ofFn c).get ⟨j, by rw [List.length_ofFn]; exact k.isLt⟩ = c k
      simp [List.get_eq_getElem, k]
    rw [he]
    rfl

private theorem component_scope_connected (tables : List (ExplicitTable D)) (U : Finset V)
    (z : V) (hU : ∀ y, y ∈ U ↔ (explicitTableInstance tables).scopeGraph.Reachable z y) :
    (projection U tables).ScopeConnected := by
  let I := explicitTableInstance tables
  let P := projection U tables
  let z' : U := ⟨z, (hU z).mpr SimpleGraph.Reachable.rfl⟩
  change P.scopeGraph.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨z', fun y => ?_⟩
  obtain ⟨walk⟩ := ((hU y.val).mp y.property).symm
  have hh := walk_backward (P := fun a : V =>
      ∃ ha : a ∈ U, P.scopeGraph.Reachable z' ⟨a, ha⟩)
    walk ⟨z'.property, SimpleGraph.Reachable.rfl⟩ (by
      intro a b edge hb
      obtain ⟨hb, hreach⟩ := hb
      have ha := (hU a).mpr (((hU b).mp hb).trans edge.symm.reachable)
      obtain ⟨hne, ⟨e⟩⟩ := edge
      let step : P.Step ⟨b, hb⟩ ⟨a, ha⟩ := ⟨projectIndex tables U e.index,
        (mem_projection_scope e.index _).mpr e.right, (mem_projection_scope e.index _).mpr e.left⟩
      have he : P.scopeGraph.Adj ⟨b, hb⟩ ⟨a, ha⟩ :=
        ⟨fun e => hne.symm (congrArg Subtype.val e), ⟨step⟩⟩
      exact ⟨ha, hreach.trans he.reachable⟩)
  obtain ⟨_, hr⟩ := hh
  exact hr

theorem componentInput : IrreducibilityQueriesSpec.componentInput := by
  intro V D _ _ _ _ d n tables w r hn hd htab har hW I hc hcompat U z hz hU vars hvars hv
  let P := projection U tables
  let J := fullProjection I U
  have hp : P = J.toInstance := fullProjection_eq tables U
  have use_y (y : U) : I.Used y.val := by
    obtain ⟨p⟩ := ((hU y.val).mp y.property).symm
    exact walk_backward (P := I.Used) p hz (fun _ _ e _ => by
      obtain ⟨_, ⟨step⟩⟩ := e
      exact ⟨step.index, step.left⟩)
  have hcycle : P.CycleConsistent := by
    rw [hp]
    exact projection_cycle J hc
  have hclosure : P.Compatible (WalksSpec.domainAlgebras (fun y : U => w y.val)) := by
    rw [hp]
    exact projection_compatible J w hcompat
  refine ⟨hvars, hv, fun y => hn y.val, fun y => hd y.val, ?_, har,
    ⟨hW.1, fun y => hW.2 y.val⟩, hcycle, hclosure, component_scope_connected tables U z hU, ?_⟩
  · intro T hT
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hT
    obtain ⟨rows, arity⟩ := htab E hE
    refine ⟨rows.image _, ?_⟩
    change (E.scope.subtype _).card ≤ r
    exact ((Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _)).trans arity
  · intro y
    obtain ⟨k, hk⟩ := use_y y
    exact ⟨projectIndex tables U k, (mem_projection_scope k y).mpr hk⟩

private def restrictRetained {U X : Finset V} (h : X ⊆ U) :
    X ≃ X.subtype (· ∈ U) where
  toFun x := ⟨⟨x.val, h x.property⟩, Finset.mem_subtype.mpr x.property⟩
  invFun y := ⟨y.val.val, Finset.mem_subtype.mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def restrictOccurrence (tables : List (ExplicitTable D)) {U X : Finset V} (h : X ⊆ U)
    (c : (explicitTableInstance tables).ProjectedOccurrence X) :
    (projection U tables).ProjectedOccurrence (X.subtype (· ∈ U)) where
  parent := projectIndex tables U c.parent
  scope := c.scope.map (restrictRetained h).toEmbedding
  included i := by
    obtain ⟨j, hj, e⟩ := Finset.mem_map.mp i.property
    have eq : i.val.val.val = j.val := (congrArg (fun x => x.val.val) e).symm
    apply (mem_projection_scope c.parent i.val.val).mpr
    exact eq.symm ▸ c.included ⟨j, hj⟩

private def restrictWitness (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U) :
    (projection U tables).ProjectionInstance where
  retained := J.retained.subtype (· ∈ U)
  occurrences := J.occurrences.map (restrictOccurrence tables h)

private def restrictScope (tables : List (ExplicitTable D)) {U X : Finset V} (h : X ⊆ U)
    (c : (explicitTableInstance tables).ProjectedOccurrence X) :
    c.scope ≃ (restrictOccurrence tables h c).scope where
  toFun i := ⟨restrictRetained h i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  invFun i := ⟨(restrictRetained h).symm i.val, by
    obtain ⟨j, hj, eq⟩ := Finset.mem_map.mp i.property
    exact ((restrictRetained h).symm_apply_eq.mpr eq.symm).symm ▸ hj⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem restricted_rows (tables : List (ExplicitTable D)) {U X : Finset V} (h : X ⊆ U)
    (c : (explicitTableInstance tables).ProjectedOccurrence X)
    (t : ScopeTuple (fun y : X.subtype (· ∈ U) => D y.val.val)
          (restrictOccurrence tables h c).scope) :
    t ∈ (restrictOccurrence tables h c).table.rows ↔
      (fun i => t (restrictScope tables h c i)) ∈ c.table.rows := by
  let c' := restrictOccurrence tables h c
  let T := (explicitTableInstance tables).table c.parent
  let Q (S : Table (fun x : U => D x.val)) (hinc : ∀ i : c'.scope, i.val.val ∈ S.scope) :=
    ∃ r ∈ S.rows, ∀ i : c'.scope, r ⟨i.val.val, hinc i⟩ = t i
  let hinc : ∀ i : c'.scope, i.val.val ∈ (relabeledTable U T).scope := by
    intro i
    exact (congrArg (fun S => i.val.val ∈ S.scope) (projection_table_eq tables U c.parent)).mp
      (c'.included i)
  have same {A B : Table (fun x : U => D x.val)} (e : A = B)
      (ha : ∀ i : c'.scope, i.val.val ∈ A.scope)
      (hb : ∀ i : c'.scope, i.val.val ∈ B.scope) : Q A ha = Q B hb := by
    subst B
    rfl
  have hQ : Q ((projection U tables).table c'.parent) c'.included = Q (relabeledTable U T) hinc :=
    same (projection_table_eq tables U c.parent) _ _
  change Q ((projection U tables).table c'.parent) c'.included ↔ _
  rw [hQ]
  constructor
  · rintro ⟨s, ⟨r, hr, he⟩, hs⟩
    exact ⟨r, hr, fun i => (he ⟨_, hinc (restrictScope tables h c i)⟩).trans
      (hs (restrictScope tables h c i))⟩
  · rintro ⟨r, hr, he⟩
    refine ⟨fun i => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩, ⟨r, hr, fun _ => rfl⟩, ?_⟩
    intro i
    obtain ⟨j, rfl⟩ := (restrictScope tables h c).surjective i
    exact he j

private def restrictIndex (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U) :
    J.toInstance.Index ≃ (restrictWitness tables J h).toInstance.Index :=
  finCongr (by simp [ProjectionInstance.toInstanceSpec, restrictWitness])

private theorem occurrence_restricted (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    (k : J.toInstance.Index) :
    occurrence (restrictWitness tables J h) (restrictIndex tables J h k) =
      restrictOccurrence tables h (occurrence J k) := by
  simp [occurrence, restrictWitness, restrictIndex, finCongr, List.get_eq_getElem]
  rfl


private theorem restricted_binary (tables : List (ExplicitTable D)) {U X : Finset V} (h : X ⊆ U)
    (c : (explicitTableInstance tables).ProjectedOccurrence X) (x y : c.scope)
    (a : D x.val.val) (b : D y.val.val) :
    (restrictOccurrence tables h c).table.binary (restrictScope tables h c x)
        (restrictScope tables h c y) a b ↔ c.table.binary x y a b := by
  constructor
  · rintro ⟨r, hr, hx, hy⟩
    exact ⟨_, (restricted_rows tables h c r).mp hr, hx, hy⟩
  · rintro ⟨r, hr, hx, hy⟩
    let t : ScopeTuple (fun y : X.subtype (· ∈ U) => D y.val.val)
        (restrictOccurrence tables h c).scope := fun i => r ((restrictScope tables h c).symm i)
    exact ⟨t, (restricted_rows tables h c t).mpr hr, hx, hy⟩

private theorem restricted_table (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    (k : J.toInstance.Index) :
    (restrictWitness tables J h).toInstance.table (restrictIndex tables J h k) =
      (restrictOccurrence tables h (occurrence J k)).table := by
  rw [occurrence_table, occurrence_restricted]
  rfl

private theorem restricted_scope (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    (k : J.toInstance.Index) (x : J.retained) :
    restrictRetained h x ∈ ((restrictWitness tables J h).toInstance.table
      (restrictIndex tables J h k)).scope ↔ x ∈ (J.toInstance.table k).scope := by
  rw [restricted_table, occurrence_table]
  change restrictRetained h x ∈ (occurrence J k).scope.map (restrictRetained h).toEmbedding ↔ _
  exact Finset.mem_map' (restrictRetained h).toEmbedding

private def forwardStep (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    {x y : J.retained} (e : J.toInstance.Step x y) :
    (restrictWitness tables J h).toInstance.Step (restrictRetained h x) (restrictRetained h y) :=
  ⟨restrictIndex tables J h e.index, (restricted_scope tables J h e.index x).mpr e.left,
    (restricted_scope tables J h e.index y).mpr e.right⟩

private theorem forwardStep_surjective (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    {x y : J.retained} : Function.Surjective (forwardStep tables J h (x := x) (y := y)) := by
  rintro ⟨k, hx, hy⟩
  obtain ⟨i, rfl⟩ := (restrictIndex tables J h).surjective k
  exact ⟨⟨i, (restricted_scope tables J h i x).mp hx, (restricted_scope tables J h i y).mp hy⟩, rfl⟩

private theorem forwardStep_rel (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    {x y : J.retained} (e : J.toInstance.Step x y) (a : D x.val) (b : D y.val) :
    (forwardStep tables J h e).rel a b ↔ e.rel a b := by
  let c := occurrence J e.index
  let ee := forwardStep tables J h e
  have hxe : x ∈ c.scope := (congrArg (fun S => x ∈ S.scope) (occurrence_table J e.index)).mp e.left
  have hye : y ∈ c.scope := (congrArg (fun S => y ∈ S.scope) (occurrence_table J e.index)).mp e.right
  exact (binary_table_eq (restricted_table tables J h e.index) ee.left ee.right a b).trans
    ((restricted_binary tables h c ⟨x, hxe⟩ ⟨y, hye⟩ a b).trans
      (binary_table_eq (occurrence_table J e.index) e.left e.right a b).symm)

private def restrictScopeIso (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U) :
    J.toInstance.scopeGraph ≃g (restrictWitness tables J h).toInstance.scopeGraph where
  toEquiv := restrictRetained h
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨hne, ⟨e⟩⟩
      obtain ⟨e', _⟩ := forwardStep_surjective tables J h e
      exact ⟨fun he => hne (congrArg (restrictRetained h) he), ⟨e'⟩⟩
    · rintro ⟨hne, ⟨e⟩⟩
      exact ⟨fun he => hne ((restrictRetained h).injective he), ⟨forwardStep tables J h e⟩⟩

private def restrictValueIso (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U) :
    J.toInstance.valueGraph ≃g (restrictWitness tables J h).toInstance.valueGraph where
  toEquiv :=
    ⟨fun a => ⟨restrictRetained h a.1, a.2⟩, fun a => ⟨(restrictRetained h).symm a.1, a.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  map_rel_iff' := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    constructor
    · rintro ⟨hne, e, he⟩
      obtain ⟨e', rfl⟩ := forwardStep_surjective tables J h e
      exact ⟨fun hxy => hne (congrArg (restrictRetained h) hxy), e',
        (forwardStep_rel tables J h e' a b).mp he⟩
    · rintro ⟨hne, e, he⟩
      exact ⟨fun hxy => hne ((restrictRetained h).injective hxy), forwardStep tables J h e,
        (forwardStep_rel tables J h e a b).mpr he⟩

private theorem restrictWitness_solutions (tables : List (ExplicitTable D)) {U : Finset V}
    (J : (explicitTableInstance tables).ProjectionInstance) (h : J.retained ⊆ U)
    (a : (restrictWitness tables J h).toInstance.Assignment)
    (ha : a ∈ (restrictWitness tables J h).toInstance.solutions) :
    (fun x : J.retained => a (restrictRetained h x)) ∈ J.toInstance.solutions := by
  intro k
  have hk := ha (restrictIndex tables J h k)
  change ((restrictWitness tables J h).toInstance.table (restrictIndex tables J h k)).holds a at hk
  rw [restricted_table] at hk
  change (J.toInstance.table k).holds _
  rw [occurrence_table]
  exact (restricted_rows tables h (occurrence J k) _).mp hk

theorem freeWitnessSubdirect : IrreducibilityQueriesSpec.freeWitnessSubdirect := by
  intro V D tables hrows J x hs hx
  classical
  change J.toInstance.scopeGraph.Connected at hs
  have unused (y : J.retained) (h : y = x) : ¬ J.toInstance.Used y := by
    subst y
    intro hy
    obtain ⟨k, hk⟩ := hy
    let e : J.toInstance.Step x x := ⟨k, hk, hk⟩
    exact hx ⟨(liftStep J e).index, (liftStep J e).left⟩
  have hsx (y : J.retained) : y = x := by
    obtain ⟨p⟩ := hs y x
    exact walk_backward (P := (· = x)) p rfl fun a b h hb => by
      obtain ⟨_, ⟨e⟩⟩ := h
      exact (unused b hb ⟨e.index, e.right⟩).elim
  intro y a
  let b (z : J.retained) : D z.val := (hsx y |>.trans (hsx z).symm) ▸ a
  refine ⟨b, ?_, rfl⟩
  intro k
  change (J.toInstance.table k).holds b
  rw [occurrence_table]
  let c := occurrence J k
  obtain ⟨T, hT, he⟩ := tableAt_mem tables c.parent
  obtain ⟨r, hr⟩ : ∃ r, r ∈ ((explicitTableInstance tables).table c.parent).rows :=
    he.symm ▸ hrows T hT
  refine ⟨r, hr, fun i => ?_⟩
  have hu : (explicitTableInstance tables).Used i.val.val := ⟨c.parent, c.included i⟩
  exact (hx ((congrArg Subtype.val (hsx i.val)) ▸ hu)).elim

theorem componentwise : IrreducibilityQueriesSpec.componentwise := by
  intro V D _ _ _ tables _ hrows h
  classical
  intro J hs hnot
  let I := explicitTableInstance tables
  change J.toInstance.scopeGraph.Connected at hs
  change ¬ J.toInstance.Linked at hnot
  obtain ⟨x⟩ := hs.nonempty
  by_cases hused : I.Used x.val
  · let U := Finset.univ.filter fun y => I.scopeGraph.Reachable x.val y
    have hU (y : V) : y ∈ U ↔ I.scopeGraph.Reachable x.val y := by simp [U]
    have hi : J.retained ⊆ U := fun y hy => (hU y).mpr ((hs x ⟨y, hy⟩).map (scopeHom J))
    let K := restrictWitness tables J hi
    let E := restrictScopeIso tables J hi
    have hk : K.toInstance.ScopeConnected :=
      SimpleGraph.Connected.map E.toHom E.toEquiv.surjective hs
    have hnl : ¬ K.toInstance.Linked := by
      intro hn
      apply hnot
      rw [J.toInstance.linked_iff_value_reachable]
      rw [K.toInstance.linked_iff_value_reachable] at hn
      intro y a b
      exact (restrictValueIso tables J hi).reachable_iff.mp (hn (restrictRetained hi y) a b)
    have hsol := h U ⟨x.val, hused, hU⟩ K hk hnl
    intro y a
    obtain ⟨t, ht, hval⟩ := hsol (restrictRetained hi y) a
    exact ⟨_, restrictWitness_solutions tables J hi t ht, hval⟩
  · exact freeWitnessSubdirect tables hrows J x hs hused

private theorem prepared_pin [Fintype V] {d : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (p : Pin D d)
    (h : p.2.1 ∈ reached (run vars tables p.1)) :
    preparePin vars tables p = some
      ⟨p.1, run vars tables p.1, tables.map (projectTable (reached (run vars tables p.1))),
        ⟨p.2.1, h⟩, p.2.2⟩ := by
  unfold preparePin
  exact dite_eq_left h

theorem failureRecordsCorrect : IrreducibilityQueriesSpec.failureRecordsCorrect := by
  intro V D _ _ _ _ d n vars tables w oracle
  dsimp only
  have reached_bad {p : Pin D d} (h : p ∈ failures vars tables w oracle) :
      p.2.1 ∈ reached (run vars tables p.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩
  constructor
  · intro p
    constructor
    · intro hp
      exact ⟨_, (Multiset.mem_filterMap _ _).mpr ⟨p, hp, prepared_pin vars tables p (reached_bad hp)⟩,
        rfl⟩
    · rintro ⟨rec, hr, rfl⟩
      obtain ⟨p, hp, he⟩ := (Multiset.mem_filterMap _ _).mp hr
      rw [prepared_pin vars tables p (reached_bad hp)] at he
      cases Option.some.inj he
      exact hp
  · intro rec hr a
    obtain ⟨p, hp, he⟩ := (Multiset.mem_filterMap _ _).mp hr
    have h := reached_bad hp
    rw [prepared_pin vars tables p h] at he
    cases Option.some.inj he
    exact ⟨⟨p.2.1, h⟩, rfl, rfl⟩

theorem recursiveDomainDecrease : IrreducibilityQueriesSpec.recursiveDomainDecrease := by
  intro V D _ _ _ _ d n vars tables w r h seed hseed x a
  have hpos : 0 < maximumDomainSize D :=
    (Fintype.card_pos_iff.mpr (h.2.2.1 x.val)).trans_le (Finset.le_sup (f := fun y => Fintype.card (D y))
      (Finset.mem_univ x.val))
  apply (Finset.sup_lt_iff hpos).mpr
  intro y _
  exact ((smallerQueries vars tables w r h seed hseed x a y).2).trans_le
    (Finset.le_sup (f := fun y => Fintype.card (D y)) (Finset.mem_univ y.val))

theorem checkCorrectOfSmaller : IrreducibilityQueriesSpec.checkCorrectOfSmaller := by
  intro V D _ _ _ _ d n vars tables w r h oracle horacle
  refine checkCorrect vars tables w r h
    (fun q => if hq : q.maximumDomainSize < maximumDomainSize D then oracle q hq else false) ?_
  intro seed hseed x a
  dsimp only
  intro hns
  have hsmaller := recursiveDomainDecrease vars tables w r h seed hseed x a
  rw [dite_eq_left hsmaller]
  exact horacle seed hseed x a hsmaller hns


private theorem countedSearch_result {A B : Type*} (f : A → Option B × Nat) (xs : List A) :
    (countedSearch f xs).1 = xs.findSome? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [countedSearch, List.findSome?_cons]
    cases h : (f x).1 <;> simp [h, ih]

private theorem countedSearch_bound {A B : Type*} (f : A → Option B × Nat)
    (xs : List A) (C : Nat) (h : ∀ x ∈ xs, (f x).2 ≤ C) :
    (countedSearch f xs).2 ≤ xs.length * C := by
  induction xs with
  | nil => simp [countedSearch]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    rw [countedSearch, List.length_cons, Nat.succ_mul]
    cases e : (f x).1
    · exact Nat.add_comm C _ ▸ Nat.add_le_add hx (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    · exact hx.trans (Nat.le_add_left _ _)

private theorem weighted_next_eq {d : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (s : Labels D d) (x : V) (charge : ExplicitTable D → Nat) :
    (weightedNextLabel vars tables s x charge).1 = nextLabel vars tables s x := by
  cases h : s x <;> simp [weightedNextLabel, nextLabel, h, countedSearch_result]

private theorem weighted_next_bound {d : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (s : Labels D d) (x : V) (charge : ExplicitTable D → Nat) (C : Nat)
    (hC : ∀ T ∈ tables, charge T ≤ C) :
    (weightedNextLabel vars tables s x charge).2 ≤ vars.length * (tables.length * C) := by
  unfold weightedNextLabel
  split
  · exact Nat.zero_le _
  · apply countedSearch_bound
    intro y _
    exact countedSearch_bound (fun T => (tryEdge T s y x, charge T)) tables C hC

private theorem sum_le_length {X : Type*} (xs : List X) (f : X → Nat) (C : Nat)
    (h : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm C] using
      Nat.add_le_add (h x List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem partitionCharge_mono {s t a b m : Nat} (hs : s ≤ t) (ha : a ≤ b) :
    partitionCharge s a m ≤ partitionCharge t b m := by
  unfold partitionCharge
  gcongr

private theorem projection_charge_bound {d r N : Nat} (tables : List (ExplicitTable D))
    (hscope : ∀ T ∈ tables, T.scope.card ≤ r) (hrows : ∀ T ∈ tables, T.rows.card ≤ d^r) :
    projectionCharge N tables ≤ N*(N+1) + tables.length*((r+1)*(N+1+(d^r+1)^2)) := by
  unfold projectionCharge
  apply Nat.add_le_add_left
  apply sum_le_length
  intro T ht
  have har := hscope T ht
  have hrow := hrows T ht
  gcongr

theorem localScanBounds : IrreducibilityQueriesSpec.localScanBounds := by
  intro V D _ _ _ _ d n vars tables w r h
  obtain ⟨_, hpins, _, _, hr, _⟩ := enumerationBounds vars tables w r h
  obtain ⟨hn, hv, _, hd, hT, _, _, _, _, _, _⟩ := h
  refine ⟨fun s y => weighted_next_eq vars tables s y _, ?_, ?_, ?_⟩
  · intro seed
    unfold propagationAttempts propagationSlots
    calc
      _ ≤ ∑ _k ∈ Finset.range vars.length, vars.length * (vars.length * tables.length) := by
        apply Finset.sum_le_sum
        intro k _
        refine sum_le_length vars _ _ fun x _ => ?_
        simpa only [countedNextLabel, Nat.mul_one] using weighted_next_bound vars tables (stages vars tables seed k) x
          (fun _ => 1) 1 (fun _ _ => le_rfl)
      _ = _ := by simp
  · unfold startingCharge
    calc
      _ ≤ ∑ _x : V, partitionCharge ((d+1)^d) d n := by
        apply Finset.sum_le_sum
        intro x _
        exact partitionCharge_mono (Nat.pow_le_pow_right (Nat.succ_pos _) (hd x)) (hd x)
      _ = _ := by simp [card_eq_length hn hv]
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpins)
      (projection_charge_bound tables (fun T hT' => (hT T hT').2) hr)

theorem tableWorkBounds : IrreducibilityQueriesSpec.tableWorkBounds := by
  intro V D _ _ _ _ d n vars tables w r h
  dsimp only
  obtain ⟨hstarts, hpins, _, _, hrows, _⟩ := enumerationBounds vars tables w r h
  obtain ⟨hn, hv, _, hd, hT, _, _, _, _, _, _⟩ := h
  have hs (T : ExplicitTable D) (hT' : T ∈ tables) : T.scope.card ≤ r := (hT T hT').2
  refine ⟨weighted_next_eq vars tables, ?_, ?_, ?_⟩
  · intro seed
    unfold runCharge propagationSlots
    apply Nat.add_le_add_left
    let weight := edgeCharge vars.length d (d^r) r (d^r)
    calc
      _ ≤ ∑ _k ∈ Finset.range vars.length,
          vars.length * (vars.length * (tables.length * weight)) := by
        apply Finset.sum_le_sum
        intro k _
        refine sum_le_length vars _ _ fun y _ => ?_
        apply weighted_next_bound
        intro T hT'
        have har := hs T hT'
        have hrow := hrows T hT'
        unfold weight edgeCharge
        gcongr
      _ = _ := by simp [Nat.mul_assoc, weight]
  · have hvalues : Fintype.card (Σ x, D x) ≤ vars.length * d := by
      rw [Fintype.card_sigma, ← card_eq_length hn hv]
      exact (Finset.sum_le_sum (g := fun _ => d) fun x _ => hd x).trans_eq (by simp)
    have hunfiltered : (starts (d := d) w).card * Fintype.card (Σ x, D x) ≤
        vars.length^2 * d * (d + 1)^d :=
      (Nat.mul_le_mul hstarts hvalues).trans_eq (by ring)
    apply Nat.mul_le_mul_right
    calc
      _ ≤ _ + 2 * (vars.length^2 * d * (d+1)^d) :=
        Nat.add_le_add hunfiltered (Nat.mul_le_mul_left 2 hpins)
      _ = _ := by ring
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpins)
      (Nat.add_le_add_right (projection_charge_bound tables hs hrows) _)


section MeasuredScans

open LinkedComponentsSpec (Scan scanFinset scanList)
open private scanFinset_hit scanFinset_count scanList_hit scanList_count
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents

abbrev measuredFailureRecords := @IrreducibilityQueriesSpec.measuredFailureRecords
abbrev measuredPinFamily := @IrreducibilityQueriesSpec.measuredPinFamily

private theorem measured_list_fst {X Y : Type*} (xs : List X) (f : X → Measured Y) :
    (measuredListMap xs f).1 = xs.map fun x => (f x).1 := by
  simp [measuredListMap, List.map_map, Function.comp_def]

private theorem measured_bag_fst {X Y : Type*} (xs : Multiset X) (f : X → Measured Y) :
    (measuredBagMap xs f).1 = xs.map fun x => (f x).1 := by
  simp [measuredBagMap, Multiset.map_map, Function.comp_def]

private theorem measured_filter_fst {X : Type*} (s : Finset X) (f : X → Scan) :
    (measuredFilter s f).1 = s.filter fun x => (f x).1 = true := by
  ext x
  change x ∈ (measuredFilterMap s.val (fun y => (Option.guard (fun _ => (f y).1) y, (f y).2))).1 ↔ _
  rw [measuredFilterMap_value, Multiset.mem_filterMap, Finset.mem_filter]
  simp only [Option.guard]
  constructor
  · rintro ⟨y, hy, hxy⟩
    split at hxy
    · cases Option.some.inj hxy
      exact ⟨hy, ‹(f x).1 = true›⟩
    · contradiction
  · rintro ⟨h, e⟩
    exact ⟨x, h, if_pos e⟩

private theorem measured_image_fst {X Y : Type*} [DecidableEq Y] (s : Finset X)
    (f : X → Measured Y) (C : Nat) :
    (measuredImage s f C).1 = s.image fun x => (f x).1 := by
  ext y
  simp [measuredImage, measured_bag_fst, Finset.mem_image]

private theorem measured_all_hit {X : Type*} (s : Finset X) (f : X → Scan) :
    (measuredAll s f).1 = true ↔ ∀ x ∈ s, (f x).1 = true := by
  simp only [measuredAll, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, scanFinset_hit,
    not_exists, not_and, not_not]

private theorem measured_list_all_hit {X : Type*} (xs : List X) (f : X → Scan) :
    (measuredListAll xs f).1 = true ↔ ∀ x ∈ xs, (f x).1 = true := by
  simp only [measuredListAll, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, scanList_hit,
    not_exists, not_and, not_not]

private theorem measure_entry_fst {d : Nat} (s : StoredLabels D d) (y : V) :
    (measureEntry s y).1 = s y := by
  simp only [measureEntry, countedSearch_result]
  rfl

private theorem carried_label_fst {d : Nat} {y : V} (pairs : Finset (D y × Fin (d+1))) (b : D y) :
    (carriedLabel y pairs b).1 = (pairs.filter (fun p => p.1 = b)).sup Prod.snd := by
  simp only [carriedLabel, measured_filter_fst, decide_eq_true_eq]

private theorem measured_transport_fst {d : Nat} (T : ExplicitTable D) (i j : T.scope)
    (f : Label d (D i.val)) (L : Nat) :
    (measuredTransport T i j f L).1 = transport T i j f := by
  unfold measuredTransport transport
  simp only [measured_image_fst, carried_label_fst]
  let pairs := T.rows.image fun r => (r j, f (r i))
  let label (b : D j.val) := (pairs.filter fun p => p.1 = b).sup Prod.snd
  have test :
      (measuredAll T.rows (fun r =>
        (decide (f (r i) = label (r j)),
          2*(T.scope.card+1)+L+(carriedLabel j.val pairs (r j)).2+1))).1 = true ↔
      ∀ r ∈ T.rows, f (r i) = label (r j) := by
    simp [measured_all_hit]
  by_cases he : ∀ r ∈ T.rows, f (r i) = label (r j)
  · rw [if_pos (test.mpr he), if_pos he]
  · rw [if_neg (fun e => he (test.mp e)), if_neg he]

private theorem measured_edge_fst {d : Nat} (T : ExplicitTable D) (s : StoredLabels D d)
    (x y : V) (L : Nat) : (measuredEdge T s x y L).1 = tryEdge T s x y := by
  unfold measuredEdge tryEdge
  split
  · split
    · simp only [measure_entry_fst]
      cases s x <;> simp [measured_transport_fst]
    · rfl
  · rfl

private theorem measured_label_fst {d : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (s : StoredLabels D d) (y : V) (L : Nat) :
    (measuredLabel vars tables s y L).1 = nextLabel vars tables s y := by
  unfold measuredLabel nextLabel
  simp only [measure_entry_fst]
  cases s y <;> simp [countedSearch_result, measured_edge_fst]

private theorem measured_stages_fst {d : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (seed : Run D d) (R k : Nat) :
    (measuredStages vars tables seed R k).1 = storedStages vars tables seed k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [measuredStages, storedStages, measured_list_fst, measured_label_fst, ih]

private theorem measured_run_fst {d : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (seed : Run D d) (R : Nat) : (measuredRun vars tables seed R).1 = run vars tables seed :=
  measured_stages_fst vars tables seed R vars.length

private theorem measured_project_fst (U : Finset V) (T : ExplicitTable D) :
    (measuredProjectTable U T).1 = projectTable U T := by
  simp [measuredProjectTable, projectTable, measured_image_fst]

private theorem measured_cap_fst [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (s : StoredLabels D d) (x y : reached s) (a : D x.val) (L : Nat) :
    (measuredCap s (reached s) x a y L).1 = pinCaps s x a y := by
  unfold measuredCap pinCaps
  split
  · rfl
  · simp only [measure_entry_fst, measured_filter_fst, decide_eq_true_eq]

private theorem measured_query_fst [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (s : StoredLabels D d) (tables : List (ExplicitTable D))
    (x : reached s) (a : D x.val) (R : Nat) :
    (measuredPinQuery s tables x a R).1 = pinQuery s tables x a := by
  simp [measuredPinQuery, IrreducibilityQueriesSpec.pinQuery, measured_list_fst,
    measured_project_fst, measured_cap_fst]

private theorem measured_repin_fst [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (rec : FailedPin D d) (a : D rec.tested.val) (R : Nat) :
    (measuredRepin rec a R).1 = rec.repin a := by
  simp [measuredRepin, FailedPin.repin, measured_cap_fst]

private theorem measured_reply_fst (q : Query D) (oracle : Query D → Bool)
    (caps : ∀ y : q.retained, Measured (Finset (D y.val))) (h : ∀ y, (caps y).1 = q.caps y) :
    (measuredReply q oracle caps).1 = q.reply oracle := by
  unfold measuredReply Query.reply
  have single :
      (measuredAll (Finset.univ : Finset q.retained) (fun y =>
        (decide ((caps y).1.card ≤ 1), (caps y).2+1))).1 = true ↔ q.singletonOnly := by
    simp [measured_all_hit, h, Query.singletonOnly]
  have nonempty :
      (measuredAll (Finset.univ : Finset q.retained) (fun y =>
        (decide ((caps y).1.Nonempty), (caps y).2+1))).1 = true ↔
        ∀ y : q.retained, (q.caps y).Nonempty := by
    simp only [measured_all_hit, Finset.mem_univ, true_implies, decide_eq_true_eq, h]
  by_cases he : q.singletonOnly
  · rw [if_pos he, if_pos (single.mpr he)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true]
    apply and_congr (nonempty.trans (Iff.of_eq decide_eq_true_eq).symm)
    simp only [measured_list_all_hit, scanFinset_hit, measured_all_hit, Finset.mem_univ,
      true_implies, decide_eq_true_eq, h, List.all_eq_true, Query.Rows,
      Finset.Nonempty, Finset.mem_filter]
  · rw [if_neg he, if_neg (fun e => he (single.mp e))]

private theorem measured_proper_hit {X : Type u} [Fintype X] {d : Nat}
    (f : Label d X) (L : Nat) : (measuredProper f L).1 = true ↔ Proper f := by
  simp [measuredProper, scanFinset_hit, Proper]

private theorem measured_implies_hit (a b : Scan) :
    (measuredImplies a b).1 = true ↔ (a.1 = true → b.1 = true) := by
  change (!a.1 || b.1) = true ↔ (a.1 = true → b.1 = true)
  cases a.1 <;> cases b.1 <;> decide

private theorem measured_preserved_hit {X : Type u} [Fintype X] {d n : Nat}
    (w : (Fin n → X) → X) (f : Label d X) (L : Nat) :
    (measuredPreserved w f L).1 = true ↔ Preserved w f := by
  simp only [measuredPreserved, measured_all_hit, measured_implies_hit, Finset.mem_univ,
    true_implies, decide_eq_true_eq, Preserved]

private theorem measured_refines_hit {X : Type u} [Fintype X] {d : Nat}
    (f g : Label d X) (L : Nat) :
    (measuredRefines f g L).1 = true ↔ Refines f g := by
  simp only [measuredRefines, measured_all_hit, Finset.mem_univ, true_implies,
    decide_eq_true_eq, Refines]

private theorem measured_seeds_fst {X : Type u} [Fintype X] [DecidableEq X] {d n : Nat}
    (w : (Fin n → X) → X) : (measuredSeeds (d := d) w).1 = maximalSeeds w := by
  unfold measuredSeeds maximalSeeds
  have hpool : (measuredFilter (Finset.univ : Finset (Label d X)) (fun f =>
      measuredBoth (measuredProper f (Fintype.card X+1))
        (measuredPreserved w f (Fintype.card X+1)))).1 = candidates w := by
    ext f
    simp [measured_filter_fst, candidates, measuredBoth, Bool.and_eq_true,
      measured_proper_hit, measured_preserved_hit]
  dsimp only
  rw [hpool]
  ext f
  simp only [measured_filter_fst, Finset.mem_filter, measured_all_hit, measured_implies_hit,
    measured_refines_hit]

private theorem measured_starts_fst [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    (w : DomainOperations D n) : (measuredStarts (d := d) w).1 = starts w := by
  ext p
  rcases p with ⟨x, f⟩
  simp [measuredStarts, measured_bag_fst, Multiset.mem_join, measured_seeds_fst, starts,
    Finset.mem_sigma]
  constructor
  · rintro ⟨y, g, hg, rfl, eq⟩
    cases eq
    exact hg
  · intro hf
    exact ⟨x, f, hf, rfl, HEq.rfl⟩

private theorem measured_prepare_fst [Fintype V] {d : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (p : Pin D d) (R : Nat) :
    (measuredPreparePin vars tables p R).1 = preparePin vars tables p := by
  unfold measuredPreparePin
  dsimp only
  generalize hh : (measuredRun vars tables p.1 R).1 = s
  rw [measured_run_fst] at hh
  subst s
  unfold preparePin
  dsimp only
  split
  · simp [measured_list_fst, measured_project_fst]
  · rfl

private theorem measured_replay_fst [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (rec : FailedPin D d) (a : D rec.tested.val) (oracle : Query D → Bool) (R : Nat) :
    (measuredReplay rec a oracle R).1 = (rec.repin a, (rec.repin a).reply oracle) := by
  unfold measuredReplay
  dsimp only
  rw [measured_reply_fst _ _ _ (fun _ => rfl), measured_repin_fst]

private theorem measured_failure_fst [Fintype V] [∀ x, Fintype (D x)] {d : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (oracle : Query D → Bool)
    (p : Pin D d) (R : Nat) :
    (measuredFailure vars tables oracle p R).1 =
      (preparePin vars tables p).filter (fun r => !(r.repin r.value).reply oracle) := by
  simp only [measuredFailure, measured_prepare_fst]
  cases preparePin vars tables p with
  | none => rfl
  | some r =>
    simp [measured_replay_fst]
    cases e : (r.repin r.value).reply oracle <;> simp [Option.filter, e]

set_option maxHeartbeats 700000 in
private theorem measured_records_fst [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (oracle : Query D → Bool) (R : Nat) :
    (measuredFailureRecords (d := d) vars tables w oracle R).1 = failureRecords vars tables w oracle := by
  simp only [IrreducibilityQueriesSpec.measuredFailureRecords, measuredFilterMap_value,
    measured_starts_fst, measured_failure_fst]
  unfold failureRecords
  unfold IrreducibilityQueriesSpec.failureRecords IrreducibilityQueriesSpec.failures pins
  simp only [Finset.filter_val, Multiset.filterMap_filter]
  congr 1
  funext p
  by_cases h : p.2.1 ∈ reached (run vars tables p.1)
  · have hret : (run vars tables p.1 p.2.1).isSome = true := (Finset.mem_filter.mp h).2
    rw [if_pos hret]
    let q := pinQuery (run vars tables p.1) tables ⟨p.2.1, h⟩ p.2.2
    have htest :
        (if hm : p.2.1 ∈ reached (run vars tables p.1) then
          (pinQuery (run vars tables p.1) tables ⟨p.2.1, hm⟩ p.2.2).reply oracle = false
        else False) ↔ q.reply oracle = false := by
      rw [dite_eq_left h]
    by_cases e : q.reply oracle = false
    · rw [if_pos (htest.mpr e), prepared_pin vars tables p h]
      change (if !(q.reply oracle) then some _ else none) = some _
      simp [e]
    · rw [if_neg (fun hc => e (htest.mp hc)), prepared_pin vars tables p h]
      change (if !(q.reply oracle) then some _ else none) = none
      simp [Bool.eq_true_of_ne_false e]
  · have hret : ¬ (run vars tables p.1 p.2.1).isSome = true :=
      fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    rw [if_neg hret]
    simp [preparePin, h]


private theorem bag_sum_le {X : Type*} (xs : Multiset X) (f : X → Nat) (C : Nat)
    (h : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.card * C := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    simpa only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul,
      Nat.add_comm C] using Nat.add_le_add (h x (Multiset.mem_cons_self _ _))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

private theorem measured_bag_bound {X Y : Type*} (xs : Multiset X) (f : X → Measured Y)
    (C : Nat) (h : ∀ x ∈ xs, (f x).2 ≤ C) :
    (measuredBagMap xs f).2 ≤ xs.card*(C+1) := by
  simp only [measuredBagMap, Multiset.map_map, Function.comp_def]
  exact bag_sum_le xs _ _ fun x hx => Nat.add_le_add_right (h x hx) _

private theorem measured_list_bound {X Y : Type*} (xs : List X) (f : X → Measured Y)
    (C : Nat) (h : ∀ x ∈ xs, (f x).2 ≤ C) :
    (measuredListMap xs f).2 ≤ xs.length*(C+1) := by
  simp only [measuredListMap, List.map_map, Function.comp_def]
  exact sum_le_length xs _ _ fun x hx => Nat.add_le_add_right (h x hx) _

private theorem measured_filtermap_bound {X Y : Type*} (xs : Multiset X)
    (f : X → Measured (Option Y)) (C : Nat) (h : ∀ x ∈ xs, (f x).2 ≤ C) :
    (measuredFilterMap xs f).2 ≤ xs.card*(C+2) := by
  unfold measuredFilterMap
  calc
    _ ≤ xs.card*(C+1) + xs.card := Nat.add_le_add_right (measured_bag_bound xs f C h) _
    _ = _ := by ring

private theorem measured_filter_bound {X : Type*} (s : Finset X) (f : X → Scan) (C : Nat)
    (h : ∀ x ∈ s, (f x).2 ≤ C) : (measuredFilter s f).2 ≤ s.card*(C+2) :=
  measured_filtermap_bound s.val _ C h

private theorem measured_image_bound {X Y : Type*} [DecidableEq Y] (s : Finset X)
    (f : X → Measured Y) (C E : Nat) (h : ∀ x ∈ s, (f x).2 ≤ C) :
    (measuredImage s f E).2 ≤ s.card*(C+1) + s.card*(s.card+1)*(E+1) :=
  Nat.add_le_add_right (measured_bag_bound s.val f C h) _

private theorem scan_finset_bound {X : Type*} (s : Finset X) (f : X → Scan) (C : Nat)
    (h : ∀ x ∈ s, (f x).2 ≤ C) : (scanFinset s f).2 ≤ s.card*C := by
  rw [scanFinset_count]
  exact (Finset.sum_le_sum (g := fun _ => C) h).trans_eq (by simp)

private theorem measured_all_bound {X : Type*} (s : Finset X) (f : X → Scan) (C : Nat)
    (h : ∀ x ∈ s, (f x).2 ≤ C) : (measuredAll s f).2 ≤ s.card*(C+1) :=
  scan_finset_bound s _ _ fun x hx => Nat.add_le_add_right (h x hx) _

private theorem measured_list_all_bound {X : Type*} (xs : List X) (f : X → Scan) (C : Nat)
    (h : ∀ x ∈ xs, (f x).2 ≤ C) : (measuredListAll xs f).2 ≤ xs.length*(C+1) := by
  unfold measuredListAll
  rw [scanList_count]
  exact sum_le_length xs _ _ fun x hx => Nat.add_le_add_right (h x hx) _

private theorem measure_entry_bound {d N : Nat} (s : StoredLabels D d) (y : V)
    (h : s.entries.length ≤ N) : (measureEntry s y).2 ≤ 2*N+1 := by
  unfold measureEntry
  have he := countedSearch_bound (fun e : Σ x, Option (Label d (D x)) =>
      (if h : e.1 = y then some (h ▸ e.2) else none, 2)) s.entries 2 (by simp)
  dsimp only
  omega

private theorem carried_label_bound {d R : Nat} {y : V}
    (pairs : Finset (D y × Fin (d+1))) (b : D y) (h : pairs.card ≤ R) :
    (carriedLabel y pairs b).2 ≤ 5*R+1 := by
  have hfilter := measured_filter_bound pairs (fun p => (decide (p.1 = b), 1)) 1 (by simp)
  have hsize : (measuredFilter pairs (fun p => (decide (p.1 = b), 1))).1.card ≤ R := by
    rw [measured_filter_fst]
    exact (Finset.card_filter_le _ _).trans h
  unfold carriedLabel
  dsimp only
  omega

private theorem measured_transport_bound {d r R : Nat} (T : ExplicitTable D) (i j : T.scope)
    (f : Label d (D i.val)) (L : Nat) (hs : T.scope.card ≤ r) (hr : T.rows.card ≤ R) :
    (measuredTransport T i j f L).2 ≤ transportBudget r R L := by
  let data := measuredImage T.rows
    (fun row => ((row j, f (row i)), 2*(T.scope.card+1)+L)) 2
  have hdata : data.2 ≤ R*(2*(r+1)+L+1)+3*R*(R+1) := by
    calc
      _ ≤ T.rows.card*(2*(T.scope.card+1)+L+1) +
          T.rows.card*(T.rows.card+1)*(2+1) := measured_image_bound _ _ _ _ (by simp)
      _ ≤ R*(2*(r+1)+L+1)+R*(R+1)*3 := by gcongr
      _ = _ := by ring
  have hsize : data.1.card ≤ R := by
    unfold data
    rw [measured_image_fst]
    exact Finset.card_image_le.trans hr
  let test (row : ScopeTuple D T.scope) : Scan :=
    let target := carriedLabel j.val data.1 (row j)
    (decide (f (row i) = target.1), 2*(T.scope.card+1)+L+target.2+1)
  have htest : (measuredAll T.rows test).2 ≤ R*(2*(r+1)+L+5*R+3) := by
    calc
      _ ≤ T.rows.card*((2*(r+1)+L+5*R+2)+1) := by
        apply measured_all_bound
        intro row _
        have hh := carried_label_bound data.1 (row j) hsize
        dsimp [test]
        omega
      _ ≤ _ := by gcongr
  unfold measuredTransport
  change (if (measuredAll T.rows test).1
    then (some (fun b => (carriedLabel j.val data.1 b).1), data.2+(measuredAll T.rows test).2+1)
    else (none, data.2+(measuredAll T.rows test).2+1)).2 ≤ _
  split <;> (unfold transportBudget; omega)

private theorem measured_edge_bound {d N r R : Nat} (T : ExplicitTable D) (s : StoredLabels D d)
    (x y : V) (L : Nat) (hn : s.entries.length ≤ N) (hs : T.scope.card ≤ r)
    (hr : T.rows.card ≤ R) : (measuredEdge T s x y L).2 ≤ edgeBudget N r R L := by
  unfold measuredEdge edgeBudget
  split
  next hx =>
    split
    next hy =>
      have hlookup := measure_entry_bound s x hn
      dsimp only
      split
      · dsimp only
        omega
      next f _ =>
        have ht := measured_transport_bound T ⟨x,hx⟩ ⟨y,hy⟩ f L hs hr
        dsimp only
        omega
    · dsimp only
      omega
  · dsimp only
    omega

private theorem measured_label_bound {d r R : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (s : StoredLabels D d) (y : V) (L : Nat) (hn : s.entries.length ≤ vars.length)
    (ht : ∀ T ∈ tables, T.scope.card ≤ r ∧ T.rows.card ≤ R) :
    (measuredLabel vars tables s y L).2 ≤
      (2*vars.length+1)+1 + vars.length*(tables.length*edgeBudget vars.length r R L+1) := by
  unfold measuredLabel
  have hlookup := measure_entry_bound s y hn
  dsimp only
  split
  · dsimp only
    omega
  · have hsearch (x : V) :
        (countedSearch (fun T => measuredEdge T s x y L) tables).2 ≤
          tables.length*edgeBudget vars.length r R L :=
      countedSearch_bound _ _ _ fun T hT =>
        measured_edge_bound T s x y L hn (ht T hT).1 (ht T hT).2
    have he := countedSearch_bound (fun x =>
       let c := countedSearch (fun T => measuredEdge T s x y L) tables
       (c.1, c.2+1)) vars (tables.length*edgeBudget vars.length r R L+1)
        (fun x _ => Nat.add_le_add_right (hsearch x) _)
    dsimp only at he ⊢
    omega

private theorem measured_run_bound {d r : Nat} (vars : List V) (tables : List (ExplicitTable D))
    (seed : Run D d) (ht : ∀ T ∈ tables, T.scope.card ≤ r ∧ T.rows.card ≤ d^r) :
    (measuredRun vars tables seed (d^r)).2 ≤ runBudget vars.length tables.length d r := by
  let R := d^r
  let L := labelReadCharge d R
  let B := stageBudget vars.length tables.length r R L
  have hb (k : Nat) : (measuredStages vars tables seed R k).2 ≤ 3*vars.length+1+k*B := by
    induction k with
    | zero => simp [measuredStages]
    | succ k ih =>
      have hs : (measuredStages vars tables seed R k).1.entries.length ≤ vars.length := by
        rw [measured_stages_fst]
        cases k <;> simp [storedStages]
      have hstep := measured_list_bound vars (fun y =>
        let a := measuredLabel vars tables (measuredStages vars tables seed R k).1 y L
        ((⟨y, a.1⟩ : Σ x, Option (Label d (D x))), a.2)) _
        (fun y _ => measured_label_bound vars tables _ y L hs ht)
      have hc := Nat.add_le_add_right hstep 1
      calc
        _ ≤ (3*vars.length+1+k*B) + B := by
          rw [measuredStages]
          dsimp only
          rw [Nat.add_assoc]
          exact Nat.add_le_add ih hc
        _ = _ := by
          rw [Nat.add_assoc]
          exact congrArg ((3*vars.length+1) + ·) (Nat.succ_mul k B).symm
  exact hb vars.length

private theorem measured_reached_bound [Fintype V] {d N : Nat} (s : StoredLabels D d)
    (hV : Fintype.card V ≤ N) (hn : s.entries.length ≤ N) :
    (measuredReached s).2 ≤ reachedBudget N := by
  unfold measuredReached reachedBudget
  calc
    _ ≤ Fintype.card V*((2*N+1+1)+2) := measured_filter_bound _ _ _
      (fun y _ => Nat.add_le_add_right (measure_entry_bound s y hn) _)
    _ ≤ _ := by gcongr

private theorem measured_project_bound {N r R : Nat} (U : Finset V)
    (T : ExplicitTable D) (hU : U.card ≤ N) (hs : T.scope.card ≤ r) (hr : T.rows.card ≤ R) :
    (measuredProjectTable U T).2 ≤ projectionBudget N r R := by
  let p := T.scope.subtype (· ∈ U)
  have hp : p.card ≤ r :=
    ((Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _)).trans hs
  let f (row : ScopeTuple D T.scope) : Measured (ScopeTuple (fun x : U => D x.val) p) :=
    (fun i => row ⟨i.val.val, Finset.mem_subtype.mp i.property⟩, p.card+1)
  have him := measured_image_bound T.rows f (p.card+1) (p.card+1) (fun _ _ => le_rfl)
  unfold measuredProjectTable projectionBudget
  calc
    _ ≤ 1+T.scope.card*(U.card+2) +
      (T.rows.card*(p.card+1+1) + T.rows.card*(T.rows.card+1)*(p.card+1+1)) :=
      Nat.add_le_add_left him _
    _ ≤ 1+r*(N+2) + (R*(r+2)+R*(R+1)*(r+2)) := by
      rw [show p.card+1+1 = p.card+2 by omega]
      gcongr
    _ = _ := by ring

private theorem measured_cap_bound [∀ x, Fintype (D x)] [Fintype V] {d N : Nat}
    (s : StoredLabels D d) (U : Finset V) (x : U) (a : D x.val) (y : U) (L : Nat)
    (hn : s.entries.length ≤ N) (hd : Fintype.card (D y.val) ≤ d) :
    (measuredCap s U x a y L).2 ≤ oneCapBudget N d L := by
  unfold measuredCap oneCapBudget
  split
  · dsimp only
    omega
  · have hx := measure_entry_bound s x.val hn
    have hy := measure_entry_bound s y.val hn
    have hb := measured_filter_bound (Finset.univ : Finset (D y.val))
      (fun b => (decide ((measureEntry s y.val).1.map (fun f => f b) =
        (measureEntry s x.val).1.map (fun f => f a)), L+2)) (L+2) (fun _ _ => le_rfl)
    rw [show L+2+2 = L+4 by omega, Finset.card_univ] at hb
    have hc := hb.trans (Nat.mul_le_mul_right (L+4) hd)
    dsimp only
    omega


private theorem measured_reply_bound {N M d r R C : Nat} (q : Query D) (oracle : Query D → Bool)
    (caps : ∀ y : q.retained, Measured (Finset (D y.val))) (hu : q.retained.card ≤ N)
    (hlen : q.tables.length ≤ M)
    (ht : ∀ T ∈ q.tables, T.scope.card ≤ r ∧ T.rows.card ≤ R)
    (hc : ∀ y, (caps y).2 ≤ C ∧ (caps y).1.card ≤ d) :
    (measuredReply q oracle caps).2 ≤ 1+2*N*(C+2)+M*(R*(r*(C+d+3)+1)+1) := by
  have hn : (Finset.univ : Finset q.retained).card ≤ N := by simpa using hu
  let singleton (y : q.retained) : Scan :=
    (decide ((caps y).1.card ≤ 1), (caps y).2+1)
  let nonempty (y : q.retained) : Scan :=
    (decide (caps y).1.Nonempty, (caps y).2+1)
  have h₁ := (measured_all_bound Finset.univ singleton (C+1)
    (fun y _ => Nat.add_le_add_right (hc y).1 _)).trans (Nat.mul_le_mul_right (C+1+1) hn)
  have h₂ := (measured_all_bound Finset.univ nonempty (C+1)
    (fun y _ => Nat.add_le_add_right (hc y).1 _)).trans (Nat.mul_le_mul_right (C+1+1) hn)
  let row (T : ExplicitTable (fun x : q.retained => D x.val))
      (t : ScopeTuple (fun x : q.retained => D x.val) T.scope) : Scan :=
    let s := measuredAll (Finset.univ : Finset T.scope) fun i =>
      (decide (t i ∈ (caps i.val).1), (caps i.val).2+(caps i.val).1.card+2)
    (s.1, s.2+1)
  have hrow (T : ExplicitTable (fun x : q.retained => D x.val)) (hT : T ∈ q.tables)
      (t : ScopeTuple (fun x : q.retained => D x.val) T.scope) :
      (row T t).2 ≤ r*(C+d+3)+1 := by
    have hcard : (Finset.univ : Finset T.scope).card ≤ r := by simpa using (ht T hT).1
    unfold row
    apply Nat.add_le_add_right
    exact (measured_all_bound _ _ (C+d+2) (fun i _ => by obtain ⟨h,h'⟩ := hc i.val; omega)).trans
      (Nat.mul_le_mul_right (C+d+2+1) hcard)
  have htab (T : ExplicitTable (fun x : q.retained => D x.val)) (hT : T ∈ q.tables) :
      (scanFinset T.rows (row T)).2 ≤ R*(r*(C+d+3)+1) :=
    (scan_finset_bound _ _ _ (fun t _ => hrow T hT t)).trans
      (Nat.mul_le_mul_right _ (ht T hT).2)
  have h₃ := (measured_list_all_bound q.tables (fun T => scanFinset T.rows (row T)) _ htab).trans
    (Nat.mul_le_mul_right _ hlen)
  unfold measuredReply
  dsimp only
  rw [show 2*N*(C+2) = N*(C+1+1)+N*(C+1+1) by ring]
  split
  · change 1+(measuredAll Finset.univ singleton).2+(measuredAll Finset.univ nonempty).2+
      (measuredListAll q.tables (fun T => scanFinset T.rows (row T))).2 ≤ _
    omega
  · change (measuredAll Finset.univ singleton).2+1 ≤ _
    omega

private theorem measured_replay_bound [Fintype V] [∀ x, Fintype (D x)] {d r N M : Nat}
    (rec : FailedPin D d) (a : D rec.tested.val) (oracle : Query D → Bool)
    (hV : Fintype.card V ≤ N) (hn : rec.labels.entries.length ≤ N) (hlen : rec.tables.length ≤ M)
    (ht : ∀ T ∈ rec.tables, T.scope.card ≤ r ∧ T.rows.card ≤ d^r)
    (hd : ∀ x, Fintype.card (D x) ≤ d) :
    (measuredReplay rec a oracle (d^r)).2 ≤ replayBudget N M d r := by
  let R := d^r
  let L := labelReadCharge d R
  let C := oneCapBudget N d L
  let U := reached rec.labels
  let cap (y : U) := measuredCap rec.labels U rec.tested a y L
  have hU : U.card ≤ N := (Finset.card_le_univ _).trans hV
  have hcap (y : U) : (cap y).2 ≤ C ∧ (cap y).1.card ≤ d :=
    ⟨measured_cap_bound _ _ _ _ _ _ hn (hd y.val), (Finset.card_le_univ _).trans (hd y.val)⟩
  have hset : (∑ y : U, ((cap y).2+1)) ≤ N*(C+1) := by
    calc
      _ ≤ ∑ _y : U, (C+1) := Finset.sum_le_sum fun y _ => Nat.add_le_add_right (hcap y).1 1
      _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, Nat.cast_id]
        using Nat.mul_le_mul_right (C+1) hU
  have hreach := measured_reached_bound rec.labels hV hn
  have hreply := measured_reply_bound (measuredRepin rec a R).1 oracle cap hU hlen ht hcap
  unfold measuredReplay measuredRepin replayBudget
  change (measuredReached rec.labels).2 + (∑ y : U, ((cap y).2+1)) +
      (measuredReply (measuredRepin rec a R).1 oracle cap).2 ≤ _
  exact Nat.add_le_add (Nat.add_le_add hreach hset) hreply

private theorem measured_all_count {X : Type*} (s : Finset X) (f : X → Scan) :
    (measuredAll s f).2 = ∑ x ∈ s, ((f x).2+1) :=
  scanFinset_count s (fun x => (!(f x).1, (f x).2+1))

private theorem measured_seeds_bound {X : Type u} [Fintype X] [DecidableEq X] {d n : Nat}
    (w : (Fin n → X) → X) (h : Fintype.card X ≤ d) :
    (measuredSeeds (d := d) w).2 ≤ seedBudget d n := by
  let k := Fintype.card X
  let A := (d+1)^d
  let T := d^n
  let read := d+1
  let s := (Finset.univ : Finset (Label d X))
  have ha : s.card ≤ A := by
    simp only [s, Finset.card_univ, Label, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) h
  have ht : k^n ≤ T := Nat.pow_le_pow_left h _
  let proper := d*(d*(2*read+3)+1)
  let pres := T*(T*(n*(2*read+2*n+3)+2*read+2*n+5)+1)
  let ref := d*(d*(4*read+5)+1)
  have hproper (f : Label d X) : (measuredProper f (k+1)).2 ≤ proper := by
    unfold measuredProper proper
    simp only [scanFinset_count, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    unfold read
    gcongr <;> exact h
  have hpres (f : Label d X) : (measuredPreserved w f (k+1)).2 ≤ pres := by
    unfold measuredPreserved pres
    simp only [measured_all_count, measuredImplies, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
    change k^n*(k^n*(n*(2*(k+1)+2*n+2+1)+(2*(k+1)+2*n+3)+1+1)+1) ≤ _
    calc
      _ ≤ T*(T*(n*(2*read+2*n+2+1)+(2*read+2*n+3)+1+1)+1) := by
        have hk : k+1 ≤ read := Nat.add_le_add_right h _
        gcongr
      _ = _ := by ring
  have href (f g : Label d X) : (measuredRefines f g (k+1)).2 ≤ ref := by
    unfold measuredRefines ref read
    simp only [measured_all_count, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    change k*(k*(4*(k+1)+4+1)+1) ≤ _
    rw [show 4*(k+1)+4+1 = 4*(k+1)+5 by omega]
    gcongr <;> exact h
  let pool := measuredFilter s fun f => measuredBoth (measuredProper f (k+1)) (measuredPreserved w f (k+1))
  have hpoolsize : pool.1.card ≤ A := by
    unfold pool
    rw [measured_filter_fst]
    exact (Finset.card_filter_le _ _).trans ha
  have hpool : pool.2 ≤ A*(proper+pres+3) :=
    (measured_filter_bound s _ (proper+pres+1) (fun f _ =>
      Nat.add_le_add_right (Nat.add_le_add (hproper f) (hpres f)) _)).trans
      (Nat.mul_le_mul_right _ ha)
  have hbest := (measured_filter_bound pool.1
    (fun f => measuredAll pool.1 fun g =>
      measuredImplies (measuredRefines f g (k+1)) (measuredRefines g f (k+1)))
      (A*(2*ref+2)) (fun f _ => by
        refine (measured_all_bound pool.1 _ (2*ref+1) (fun g _ => ?_)).trans
          (Nat.mul_le_mul_right (2*ref+1+1) hpoolsize)
        have h₁ := href f g
        have h₂ := href g f
        unfold measuredImplies
        dsimp only
        omega)).trans (Nat.mul_le_mul_right (A*(2*ref+2)+2) hpoolsize)
  have henum : (s.card+1)*(k+1)^2 + (k^n+1)*(n+1)^2 ≤
        (A+1)*(d+1)^2+(T+1)*(n+1)^2 := by gcongr
  unfold measuredSeeds seedBudget
  change (s.card+1)*(k+1)^2 + (k^n+1)*(n+1)^2 + pool.2 + _ + 1 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add henum hpool) hbest) _

private theorem measured_starts_bound [Fintype V] [∀ x, Fintype (D x)] {d n N : Nat}
    (w : DomainOperations D n) (hV : Fintype.card V ≤ N) (hd : ∀ x, Fintype.card (D x) ≤ d) :
    (measuredStarts (d := d) w).2 ≤ startsBudget N d n := by
  let A := (d+1)^d
  have hseedsize (x : V) : (measuredSeeds (d := d) (w x)).1.card ≤ A := by
    calc
      _ ≤ Fintype.card (Label d (D x)) := Finset.card_le_univ _
      _ = (d+1)^Fintype.card (D x) := by simp only [Label, Fintype.card_fun, Fintype.card_fin]
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (hd x)
  let f (x : V) :=
    let seeds := measuredSeeds (d := d) (w x)
    (seeds.1.val.map fun f => (⟨x,f⟩ : Run D d), seeds.2+seeds.1.card)
  let scan := measuredBagMap (Finset.univ : Finset V).val f
  have hscan := (measured_bag_bound (Finset.univ : Finset V).val f (seedBudget d n+A)
    (fun x _ => Nat.add_le_add (measured_seeds_bound (w x) (hd x)) (hseedsize x))).trans
    (Nat.mul_le_mul_right (seedBudget d n+A+1) hV)
  have hjoin : scan.1.join.card ≤ N*A := by
    unfold scan
    rw [measured_bag_fst, Multiset.card_join, Multiset.map_map]
    exact (bag_sum_le _ _ A (fun x _ => by
      change ((measuredSeeds (d := d) (w x)).1.val.map _).card ≤ A
      simpa using hseedsize x)).trans (Nat.mul_le_mul_right A hV)
  unfold measuredStarts startsBudget
  change scan.2 + scan.1.join.card*(scan.1.join.card+1)*(Fintype.card V+2*d+2) ≤
    N*(seedBudget d n+A+1) + (N*A)*(N*A+1)*(N+2*d+2)
  exact Nat.add_le_add hscan
    (Nat.mul_le_mul (Nat.mul_le_mul hjoin (Nat.add_le_add_right hjoin _)) (by omega))


private theorem measured_projection_list_bound {r R N : Nat}
    (U : Finset V) (tables : List (ExplicitTable D))
    (hU : U.card ≤ N) (ht : ∀ T ∈ tables, T.scope.card ≤ r ∧ T.rows.card ≤ R) :
    (measuredListMap tables (measuredProjectTable U)).2 ≤
      tables.length*(projectionBudget N r R+1) :=
  measured_list_bound _ _ _ fun T hT =>
    measured_project_bound U T hU (ht T hT).1 (ht T hT).2

private theorem measured_prepare_bound [Fintype V] {d r : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (p : Pin D d) (hV : Fintype.card V ≤ vars.length)
    (ht : ∀ T ∈ tables, T.scope.card ≤ r ∧ T.rows.card ≤ d^r) :
    (measuredPreparePin vars tables p (d^r)).2 ≤ prepareBudget vars.length tables.length d r := by
  let s := (measuredRun vars tables p.1 (d^r)).1
  let U := reached s
  have hU : U.card ≤ vars.length := (Finset.card_le_univ _).trans hV
  have hl : s.entries.length ≤ vars.length := by
    rw [show s = run vars tables p.1 from measured_run_fst vars tables p.1 (d^r)]
    have hlength (k : Nat) :
        (storedStages vars tables p.1 k).entries.length = vars.length := by
      cases k <;> simp [storedStages]
    exact (hlength vars.length).le
  have hr := measured_run_bound vars tables p.1 ht
  have hreach := measured_reached_bound s hV hl
  have hproj := measured_projection_list_bound U tables hU ht
  unfold measuredPreparePin prepareBudget
  dsimp only
  split
  · change (measuredRun vars tables p.1 (d^r)).2 + (measuredReached s).2 + U.card +
      (measuredListMap tables (measuredProjectTable U)).2 + 1 ≤ _
    omega
  · change (measuredRun vars tables p.1 (d^r)).2 + (measuredReached s).2 + U.card + 1 ≤ _
    omega

private theorem prepared_replay_bound [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (p : Pin D d) (rec : FailedPin D d) (he : preparePin vars tables p = some rec)
    (a : D rec.tested.val) (oracle : Query D → Bool) :
    (measuredReplay rec a oracle (d^r)).2 ≤ replayBudget vars.length tables.length d r := by
  have hm : p.2.1 ∈ reached (run vars tables p.1) := by
    by_contra hc
    simp [preparePin, hc] at he
  rw [prepared_pin vars tables p hm] at he
  cases Option.some.inj he
  obtain ⟨_, _, _, hlen, _, hshape⟩ := enumerationBounds vars tables w r h
  obtain ⟨_, hM, htable, _⟩ := hshape p.1 ⟨p.2.1,hm⟩ p.2.2
  have hN : Fintype.card V ≤ vars.length := (card_eq_length h.1 h.2.1).le
  exact measured_replay_bound _ a oracle hN (hlen p.1 vars.length).le hM.le htable h.2.2.2.1

private theorem measured_failure_bound [Fintype V] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r) (oracle : Query D → Bool) (p : Pin D d) :
    (measuredFailure vars tables oracle p (d^r)).2 ≤
      prepareBudget vars.length tables.length d r + replayBudget vars.length tables.length d r + 1 := by
  have hN : Fintype.card V ≤ vars.length := (card_eq_length h.1 h.2.1).le
  obtain ⟨_, _, _, _, hrows, _⟩ := enumerationBounds vars tables w r h
  have hT (T : ExplicitTable D) (hT' : T ∈ tables) : T.scope.card ≤ r ∧ T.rows.card ≤ d^r :=
    ⟨(h.2.2.2.2.1 T hT').2, hrows T hT'⟩
  have hp := measured_prepare_bound vars tables p hN hT
  unfold measuredFailure
  dsimp only
  split
  · dsimp only
    omega
  next rec eq =>
    have he : preparePin vars tables p = some rec := (measured_prepare_fst vars tables p _).symm.trans eq
    have hr := prepared_replay_bound vars tables w r h p rec he rec.value oracle
    dsimp only
    omega

theorem measuredQueriesCorrect : IrreducibilityQueriesSpec.measuredQueriesCorrect := by
  intro V D _ _ _ _ d n vars tables w r h seed x a
  dsimp only
  refine ⟨measured_query_fst _ _ _ _ _, ?_⟩
  obtain ⟨_, _, _, hlen, hrows, _⟩ := enumerationBounds vars tables w r h
  have hv : Fintype.card V ≤ vars.length := (card_eq_length h.1 h.2.1).le
  have ht (T : ExplicitTable D) (hT' : T ∈ tables) : T.scope.card ≤ r ∧ T.rows.card ≤ d^r :=
    ⟨(h.2.2.2.2.1 T hT').2, hrows T hT'⟩
  let s := run vars tables seed
  let U := reached s
  let L := labelReadCharge d (d^r)
  let C := oneCapBudget vars.length d L
  let cap (y : U) := measuredCap s U x a y L
  have hs : s.entries.length ≤ vars.length := (hlen seed vars.length).le
  have hU : U.card ≤ vars.length := (Finset.card_le_univ _).trans hv
  have hcaps : (∑ y : U, ((cap y).2+1)) ≤ vars.length*(C+1) := by
    calc
      _ ≤ ∑ _y : U, (C+1) := Finset.sum_le_sum fun y _ =>
        Nat.add_le_add_right (measured_cap_bound s U x a y L hs (h.2.2.2.1 y.val)) 1
      _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, Nat.cast_id]
        using Nat.mul_le_mul_right (C+1) hU
  change (measuredReached s).2 + (measuredListMap tables (measuredProjectTable U)).2 +
    (∑ y : U, ((cap y).2+1)) ≤ _
  exact Nat.add_le_add
    (Nat.add_le_add (measured_reached_bound s hv hs) (measured_projection_list_bound U tables hU ht)) hcaps

theorem measuredRecordsCorrect : IrreducibilityQueriesSpec.measuredRecordsCorrect := by
  intro V D _ _ _ _ d n vars tables w r h oracle
  dsimp only
  refine ⟨measured_records_fst _ _ _ _ _, ?_⟩
  let N := vars.length
  let M := tables.length
  let R := d^r
  let P := (N*(d+1)^d)*(N*d)
  let B := prepareBudget N M d r + replayBudget N M d r
  let start := measuredStarts (d := d) w
  let values : Finset (Σ x, D x) := Finset.univ
  let raw := start.1.product values
  have hV := card_eq_length h.1 h.2.1
  have hd := h.2.2.2.1
  have hv : values.card ≤ N*d := by
    change Fintype.card (Σ x, D x) ≤ vars.length*d
    rw [Fintype.card_sigma, ← hV]
    exact (Finset.sum_le_sum (g := fun _ => d) fun x _ => hd x).trans_eq (by simp)
  have hs : start.1.card ≤ N*(d+1)^d := by
    rw [show start.1 = starts w from measured_starts_fst w]
    exact (enumerationBounds vars tables w r h).1
  have hraw : raw.card ≤ P :=
    (Finset.card_product start.1 values).trans_le (Nat.mul_le_mul hs hv)
  have hstart := measured_starts_bound (d := d) w hV.le hd
  have hw := (measured_filtermap_bound raw.val (fun p => measuredFailure vars tables oracle p R)
    (B+1) (fun p _ => measured_failure_bound vars tables w r h oracle p)).trans
      (Nat.mul_le_mul_right (B+1+2) hraw)
  change start.2 + values.card + raw.card +
      (measuredFilterMap raw.val (fun p => measuredFailure vars tables oracle p R)).2 + 1 ≤
    startsBudget N d n + N*d + P + P*(B+3) + 1
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hstart hv) hraw) hw) 1

theorem measuredFamilyCorrect : IrreducibilityQueriesSpec.measuredFamilyCorrect := by
  intro V D _ _ _ _ d n vars tables w r h oracle rec hrec
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [IrreducibilityQueriesSpec.measuredPinFamily, measured_bag_fst, measured_replay_fst]
  · change rec ∈ (failures vars tables w oracle).val.filterMap (preparePin vars tables) at hrec
    obtain ⟨p, _, hp⟩ := (Multiset.mem_filterMap _ _).mp hrec
    refine (measured_bag_bound (Finset.univ : Finset (D rec.tested.val)).val
      (fun a => let t := measuredReplay rec a oracle (d^r); ((a,t.1),t.2)) _
      (fun a _ => prepared_replay_bound vars tables w r h p rec hp a oracle)).trans ?_
    exact Nat.mul_le_mul_right _ (h.2.2.2.1 rec.tested.val)

end MeasuredScans
end TopicsUA.CSP.IrreducibilityQueries
