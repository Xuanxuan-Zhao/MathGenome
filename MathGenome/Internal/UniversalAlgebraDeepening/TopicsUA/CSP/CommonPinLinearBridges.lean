import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CommonPinLinearBridges
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.TableProjections

namespace TopicsUA.CSP

open UniversalAlgebra CommonPinLinearBridgesSpec

universe s u v

namespace Bridges

private theorem converse_bridge {S : UniversalAlgebra.Signature.{s}}
    {X Y : Type u} {M : Algebra S X} {N : Algebra S Y}
    {σ : Congruence M} {τ : Congruence N} {R : Set ((X × X) × (Y × Y))}
    (h : IsBridge σ τ R) : IsBridge τ σ (Prod.swap ⁻¹' R) := by
  obtain ⟨hσ, hτ, hc, hs, hl, hr, ht⟩ := h
  have hleft : leftProjection (Prod.swap ⁻¹' R) = rightProjection R := by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q.swap, hq, e⟩,
      fun ⟨q, hq, e⟩ => ⟨q.swap, by simpa using hq, e⟩⟩
  have hright : rightProjection (Prod.swap ⁻¹' R) = leftProjection R := by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q.swap, hq, e⟩,
      fun ⟨q, hq, e⟩ => ⟨q.swap, by simpa using hq, e⟩⟩
  refine ⟨hτ, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · intro f a ha
    exact hc f (fun j => (a j).swap) ha
  · intro a a' b b' c c' d d' ha hb hd he hmem
    exact hs hd he ha hb hmem
  · change congruenceGraph τ ⊂ leftProjection (Prod.swap ⁻¹' R)
    rw [hleft]
    exact hr
  · change congruenceGraph σ ⊂ rightProjection (Prod.swap ⁻¹' R)
    rw [hright]
    exact hl
  · exact fun p q hpq => (ht q p hpq).symm

end Bridges

namespace TableInstance

open private map_reachable from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions

variable {V : Type v} {D : V → Type u} {I : TableInstance D}
variable {S : UniversalAlgebra.Signature.{s}} {A : ∀ x, Algebra S (D x)}

private theorem incidence_edge (k : I.Index) (x : {x // I.Used x})
    (hx : x.val ∈ (I.table k).scope) :
    I.scopeIncidenceGraph.Adj (.inr k) (.inl x) := hx

private theorem crucial_incidenceConnected [∀ x, Finite (D x)] {U : ∀ x, Set (D x)}
    (h : I.Crucial A U) : I.IncidenceConnected := by
  classical
  obtain ⟨⟨k⟩, h⟩ := h
  change I.scopeIncidenceGraph.Connected
  have reaches : ∀ a, I.scopeIncidenceGraph.Reachable (.inr k) a := by
    have reachesTable (l : I.Index) :
        I.scopeIncidenceGraph.Reachable (.inr k) (.inr l) := by
      by_contra hkl
      obtain ⟨a, ha, haU⟩ := ((I.replaceByWeakenings A l).cap_solvable_iff U).mp (h l).2.1
      obtain ⟨b, hb, hbU⟩ := ((I.replaceByWeakenings A k).cap_solvable_iff U).mp (h k).2.1
      have ha' := ((I.replaceByWeakenings_solutions_iff A l a).mp ha).1
      have hb' := ((I.replaceByWeakenings_solutions_iff A k b).mp hb).1
      -- Each component keeps the witness that weakens a table outside it.
      let c : I.Assignment := fun x =>
        if hx : I.Used x then
          if I.scopeIncidenceGraph.Reachable (.inr k) (.inl ⟨x, hx⟩) then a x else b x
        else b x
      have hcU (x : V) : c x ∈ U x := by
        unfold c
        split
        · split
          · exact haU x
          · exact hbU x
        · exact hbU x
      apply (h k).1
      apply (I.cap_solvable_iff U).mpr
      refine ⟨c, ?_, hcU⟩
      intro j
      change (I.table j).holds c
      by_cases hj : I.scopeIncidenceGraph.Reachable (.inr k) (.inr j)
      · have hjl : j ≠ l := fun e => hkl (e ▸ hj)
        have he : (fun i : (I.table j).scope => c i.val) = fun i : (I.table j).scope => a i.val := by
          funext i
          have hu : I.Used i.val := ⟨j, i.property⟩
          have hi := hj.trans (incidence_edge j ⟨i.val, hu⟩ i.property).reachable
          simp [c, hu, hi]
        change (fun i : (I.table j).scope => c i.val) ∈ (I.table j).rows
        rw [he]
        exact ha' j hjl
      · have hjk : j ≠ k := fun e => hj (e ▸ SimpleGraph.Reachable.rfl)
        have he : (fun i : (I.table j).scope => c i.val) = fun i : (I.table j).scope => b i.val := by
          funext i
          have hu : I.Used i.val := ⟨j, i.property⟩
          have hi : ¬ I.scopeIncidenceGraph.Reachable (.inr k) (.inl ⟨i.val, hu⟩) :=
            fun hi => hj (hi.trans (incidence_edge j ⟨i.val, hu⟩ i.property).symm.reachable)
          simp [c, hu, hi]
        change (fun i : (I.table j).scope => c i.val) ∈ (I.table j).rows
        rw [he]
        exact hb' j hjk
    rintro (x | l)
    · obtain ⟨l, hx⟩ := x.property
      exact (reachesTable l).trans (incidence_edge l x hx).reachable
    · exact reachesTable l
  exact { preconnected := fun a b => (reaches a).symm.trans (reaches b)
          nonempty := ⟨.inr k⟩ }

private theorem bridgeGraph_connected_of_incidenceConnected
    (h : I.IncidenceConnected) (hne : Nonempty I.Index)
    (hbridge : ∀ (k l : I.Index) (x : V) (hk : x ∈ (I.table k).scope)
      (hl : x ∈ (I.table l).scope), I.ReflexiveBridgeAt A k l x hk hl) :
    (I.bridgeGraph A).Connected := by
  classical
  let f : {x // I.Used x} ⊕ I.Index → I.Index
    | .inl x => x.property.choose
    | .inr k => k
  have hedge (k : I.Index) (x : {x // I.Used x}) (hx : x.val ∈ (I.table k).scope) :
      (I.bridgeGraph A).Reachable (f (.inl x)) (f (.inr k)) := by
    by_cases he : x.property.choose = k
    · change (I.bridgeGraph A).Reachable x.property.choose k
      rw [he]
    · have hl := x.property.choose_spec
      exact SimpleGraph.Adj.reachable (G := I.bridgeGraph A)
        ⟨he, x.val, hl, hx, hbridge _ _ x.val hl hx⟩
  have hf : ∀ a b, I.scopeIncidenceGraph.Adj a b →
      (I.bridgeGraph A).Reachable (f a) (f b) := by
    rintro (x | k) (y | l) hxy
    · exact False.elim hxy
    · exact hedge l x hxy
    · exact (hedge k y hxy).symm
    · exact False.elim hxy
  change I.scopeIncidenceGraph.Connected at h
  exact { preconnected := fun k l => map_reachable f hf (h (.inr k) (.inr l))
          nonempty := hne }

private theorem reflexiveBridgeAt_of_common_pin {z x : V}
    {σ : Congruence (A z)} (hσ : Bridges.IsIrreducible σ) (hc : I.CycleConsistent)
    {k l : I.Index} {hk : x ∈ (I.table k).scope} {hl : x ∈ (I.table l).scope}
    {θ η : Congruence (A x)}
    (hθ : (I.table k).IsRowCongruence A ⟨x, hk⟩ θ)
    (hη : (I.table l).IsRowCongruence A ⟨x, hl⟩ η)
    {R Q : Set ((D z × D z) × (D x × D x))} {p q : I.Walk z x}
    (hR : Bridges.IsBridge σ θ R) (hQ : Bridges.IsBridge σ η Q)
    (hp : ∀ a b, p.rel a b → (a, b) ∈ Bridges.diagonal R)
    (hq : ∀ a b, q.rel a b → (a, b) ∈ Bridges.diagonal Q) :
    I.ReflexiveBridgeAt A k l x hk hl := by
  obtain ⟨hcomp, hdiag⟩ := (Bridges.converse_bridge hR).comp_with_diagonal hQ hσ
  refine ⟨θ, η, hθ, hη, _, hcomp, ?_⟩
  intro ab hab
  rcases ab with ⟨a, b⟩
  change a = b at hab
  subst b
  change (a, a) ∈ Bridges.diagonal (SetRel.comp (Prod.swap ⁻¹' R) Q)
  rw [hdiag]
  obtain ⟨c, hpc, hqc⟩ := (Walk.rel_append p.reverse q a a).mp (hc.2 x _ a)
  exact ⟨c, hp c a ((p.rel_reverse c a).mp hpc), hq c a hqc⟩

private theorem mem_usedVariables (x : V) : x ∈ usedVariables I ↔ I.Used x := by
  classical
  simp [usedVariables, Used, UsedSpec]

private noncomputable def supportedIndexEquiv (I : TableInstance D) :
    I.Index ≃ (supportedProjection I).toInstance.Index :=
  finCongr (by simp [supportedProjection, ProjectionInstance.toInstanceSpec])

private theorem supported_table (k : I.Index) :
    (supportedProjection I).toInstance.table (supportedIndexEquiv I k) =
      (supportedOccurrence I k).table := by
  simp [table, supportedProjection, ProjectionInstance.toInstanceSpec, supportedIndexEquiv,
    List.get_eq_getElem]
  rfl

private theorem supported_scope_mem (k : I.Index) (x : usedVariables I) :
    x ∈ ((supportedOccurrence I k).table).scope ↔ x.val ∈ (I.table k).scope := by
  classical
  exact Finset.mem_subtype

private noncomputable def supportedScopeEquiv (k : I.Index) :
    ((supportedOccurrence I k).table).scope ≃ (I.table k).scope where
  toFun i := ⟨i.val.val, (supported_scope_mem k i.val).mp i.property⟩
  invFun i := by
    let x : usedVariables I := ⟨i.val, (mem_usedVariables i.val).mpr ⟨k, i.property⟩⟩
    exact ⟨x, (supported_scope_mem k x).mpr i.property⟩
  left_inv i := rfl
  right_inv i := rfl

private theorem supported_rows (k : I.Index)
    (r : ScopeTuple (fun x : usedVariables I => D x.val) (supportedOccurrence I k).scope) :
    r ∈ (supportedOccurrence I k).table.rows ↔
      (fun i : (I.table k).scope => r ((supportedScopeEquiv k).symm i)) ∈ (I.table k).rows := by
  change (∃ a ∈ (I.table k).rows, ∀ i : (supportedOccurrence I k).scope,
      a ⟨i.val.val, (supportedOccurrence I k).included i⟩ = r i) ↔ _
  constructor
  · rintro ⟨a, ha, he⟩
    have ea : a = fun i : (I.table k).scope => r ((supportedScopeEquiv k).symm i) :=
      funext fun i => he ((supportedScopeEquiv k).symm i)
    exact ea ▸ ha
  · intro hr
    exact ⟨_, hr, fun i => rfl⟩

private theorem supported_allUsed : (supportedProjection I).AllUsed := by
  intro x
  obtain ⟨k, hk⟩ := (mem_usedVariables x.val).mp x.property
  exact ⟨supportedOccurrence I k, List.mem_ofFn.mpr ⟨k, rfl⟩,
    (supported_scope_mem k x).mpr hk⟩

private theorem supported_used (x : usedVariables I) : (supportedProjection I).toInstance.Used x := by
  obtain ⟨k, hk⟩ := (mem_usedVariables x.val).mp x.property
  refine ⟨supportedIndexEquiv I k, ?_⟩
  rw [supported_table]
  exact (supported_scope_mem k x).mpr hk

private theorem supported_incidenceConnected (h : I.IncidenceConnected) :
    (supportedProjection I).toInstance.IncidenceConnected := by
  let J := (supportedProjection I).toInstance
  let f : {x // I.Used x} ⊕ I.Index → {x // J.Used x} ⊕ J.Index :=
    Sum.map (fun x => .mk ⟨x.val, (mem_usedVariables x.val).mpr x.property⟩ (supported_used _))
      (supportedIndexEquiv I)
  have hf : Function.Surjective f := by
    rintro (x | j)
    · exact ⟨.inl ⟨x.val.val, (mem_usedVariables x.val.val).mp x.val.property⟩, rfl⟩
    · obtain ⟨k, hk⟩ := (supportedIndexEquiv I).surjective j
      exact ⟨.inr k, congrArg Sum.inr hk⟩
  have hedge (x : {x // I.Used x}) (k : I.Index)
      (hk : x.val ∈ (I.table k).scope) :
      J.scopeIncidenceGraph.Adj (f (.inl x)) (f (.inr k)) := by
    let y : usedVariables I := ⟨x.val, (mem_usedVariables x.val).mpr x.property⟩
    change y ∈ (J.table (supportedIndexEquiv I k)).scope
    rw [supported_table]
    exact (supported_scope_mem k y).mpr hk
  let g : I.scopeIncidenceGraph →g J.scopeIncidenceGraph :=
    ⟨f, by
      rintro (x | k) (y | l) he
      · exact False.elim he
      · exact hedge x l he
      · exact (hedge y k he).symm
      · exact False.elim he⟩
  change I.scopeIncidenceGraph.Connected at h
  exact h.map g hf

private theorem supported_subdirect_imp [∀ x, Nonempty (D x)]
    (hu : ∃ x, I.Used x) (h : (supportedProjection I).toInstance.SubdirectSolutions) :
    I.SubdirectSolutions := by
  classical
  apply (I.subdirectSolutions_iff_on_used hu fun _ => inferInstance).mpr
  intro x hx b
  let y : usedVariables I := ⟨x, (mem_usedVariables x).mpr hx⟩
  obtain ⟨s, hs, hsb⟩ := h y b
  let a : I.Assignment := fun j =>
    if hj : j ∈ usedVariables I then s ⟨j, hj⟩ else Classical.choice (inferInstance : Nonempty (D j))
  refine ⟨a, ?_, ?_⟩
  · intro k
    have hk := hs (supportedIndexEquiv I k)
    change ((supportedProjection I).toInstance.table (supportedIndexEquiv I k)).holds s at hk
    rw [supported_table] at hk
    have hr := (supported_rows k (fun i : (supportedOccurrence I k).scope => s i.val)).mp hk
    change (fun i : (I.table k).scope => a i.val) ∈ (I.table k).rows
    have he : (fun i : (I.table k).scope => a i.val) =
        fun i : (I.table k).scope => s ((supportedScopeEquiv k).symm i).val := by
      funext i
      have hi := (mem_usedVariables i.val).mpr ⟨k, i.property⟩
      exact dite_eq_left hi
    rw [he]
    exact hr
  · change a y.val = b
    exact (dite_eq_left y.property).trans hsb

private theorem supported_rectangular (k : I.Index) (h : (I.table k).Rectangular) :
    (supportedOccurrence I k).table.Rectangular := by
  classical
  intro p hp a b c d ha hb hc hab hac
  let q : Finset V := p.image Subtype.val
  have hq : q ⊆ (I.table k).scope := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (supported_scope_mem k y).mp (hp hy)
  have hmem (i : (I.table k).scope) :
      i.val ∈ q ↔ ((supportedScopeEquiv k).symm i).val ∈ p := by
    constructor
    · intro hi
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hi
      exact (Subtype.ext he : y = ((supportedScopeEquiv k).symm i).val) ▸ hy
    · intro hi
      exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  apply (supported_rows k d).mpr
  refine h q hq _ _ _ _ ((supported_rows k a).mp ha) ((supported_rows k b).mp hb)
    ((supported_rows k c).mp hc) ?_ ?_
  · exact fun i hi => hab ((supportedScopeEquiv k).symm i) ((hmem i).mp hi)
  · exact fun i hi => hac ((supportedScopeEquiv k).symm i) (fun hp => hi ((hmem i).mpr hp))

private theorem sameColumn_iff_rows {X : Type*} {E : X → Type*}
    (T : Table E) (i : T.scope) (a b : E i.val) :
    T.sameColumn i a b ↔
      ∃ r ∈ T.rows, ∃ t ∈ T.rows, r i = a ∧ t i = b ∧ ∀ j : T.scope, j ≠ i → r j = t j := by
  constructor
  · rintro ⟨c, ⟨r, hr, hra, hrc⟩, ⟨t, ht, htb, htc⟩⟩
    exact ⟨r, hr, t, ht, hra, htb, fun j hj => (hrc ⟨j, hj⟩).trans (htc ⟨j, hj⟩).symm⟩
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    exact ⟨fun j => r j.val, ⟨r, hr, hra, fun _ => rfl⟩,
      ⟨t, ht, htb, fun j => (hrt j.val j.property).symm⟩⟩

private theorem supported_sameColumn (k : I.Index) (i : (supportedOccurrence I k).table.scope)
    (a b : D i.val.val) :
    (supportedOccurrence I k).table.sameColumn i a b ↔
      (I.table k).sameColumn (supportedScopeEquiv k i) a b := by
  let e := supportedScopeEquiv k
  refine (sameColumn_iff_rows (supportedOccurrence I k).table i a b).trans
    ((Iff.trans ?_ (sameColumn_iff_rows (I.table k) (e i) a b).symm))
  constructor
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    refine ⟨_, (supported_rows k r).mp hr, _, (supported_rows k t).mp ht,
      ?_, ?_, ?_⟩
    · exact hra
    · exact htb
    · intro j hj
      exact hrt (e.symm j) (fun he => hj (e.symm.injective (show e.symm j = e.symm (e i) from he)))
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    let r' : ScopeTuple (fun x : usedVariables I => D x.val) (supportedOccurrence I k).scope :=
      fun j => r (e j)
    let t' : ScopeTuple (fun x : usedVariables I => D x.val) (supportedOccurrence I k).scope :=
      fun j => t (e j)
    exact ⟨r', (supported_rows k r').mpr hr, t', (supported_rows k t').mpr ht, hra, htb,
      fun j hj => hrt (e j) (fun he => hj (e.injective he))⟩

private theorem supported_reflexiveBridgeAt
    (h : ∀ (k l : I.Index) (x : V) (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope),
      I.ReflexiveBridgeAt A k l x hk hl)
    (k l : (supportedProjection I).toInstance.Index) (x : usedVariables I)
    (hk : x ∈ ((supportedProjection I).toInstance.table k).scope)
    (hl : x ∈ ((supportedProjection I).toInstance.table l).scope) :
    (supportedProjection I).toInstance.ReflexiveBridgeAt (fun y => A y.val) k l x hk hl := by
  obtain ⟨k, rfl⟩ := (supportedIndexEquiv I).surjective k
  obtain ⟨l, rfl⟩ := (supportedIndexEquiv I).surjective l
  have hk' := supported_table k
  have hl' := supported_table l
  simp only [ReflexiveBridgeAt, CrucialInstanceSpec.reflexiveBridgeAt] at *
  revert hk hl
  rw [hk', hl']
  intro hk hl
  let i : (supportedOccurrence I k).scope := ⟨x, hk⟩
  let j : (supportedOccurrence I l).scope := ⟨x, hl⟩
  obtain ⟨θ, η, hθ, hη, R, hR, href⟩ :=
    h k l x.val (supportedScopeEquiv k i).property (supportedScopeEquiv l j).property
  exact ⟨θ, η, fun a b => (hθ a b).trans (supported_sameColumn k i a b).symm,
    fun a b => (hη a b).trans (supported_sameColumn l j a b).symm, R, hR, href⟩

private theorem supported_bridgeConnected
    (hc : I.IncidenceConnected) (hb : I.BridgeConnected A)
    (h : ∀ (k l : I.Index) (x : V) (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope),
      I.ReflexiveBridgeAt A k l x hk hl) :
    (supportedProjection I).toInstance.BridgeConnected (fun x => A x.val) := by
  refine ⟨?_, bridgeGraph_connected_of_incidenceConnected (supported_incidenceConnected hc)
    (hb.2.nonempty.map (supportedIndexEquiv I)) (supported_reflexiveBridgeAt h)⟩
  intro k
  obtain ⟨k, rfl⟩ := (supportedIndexEquiv I).surjective k
  rw [supported_table]
  refine ⟨supported_rectangular k (hb.1 k).1, ?_⟩
  intro i
  obtain ⟨θ, hθ, hirr⟩ := (hb.1 k).2 (supportedScopeEquiv k i)
  exact ⟨θ, fun a b => (hθ a b).trans (supported_sameColumn k i a b).symm, hirr⟩

private theorem identity_labelledExpandedCover (I : TableInstance D) (hcompat : I.Compatible A) :
    IsLabelledExpandedCover I id I some A A := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · refine ⟨fun _ _ h => Option.some.inj h, ?_⟩
    intro x x' y h h'
    exact Option.some.inj (h.trans h'.symm)
  · intro k
    exact Or.inl ⟨hcompat k, Subtype.val_injective, k, fun i => i.property, fun r hr => hr⟩

end TableInstance

/-- A common linear pin yields V214's two structural outcomes. -/
theorem commonPinLinearAssembly : CommonPinLinearBridgesSpec.assembly.{s, u, v} := by
  intro V D S _ _ _ I A w U hcompat hcr hir hc hscope _hstrong _harc hrect z σ _hdiv hσ hrows
  have hInc := TableInstance.crucial_incidenceConnected hcr
  have hBridgeAt (k l : I.Index) (x : V) (hk : x ∈ (I.table k).scope)
      (hl : x ∈ (I.table l).scope) : I.ReflexiveBridgeAt A k l x hk hl := by
    obtain ⟨θ, hθ, _, R, p, hR, hp⟩ := hrows k ⟨x, hk⟩
    obtain ⟨η, hη, _, Q, q, hQ, hq⟩ := hrows l ⟨x, hl⟩
    exact TableInstance.reflexiveBridgeAt_of_common_pin hσ.1 hc hθ hη hR hQ hp hq
  have hLinear : I.LinearType A := by
    intro k i
    obtain ⟨θ, hθ, hlinear, _⟩ := hrows k i
    exact ⟨Table.Rectangular.rectangularAt (hrect k) i, θ, hθ, hlinear⟩
  have hBridge : I.BridgeConnected A :=
    ⟨fun k => ⟨hrect k, fun i => by
      obtain ⟨θ, hθ, hlinear⟩ := (hLinear k i).2
      exact ⟨θ, hθ, hlinear.1⟩⟩,
      TableInstance.bridgeGraph_connected_of_incidenceConnected hInc hcr.1 hBridgeAt⟩
  by_cases hsub : I.SubdirectSolutions
  · exact Or.inl ⟨hBridge, hLinear, hsub⟩
  · let P := supportedProjection I
    have hUsed : ∃ x, I.Used x := by
      obtain ⟨k⟩ := hcr.1
      obtain ⟨x, hx⟩ := hscope k
      exact ⟨x, k, hx⟩
    have hPsub : ¬ P.toInstance.SubdirectSolutions :=
      fun h => hsub (TableInstance.supported_subdirect_imp hUsed h)
    have hAll : P.AllUsed := TableInstance.supported_allUsed
    have hLink : P.toInstance.Linked := by
      by_contra hn
      apply hPsub
      apply hir P hAll (TableInstance.supported_incidenceConnected hInc)
      intro hu
      exact hn (fun x => hu x (TableInstance.supported_used x))
    exact Or.inr ⟨TableInstance.identity_labelledExpandedCover I hcompat, hcr,
      hAll, hLink, TableInstance.supported_bridgeConnected hInc hBridge hBridgeAt, hPsub⟩

end TopicsUA.CSP
