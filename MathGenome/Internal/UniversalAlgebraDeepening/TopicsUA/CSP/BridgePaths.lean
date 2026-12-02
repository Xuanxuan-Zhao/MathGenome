import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BridgePaths
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FullDiagonal
import Batteries.Tactic.OpenPrivate

/-! Transport between designated row congruences in a bridge-connected instance. -/

namespace TopicsUA.CSP.TableInstance

open UniversalAlgebra Bridges

universe s u v

variable {V : Type v} {D : V → Type u} {n : ℕ}

/-- A proper row congruence rules out a dummy coordinate in a subdirect table. -/
private theorem noDummy_of_properRow {S : UniversalAlgebra.Signature.{s}}
    {T : Table D} {A : ∀ x, Algebra S (D x)} {i : T.scope}
    {σ : Congruence (A i.val)} (hσ : T.IsRowCongruence A i σ)
    (hproper : ProperCongruence σ) (hsub : T.Subdirect) : ¬ T.Dummy i := by
  classical
  intro hdummy
  apply hproper
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  change σ a b
  obtain ⟨r, hr, hrb⟩ := T.subdirect_iff.mp hsub i b
  let t := Function.update r i a
  let hscope : T.scope.erase i.val ⊆ T.scope := Finset.erase_subset _ _
  have ht : t ∈ T.rows := by
    apply ((T.supports_iff_of_subset hscope).1 hdummy t).1
    refine ⟨r, hr, ?_⟩
    funext j
    have hj : (⟨j.val, hscope j.property⟩ : T.scope) ≠ i :=
      fun he => (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val he)
    change r ⟨j.val, hscope j.property⟩ = Function.update r i a ⟨j.val, hscope j.property⟩
    rw [Function.update_of_ne hj]
  apply (hσ a b).2
  exact ⟨fun j => r j.val,
    ⟨t, ht, Function.update_self i a r, fun j => Function.update_of_ne j.property a r⟩,
    ⟨r, hr, hrb, fun _ => rfl⟩⟩

private theorem bridgeConnected_rectangularAt {S : UniversalAlgebra.Signature.{s}}
    {I : TableInstance D} {A : ∀ x, Algebra S (D x)}
    (hbridge : I.BridgeConnected A) (k : I.Index) (i : (I.table k).scope) :
    (I.table k).RectangularAt i :=
  Table.Rectangular.rectangularAt (hbridge.1 k).1 i

private theorem bridgeConnected_noDummy {S : UniversalAlgebra.Signature.{s}}
    {I : TableInstance D} {A : ∀ x, Algebra S (D x)}
    (hbridge : I.BridgeConnected A) (hcycle : I.CycleConsistent)
    (k : I.Index) (i : (I.table k).scope) : ¬ (I.table k).Dummy i := by
  obtain ⟨σ, hσ, hirr⟩ := (hbridge.1 k).2 i
  exact noDummy_of_properRow hσ hirr.1 (hcycle.1 k)

private theorem fullDiagonalGraph_connected (f : DomainOperations D n) {I : TableInstance D}
    (hbridge : I.BridgeConnected (domainAlgebras f)) :
    (FullDiagonalSpec.bridgeGraph f I).Connected := by
  refine SimpleGraph.Connected.mono ?_ hbridge.2
  intro k l h
  obtain ⟨hne, x, hk, hl, σ, τ, hσ, hτ, R, hR, hrefl⟩ := h
  exact ⟨hne, Or.inl ⟨x, hk, hl, σ, τ, R, hσ, hτ, hR, hrefl⟩⟩

open private rowAt reflexive_bridge_at bridge_of_walk from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FullDiagonal

/-- Tables sharing a variable admit a reflexive bridge at that variable. -/
theorem reflexiveBridgeAt_sharedVariable : BridgePathsSpec.reflexiveBridgeAtSharedVariable := by
  intro V D _ _ _ n f I hwnu hcycle hbridge hcrit k l x hk hl
  let hrect := bridgeConnected_rectangularAt hbridge
  obtain ⟨R, hR, hrefl⟩ := reflexive_bridge_at f I hcycle hcrit hrect hwnu
    (bridgeConnected_noDummy hbridge hcycle) (fullDiagonalGraph_connected f hbridge) hk hl
  exact ⟨rowAt f I hcycle hcrit hrect k hk, rowAt f I hcycle hcrit hrect l hl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, R, hR, hrefl⟩

/-- The diagonal of a bridge between endpoint row congruences contains the walk relation. -/
theorem exists_bridge_containing_walk : BridgePathsSpec.bridgeContainingWalk := by
  intro V D _ _ _ n f I hwnu hcycle hbridge hcrit k l x y hx hy p
  let hrect := bridgeConnected_rectangularAt hbridge
  obtain ⟨R, hR, hdiag⟩ := bridge_of_walk f I hcycle hcrit hrect hwnu
    (bridgeConnected_noDummy hbridge hcycle) (fullDiagonalGraph_connected f hbridge) p hx hy
  exact ⟨rowAt f I hcycle hcrit hrect k hx, rowAt f I hcycle hcrit hrect l hy,
    R, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, hR, fun _ _ hab => hdiag hab⟩

/-- In the linked case each row congruence admits a self-bridge with full diagonal. -/
theorem exists_fullDiagonal_rowSelfBridge_of_bridgeConnected :
    BridgePathsSpec.fullDiagonalRowSelfBridge := by
  intro V D _ _ _ n f I hwnu hcycle hbridge hcrit hlinked k i
  exact exists_fullDiagonal_rowSelfBridge f I hwnu hcycle hlinked hcrit
    (bridgeConnected_rectangularAt hbridge) (bridgeConnected_noDummy hbridge hcycle)
    (fullDiagonalGraph_connected f hbridge) k i

end TopicsUA.CSP.TableInstance
