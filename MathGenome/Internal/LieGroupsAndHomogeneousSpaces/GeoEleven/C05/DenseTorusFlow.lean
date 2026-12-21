import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.DenseTorusFlow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactAbelian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Lindelof

open Function Set Module
open scoped ContDiff Manifold GeoEleven.VectorGroup

namespace GeoEleven.C05

/-- A countable set generates only countably many spans of finite subsets.
The proper spans can all be avoided at once. -/
private theorem exists_avoiding_spans {E K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Countable K] (v : K → E) :
    ∃ x : E, ∀ s : Finset K, Submodule.span ℝ (v '' (s : Set K)) ≠ ⊤ →
      x ∉ Submodule.span ℝ (v '' (s : Set K)) := by
  let W (s : Finset K) := Submodule.span ℝ (v '' (s : Set K))
  let J := {s // W s ≠ ⊤}
  have hd : Dense (⋂ s : J, ((W s.1 : Set E)ᶜ)) := by
    apply dense_iInter_of_isOpen
    · intro s
      exact (Submodule.closed_of_finiteDimensional (W s.1)).isOpen_compl
    · intro s
      rw [← interior_eq_empty_iff_dense_compl]
      by_contra h
      exact s.2 ((W s.1).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨x, fun s hs => Set.mem_iInter.mp hx ⟨s, hs⟩⟩

/-- A compact connected abelian Lie group has a dense real one-parameter subgroup. -/
theorem denseTorusFlow : Specs.GeoEleven.DenseTorusFlow.denseTorusFlowType := by
  classical
  intro E T _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨f, hf, hfSmooth, hfSurj, hfDiscrete, _, _, _⟩ :=
    compactAbelian (E := E) (T := T)
  let : SecondCountableTopology (Multiplicative E) := VectorGroup.topology.2
  let : DiscreteTopology f.ker := hfDiscrete
  let : Countable f.ker := countable_of_Lindelof_of_discrete
  let v : f.ker → E := fun a => a.val.toAdd
  obtain ⟨X, hX⟩ := exists_avoiding_spans v
  let flow : Multiplicative ℝ →* T :=
    f.comp (AddMonoidHom.toMultiplicative
      { toFun := fun t : ℝ => t • X
        map_zero' := zero_smul ℝ X
        map_add' := fun a b => add_smul a b X })
  have hflow (t : ℝ) :
      flow (Multiplicative.ofAdd t) = Exponential.exp (E := E) (t • X) := hf (t • X)
  have hLine : Continuous (fun t : ℝ => t • X) := continuous_id.smul continuous_const
  have hflowCont : Continuous (fun t : ℝ => flow (Multiplicative.ofAdd t)) :=
    hfSmooth.continuous.comp hLine
  let : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let H := flow.range.topologicalClosure
  have hHClosed : IsClosed (H : Set T) := Subgroup.isClosed_topologicalClosure _
  have hRange : Set.range (fun t : ℝ => flow (Multiplicative.ofAdd t)) =
      (flow.range : Set T) := rfl
  have hHConnected : IsConnected (H : Set T) := by
    rw [Subgroup.topologicalClosure_coe, ← hRange]
    exact (isConnected_range hflowCont).closure
  let : SecondCountableTopology H :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp hHConnected
  let : CompactSpace H := isCompact_iff_compactSpace.mp hHClosed.isCompact
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := T)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := T)
  obtain ⟨L, hL, c, m, g, hEmb, ⟨e, he⟩, _, _⟩ :=
    GeoEleven.closedSubgroup.{_, _, 0, 0, 0} (E := E) H hHClosed
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := m
  let : LieGroup 𝓘(ℝ, A) ∞ H := g
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := H)
  have hXA : X ∈ A := by
    change (X : GroupLieAlgebra 𝓘(ℝ, E) T) ∈ (L : Set (GroupLieAlgebra 𝓘(ℝ, E) T))
    rw [hL]
    intro t
    change Exponential.exp (E := E) (t • X) ∈ H
    rw [← hflow t]
    exact flow.range.le_topologicalClosure ⟨Multiplicative.ofAdd t, rfl⟩
  -- The period basis of the flow closure maps to periods of the ambient torus.
  have hAtop : A = ⊤ := by
    by_contra hProper
    obtain ⟨fH, hfH, _, _, _, ⟨b, hb⟩, _, _⟩ := compactAbelian (E := A) (T := H)
    let bA : Basis (Fin (finrank ℝ A)) ℝ A := b.map e.toLinearEquiv
    have hPeriod (i : Fin (finrank ℝ A)) :
        Multiplicative.ofAdd (bA i : E) ∈ f.ker := by
      have hi : Multiplicative.ofAdd (b i) ∈ fH.ker := by
        change b i ∈ fH.ker.toAddSubgroup'.toIntSubmodule
        rw [← hb]
        exact Submodule.subset_span (mem_range_self i)
      apply MonoidHom.mem_ker.mpr
      calc
        f (Multiplicative.ofAdd (bA i : E)) =
            Exponential.exp (E := E) (e (b i) : GroupLieAlgebra 𝓘(ℝ, E) T) := hf _
        _ = H.subtype (Exponential.exp (E := A) (b i)) :=
          (congrArg (Exponential.exp (E := E)) (he (b i))).trans
            ((Exponential.map_exp (E := A) (F := E) H.subtype hEmb.1.1 (b i)).symm)
        _ = 1 := congrArg H.subtype ((hfH (b i)).symm.trans (MonoidHom.mem_ker.mp hi))
    let p (i : Fin (finrank ℝ A)) : f.ker := ⟨_, hPeriod i⟩
    let s : Finset f.ker := Finset.univ.image p
    have hset : v '' (s : Set f.ker) = Set.range (fun i => (bA i : E)) := by
      change v '' (↑(Finset.univ.image p) : Set f.ker) = _
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp v p]
      rfl
    have hspan : Submodule.span ℝ (v '' (s : Set f.ker)) = A := by
      rw [hset]
      change Submodule.span ℝ (Set.range (fun i => A.subtype (bA i))) = A
      rw [Set.range_comp' A.subtype bA, ← Submodule.map_span,
        bA.span_eq, Submodule.map_top, Submodule.range_subtype]
    exact hX s (by rwa [hspan]) (by rwa [hspan])
  refine ⟨X, ?_⟩
  have hAll : ∀ z : T, z ∈ H := by
    intro z
    obtain ⟨y, rfl⟩ := hfSurj z
    have hy : y.toAdd ∈ A := hAtop.symm ▸ Submodule.mem_top
    change (y.toAdd : GroupLieAlgebra 𝓘(ℝ, E) T) ∈ (L : Set (GroupLieAlgebra 𝓘(ℝ, E) T)) at hy
    rw [hL] at hy
    have hz : Exponential.exp (E := E) ((1 : ℝ) • y.toAdd) ∈ H := hy (1 : ℝ)
    rw [one_smul ℝ y.toAdd] at hz
    exact (hf y.toAdd).symm ▸ hz
  change DenseRange (fun t : ℝ => Exponential.exp (E := E) (t • X))
  rw [DenseRange, dense_iff_closure_eq]
  rw [show (fun t : ℝ => Exponential.exp (E := E) (t • X)) =
    (fun t : ℝ => flow (Multiplicative.ofAdd t)) from funext fun t => (hflow t).symm, hRange]
  exact Set.eq_univ_of_forall hAll

end GeoEleven.C05
