import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniformStep
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C06_02

namespace JointGeometry.GEO13

open Set
open Specs.JointGeometry.GEO13_C06_02

open private definableVerticalBoundaries liftBoundaryDecomposition verticalFiber
  compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep
open private definable_totalize scalar_comp from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private dCongr from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private scalar_coord from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩
private local instance : E.language.Structure F := E.interpretation

private theorem u_one : U E 1 := by
  intro A _ _
  let x₀ : Fin 0 → F := Fin.elim0
  exact ⟨(verticalFiber A x₀).ncard, fun x =>
    Subsingleton.elim x₀ x ▸ le_rfl⟩

private theorem d_one (ho : IsOMinimal E) : D E 1 := by
  intro marked hm hdef
  obtain ⟨B, hB, hfinite, hfront⟩ := definableVerticalBoundaries hm hdef ho
  obtain ⟨N, hN⟩ := u_one (E := E) B hB hfinite
  exact liftBoundaryDecomposition ho (p_zero E) hm hdef hB hfinite hfront N hN

/-- In dimension one the cuts from monotonicity contain every discontinuity
of the zero extension of a definable scalar map. -/
private theorem unary_continuity_cuts (ho : IsOMinimal E)
    {s : Set (Fin 1 → F)} (hs : Definable E s) {f : s → F}
    (hf : DefinableScalarMap E f) :
    ∃ cuts : Finset F, ∀ x : s, x.val 0 ∉ cuts → ContinuousAt f x := by
  classical
  let g (z : Fin 1 → F) := if hz : z ∈ s then f ⟨z, hz⟩ else 0
  let G (t : F) := g (fun _ => t)
  have hg := definable_totalize hs hf
  have hG : (univ : Set F).DefinableFun E.language (fun z : Fin 2 → F => G (z 0)) :=
    scalar_comp hg (fun _ => scalar_coord 0)
  have hgraph : Definable E {z : Fin 2 → F | z 0 ∈ univ ∧ G (z 0) = z 1} :=
    dCongr (hG.ofPred_eq (scalar_coord 1)) (fun _ => by simp)
  obtain ⟨cuts, _, hcuts⟩ :=
    (monotonicity_and_one_sided_limits E ho ordConnected_univ hgraph).1
  refine ⟨cuts, fun x hx => ?_⟩
  have hopen : IsOpen ((cuts : Set F)ᶜ) := cuts.finite_toSet.isClosed.isOpen_compl
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hx)
  have hcont := (hcuts (Ioo a b) ⟨x.val 0, hab⟩ ordConnected_Ioo
    (fun _ ht => ⟨mem_univ _, hsub ht⟩)).1
  have hAt : ContinuousAt G (x.val 0) := (hcont _ hab).continuousAt (isOpen_Ioo.mem_nhds hab)
  have he : (fun y : s => G (y.val 0)) = f := by
    funext y
    have hy : (fun _ : Fin 1 => y.val 0) = y.val := funext fun j => by rw [Fin.eq_zero j]
    simp [G, g, hy, y.property]
  rw [← he]
  have hEval : Continuous (fun y : s => y.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  exact hAt.comp (f := fun y : s => y.val 0) (x := x) hEval.continuousAt

private theorem p_one (ho : IsOMinimal E) : P E 1 := by
  classical
  intro marked hm hdef k domain f hdomain hf
  choose cuts hcuts using fun i => unary_continuity_cuts ho (hdomain i) (hf i)
  let single (t : F) : Set (Fin 1 → F) := {z | z 0 = t}
  let cutMarks := single '' ⋃ i, (cuts i : Set F)
  have hfinite : cutMarks.Finite := (finite_iUnion fun i => (cuts i).finite_toSet).image _
  let all := (marked ∪ range domain) ∪ cutMarks
  obtain ⟨d, hd, hc⟩ := d_one ho all ((hm.union (finite_range _)).union hfinite) (by
    rintro s ((hs | ⟨i, rfl⟩) | ⟨t, _, rfl⟩)
    · exact hdef s hs
    · exact hdomain i
    · exact Set.Definable.singleton_of_mem E.language (mem_univ t))
  refine ⟨d, hd, fun s hs => hc s (Or.inl hs), ?_⟩
  intro i c hcd x hx
  by_cases hcut : x.val 0 ∈ cuts i
  · have hmark : single (x.val 0) ∈ all :=
      Or.inr ⟨x.val 0, mem_iUnion.mpr ⟨i, hcut⟩, rfl⟩
    have hsub := compatible_cell_subset hc hmark ⟨c, hcd⟩ hx (show x.val ∈ single (x.val 0) from rfl)
    have hs : (Subtype.val ⁻¹' c.carrier : Set (domain i)) ⊆ {x} := by
      intro y hy
      apply mem_singleton_iff.mpr
      exact Subtype.ext (funext fun j => by
        rw [Fin.eq_zero j]
        exact hsub hy)
    exact (continuousOn_singleton (f i) x).mono hs x hx
  · exact (hcuts i x hcut).continuousWithinAt

private theorem decomposition_induction (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    (n : ℕ) : U E n ∧ D E n ∧ P E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨trivial, d_zero E, p_zero E⟩
    | 1 => exact ⟨u_one, d_one ho, p_one ho⟩
    | m + 2 =>
      have hn : 1 < m + 2 := by omega
      have hU := uniform_step E ho hn ih
      have lowerD j hj := (ih j hj).2.1
      have lowerP j hj := (ih j hj).2.2
      have hD := cell_step E ho (m + 2) hn hU lowerD lowerP
      exact ⟨hU, hD, piecewise_continuity_step E ho (m + 2) hn hD lowerD lowerP⟩

/-- A single finite bound works for all fibers of a definable family of finite sets. -/
theorem uniform_finiteness : uniformFinitenessStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n
  exact (decomposition_induction E ho (n + 1)).1

/-- A finite family of definable sets admits a compatible cylindrical decomposition. -/
theorem cell_decomposition : cellDecompositionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n
  exact (decomposition_induction E ho n).2.1

/-- One decomposition gives piecewise continuity for a finite family of definable maps. -/
theorem piecewise_continuity : piecewiseContinuityStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n
  exact (decomposition_induction E ho n).2.2

end JointGeometry.GEO13
