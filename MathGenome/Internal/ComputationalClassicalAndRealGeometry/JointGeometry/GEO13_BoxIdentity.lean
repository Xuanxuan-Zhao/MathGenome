import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BoxIdentity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Constructions

namespace JointGeometry.GEO13_BoxIdentity

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem exists_eval_ne_zero_on_openBox {n : ℕ} (p : MvPolynomial (Fin n) F) (a b : Fin n → F)
    (hp : p ≠ 0) (hne : (Set.univ.pi (fun i => Set.Ioo (a i) (b i))).Nonempty) :
    ∃ x ∈ Set.univ.pi (fun i => Set.Ioo (a i) (b i)), MvPolynomial.eval x p ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := hne
  by_contra! h
  apply hp
  refine MvPolynomial.funext_set (fun i => Set.Ioo (a i) (b i)) (fun i => ?_) ?_
  · have hi : y i ∈ Set.Ioo (a i) (b i) := hy i (Set.mem_univ i)
    exact Set.Ioo_infinite (hi.1.trans hi.2)
  · intro x hx
    simpa only [map_zero] using h x hx

theorem dense_nonvanishing [TopologicalSpace F] [OrderTopology F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) :
    Dense {x : Fin n → F | MvPolynomial.eval x p ≠ 0} := by
  classical
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨x, hx⟩
  have hmem := hU.mem_nhds hx
  rw [nhds_pi] at hmem
  obtain ⟨⟨s, bounds⟩, ⟨_, hbounds⟩, hsub⟩ :=
    (Filter.hasBasis_pi (fun i => nhds_basis_Ioo (x i))).mem_iff.mp hmem
  -- Give every coordinate outside the cylinder's support an interval about x.
  let ends (i : Fin n) : F × F :=
    if i ∈ s then bounds i else (x i - 1, x i + 1)
  have hends (i : Fin n) : x i ∈ Set.Ioo (ends i).1 (ends i).2 := by
    by_cases hi : i ∈ s
    · simpa only [ends, ite_eq_left hi, Set.mem_Ioo] using hbounds i hi
    · simpa only [ends, ite_eq_right hi, Set.mem_Ioo] using
        And.intro (sub_lt_self (x i) zero_lt_one) (lt_add_of_pos_right (x i) zero_lt_one)
  obtain ⟨y, hy, hyp⟩ := exists_eval_ne_zero_on_openBox p
    (fun i => (ends i).1) (fun i => (ends i).2) hp
    ⟨x, fun i _ => hends i⟩
  refine ⟨y, hsub ?_, hyp⟩
  intro i hi
  simpa only [ends, ite_eq_left hi] using hy i (Set.mem_univ i)

end JointGeometry.GEO13_BoxIdentity
