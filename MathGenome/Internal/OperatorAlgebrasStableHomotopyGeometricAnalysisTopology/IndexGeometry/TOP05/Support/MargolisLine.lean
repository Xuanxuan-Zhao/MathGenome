import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisSplitLine
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisNilpotence

namespace IndexGeometry.TOP05.MargolisLine
open MargolisLineSpec Periodic

variable {p : ℕ} {A : Steenrod p} {M : Representation A} {D : ℕ}
  {C : Set (Op p)} {x : Op p} {r : ℕ}

/-- Below the cutoff, a steeper line rules out infinite lifts for an exterior
generator or a power with s < t. For the other powers use nilpotence. -/
private theorem small_conilpotent (hp : p.Prime) (hm : Finite M.I)
    (hd : 0 < D) (ht : Tests M D) (R : Minimal M) (hc : FiniteHopf A C)
    (hx : Selected A C x r) (hlt : r*x.1 < 2*D)
    (cy : Cyclic A (Exterior.rest C x) C x (r-1)) :
    (cyclicExtension R cy).Conilpotent := by
  have : Fact p.Prime := ⟨hp⟩
  have split_case (h : (∃ j, x.2.val = ([],[j])) ∨
      (∃ s t : ℕ, s < t ∧ x.2.val = (List.replicate (p^s) t,[]))) :
      (cyclicExtension R cy).Conilpotent := by
    obtain ⟨L,hL,line⟩ := split_line hp hc hx hm hd ht hlt R h
    exact (cyclicExtension R cy).conilpotent_of_line line
      ((Split.period_eq x hx.numbers.1).trans_lt hL)
  rcases hx.2 with ⟨j,_,hj,_,_⟩ | ⟨t,s,ht0,he,hr,_⟩
  · exact split_case (.inl ⟨j,hj⟩)
  · rcases lt_or_ge s t with hs | hs
    · exact split_case (.inr ⟨s,t,hs,he⟩)
    · exact MargolisNilpotence.cyclic_conilpotent hc hx hm hd ht hlt R ht0 hs he hr cy

/-- The tests remain fixed while passing to smaller sub-Hopf algebras.
The induction therefore applies even when the smaller stage omits low degrees. -/
theorem finite_line (hp : p.Prime) (hm : Finite M.I) (hd : 0 < D)
    (ht : Tests M D) (R : Minimal M) (hc : FiniteHopf A C) :
    Line (red R C) (2*(D:ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction hn : C.ncard using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases pos : ∃ i ∈ C, 0 < i.1
    · obtain ⟨x,r,hx⟩ := exists_selected hp hc pos
      obtain ⟨_,sub,hop,cy⟩ := Selected.quotient hp hc hx
      have prev := ih _ (hn ▸ Set.ncard_lt_ncard sub hc.1) hop rfl
      let E := cyclicExtension R cy
      have period : shift x 1 + shift x (r-1) = (r:ℤ)*x.1 :=
        Split.period_eq x hx.numbers.1
      rcases lt_or_ge (r*x.1) (2*D) with hlt | hge
      · apply E.low prev _ (small_conilpotent hp hm hd ht R hc hx hlt cy)
        rw [period]
        exact_mod_cast hlt.le
      · apply E.high prev
        rw [period]
        exact_mod_cast hge
    · exact acyclic_line hm (base R fun i hi =>
        Nat.eq_zero_of_not_pos fun h => pos ⟨i,hi,h⟩) _

theorem finite_tor : FiniteTor := by
  intro p hp A M hm D hd ht C hc _ _ R
  exact tor_of_line (finite_line hp hm hd ht R hc)

theorem result : MargolisLineSpec.result := reduction finite_tor

end IndexGeometry.TOP05.MargolisLine
