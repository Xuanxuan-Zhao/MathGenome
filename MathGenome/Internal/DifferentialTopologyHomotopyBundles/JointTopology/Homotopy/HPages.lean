import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPages

namespace JointTopology.HPages
noncomputable section
universe u

abbrev cyclesAt := FilteredChain.Z.{u}
abbrev page := FilteredChain.E.{u}
abbrev pageD := FilteredChain.differential.{u}
abbrev pageH := FilteredChain.pageHomology.{u}
abbrev associatedGraded := FilteredChain.graded.{u}
abbrev converges := FilteredChain.Converges.{u}
abbrev reverse := FilteredCochain.reverse.{u}
abbrev coPageD := FilteredCochain.differential.{u}

/-- The ambient sum pulls back to the full denominator, without losing
any elements by restricting to the subgroup of page cycles. -/
theorem FilteredChain.denom_le (A : FilteredChain.{u}) (r p n : ℤ) (_hr : 1 ≤ r) :
    A.denom r p n ≤ A.Z r p n := by
  apply sup_le
  · intro x hx
    refine ⟨A.mono (show p-1 ≤ p by omega) n hx.1, ?_⟩
    have hd : A.d n (n-1) rfl x ∈ A.F (p-1-(r-1)) (n-1) := hx.2
    rw [show p-1-(r-1) = p-r by omega] at hd
    exact hd
  · rintro _ ⟨x, hx, rfl⟩
    constructor
    · have aux (k m : ℤ) (e : m = k-1) (y : A.C k)
          (hy : y ∈ A.Z (r-1) (p+r-1) k) : A.d k m e y ∈ A.F p m := by
        subst m
        have hd := hy.2
        rw [show p+r-1-(r-1) = p by omega] at hd
        exact hd
      exact aux (n+1) n (by omega) x hx
    · change A.d n (n-1) rfl (A.d (n+1) n _ x) ∈ A.F (p-r) (n-1)
      rw [A.dd]
      exact AddSubgroup.zero_mem _

end
end JointTopology.HPages
