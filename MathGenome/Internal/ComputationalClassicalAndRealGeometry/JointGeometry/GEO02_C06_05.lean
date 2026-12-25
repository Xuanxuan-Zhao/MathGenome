import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_05
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Order.Interval.Set.Infinite

namespace JointGeometry.GEO02_C06_05

open Set Polynomial SignType

theorem finite_derivativeClosure :
    ∀ F : Set (Polynomial ℝ), F.Finite → (derivativeClosure F).Finite := by
  intro F hF
  let derivatives (p : Polynomial ℝ) :=
    (fun n : ℕ => (derivative^[n]) p) '' Iic (p.natDegree + 1)
  have hfinite : (⋃ p ∈ F, derivatives p).Finite :=
    hF.biUnion fun p _ => (finite_Iic _).image _
  refine hfinite.subset ?_
  rintro q ⟨p, hp, n, rfl⟩
  apply mem_iUnion₂.mpr
  refine ⟨p, hp, ?_⟩
  by_cases hn : n ≤ p.natDegree + 1
  · exact ⟨n, hn, rfl⟩
  · refine ⟨p.natDegree + 1, mem_Iic.2 le_rfl, ?_⟩
    change (derivative^[p.natDegree + 1]) p = (derivative^[n]) p
    rw [iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree),
      iterate_derivative_eq_zero ((Nat.le_succ p.natDegree).trans_lt (lt_of_not_ge hn))]

theorem finite_derivativeRootCuts :
    ∀ F : Set (Polynomial ℝ), F.Finite → (rootCuts (derivativeClosure F)).Finite := by
  intro F hF
  have hfamily : (derivativeClosure F \ {0}).Finite :=
    (finite_derivativeClosure F hF).subset sdiff_subset
  have hroots : (⋃ p ∈ derivativeClosure F \ {0}, {x | p.IsRoot x}).Finite :=
    hfamily.biUnion fun p hp =>
      finite_setOfPred_isRoot (fun h => hp.2 (mem_singleton_iff.mpr h))
  refine hroots.subset ?_
  rintro x ⟨p, hp, hp₀, hx⟩
  exact mem_iUnion₂.mpr ⟨p, ⟨hp, mt mem_singleton_iff.mp hp₀⟩, hx⟩

private theorem derivative_mem_closure {F : Set (Polynomial ℝ)} {p : Polynomial ℝ}
    (hp : p ∈ derivativeClosure F) : p.derivative ∈ derivativeClosure F := by
  obtain ⟨q, hq, n, rfl⟩ := hp
  exact ⟨q, hq, n + 1, Function.iterate_succ_apply' _ _ _⟩

/-- A sign stays fixed between two agreeing endpoints in a family closed under
nonzero derivatives. -/
private theorem signVector_eq_between {H : Set (Polynomial ℝ)}
    (hH : ∀ p ∈ H, p.derivative ≠ 0 → p.derivative ∈ H)
    {x y : ℝ} (hxy : x ≤ y) (hs : signVector H y = signVector H x) :
    ∀ z ∈ Icc x y, signVector H z = signVector H x := by
  suffices h : ∀ p ∈ H, ∀ z ∈ Icc x y, sign (p.eval z) = sign (p.eval x) by
    intro z hz
    exact funext fun p => h p.val p.property z hz
  intro p
  induction p using (measure Polynomial.natDegree).wf.induction with
  | h p ih =>
    intro hp z hz
    have hderiv : ∀ t ∈ Icc x y,
        sign (p.derivative.eval t) = sign (p.derivative.eval x) := by
      by_cases hd : p.derivative = 0
      · simp [hd]
      · have hdeg : p.natDegree ≠ 0 := fun h => hd (derivative_of_natDegree_zero h)
        exact ih p.derivative (natDegree_derivative_lt hdeg) (hH p hp hd)
    have hsame : sign (p.eval y) = sign (p.eval x) := congrFun hs ⟨p, hp⟩
    have hx := left_mem_Icc.mpr hxy
    have hy := right_mem_Icc.mpr hxy
    by_cases hpos : 0 ≤ p.derivative.eval x
    · have hm : MonotoneOn (fun t => p.eval t) (Icc x y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x y) p.differentiable.continuous.continuousOn
          p.differentiableOn fun t ht => by
            rw [p.deriv, ← sign_nonneg_iff, hderiv t (interior_subset ht)]
            exact sign_nonneg_iff.mpr hpos
      exact le_antisymm ((sign.monotone (hm hz hy hz.2)).trans_eq hsame)
        (sign.monotone (hm hx hz hz.1))
    · have hm : AntitoneOn (fun t => p.eval t) (Icc x y) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x y) p.differentiable.continuous.continuousOn
          p.differentiableOn fun t ht => by
            rw [p.deriv, ← sign_nonpos_iff, hderiv t (interior_subset ht)]
            exact sign_nonpos_iff.mpr (le_of_lt (lt_of_not_ge hpos))
      exact le_antisymm (sign.monotone (hm hx hz hz.1))
        (hsame.symm.le.trans (sign.monotone (hm hz hy hz.2)))

/-- Every simultaneous sign region of a family closed under nonzero derivatives
is order-connected. -/
theorem signIntervals_of_derivativeClosed {H : Set (Polynomial ℝ)}
    (hH : ∀ p ∈ H, p.derivative ≠ 0 → p.derivative ∈ H) (σ : H → SignType) :
    OrdConnected {x : ℝ | signVector H x = σ} := by
  rw [ordConnected_iff]
  intro x hx y hy hxy z hz
  change signVector H x = σ at hx
  change signVector H y = σ at hy
  exact (signVector_eq_between hH hxy (hy.trans hx.symm) z hz).trans hx

theorem derivativeSignIntervals :
    ∀ F : Set (Polynomial ℝ), F.Finite → ∀ σ : derivativeClosure F → SignType,
      OrdConnected {x : ℝ | signVector (derivativeClosure F) x = σ} :=
  fun _ _ => signIntervals_of_derivativeClosed fun _ hp _ => derivative_mem_closure hp

private theorem no_root_between_of_signVector_eq {H : Set (Polynomial ℝ)}
    (hH : ∀ p ∈ H, p.derivative ≠ 0 → p.derivative ∈ H)
    {x y : ℝ} (hne : x ≠ y) (hs : signVector H y = signVector H x) :
    Disjoint (uIcc x y) (rootCuts H) := by
  have hinterval := signIntervals_of_derivativeClosed hH (signVector H x)
  have hsame : ∀ t ∈ uIcc x y, signVector H t = signVector H x :=
    ordConnected_iff_uIcc_subset.mp hinterval (x := x) (y := y) rfl hs
  have hinf : (uIcc x y).Infinite := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [uIcc_of_le hlt.le]
      exact Icc_infinite hlt
    · rw [uIcc_comm, uIcc_of_le hlt.le]
      exact Icc_infinite hlt
  refine disjoint_left.mpr ?_
  rintro r hr ⟨p, hp, hp₀, hroot⟩
  have hz : sign (p.eval x) = 0 := by
    have he := congrFun (hsame r hr) (⟨p, hp⟩ : H)
    simpa [signVector, hroot] using he.symm
  have hsubset : uIcc x y ⊆ {t | p.IsRoot t} := by
    intro t ht
    have he : sign (p.eval t) = sign (p.eval x) :=
      congrFun (hsame t ht) (⟨p, hp⟩ : H)
    exact sign_eq_zero_iff.mp (he.trans hz)
  exact hinf ((finite_setOfPred_isRoot hp₀).subset hsubset)

private theorem signVector_eq_of_no_root_between {H : Set (Polynomial ℝ)} {x y : ℝ}
    (hdis : Disjoint (uIcc x y) (rootCuts H)) : signVector H y = signVector H x := by
  funext p
  change sign (p.val.eval y) = sign (p.val.eval x)
  by_cases hp : p.val = 0
  · simp [hp]
  have hn (t : ℝ) (ht : t ∈ uIcc x y) : p.val.eval t ≠ 0 :=
    fun he => disjoint_left.mp hdis ht ⟨p.val, p.property, hp, he⟩
  by_contra h
  have hzero : 0 ∈ uIcc (p.val.eval x) (p.val.eval y) := by
    rcases lt_or_gt_of_ne (hn x left_mem_uIcc) with hx | hx <;>
      rcases lt_or_gt_of_ne (hn y right_mem_uIcc) with hy | hy
    · exact (h ((sign_neg hy).trans (sign_neg hx).symm)).elim
    · exact mem_uIcc_of_le hx.le hy.le
    · exact mem_uIcc_of_ge hy.le hx.le
    · exact (h ((sign_pos hy).trans (sign_pos hx).symm)).elim
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_uIcc (f := fun t => p.val.eval t) p.val.differentiable.continuous.continuousOn hzero
  exact hn t ht he

/-- The sign vector of a point in a derivative-closed family describes its
entire section or sector. -/
theorem signCell_of_derivativeClosed {H : Set (Polynomial ℝ)}
    (hH : ∀ p ∈ H, p.derivative ≠ 0 → p.derivative ∈ H) (x : ℝ) :
    {y : ℝ | signVector H y = signVector H x} = rootCell (rootCuts H) x := by
  classical
  ext y
  change (signVector H y = signVector H x) ↔ y ∈ rootCell (rootCuts H) x
  by_cases hx : x ∈ rootCuts H
  · rw [rootCell, ite_eq_left hx, mem_singleton_iff]
    refine ⟨fun hs => ?_, fun h => h ▸ rfl⟩
    by_contra hne
    exact disjoint_left.mp (no_root_between_of_signVector_eq hH (Ne.symm hne) hs) left_mem_uIcc hx
  · rw [rootCell, ite_eq_right hx]
    change _ ↔ Disjoint (uIcc x y) (rootCuts H)
    refine ⟨fun hs => ?_, signVector_eq_of_no_root_between⟩
    by_cases hxy : x = y
    · subst y
      simpa using hx
    · exact no_root_between_of_signVector_eq hH hxy hs

theorem derivativeSignsDistinguishCells :
    ∀ F : Set (Polynomial ℝ), F.Finite → ∀ x : ℝ,
      {y : ℝ | signVector (derivativeClosure F) y = signVector (derivativeClosure F) x} =
        rootCell (rootCuts (derivativeClosure F)) x :=
  fun _ _ => signCell_of_derivativeClosed fun _ hp _ => derivative_mem_closure hp

end JointGeometry.GEO02_C06_05
