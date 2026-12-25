import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine
import Mathlib.Topology.Bases

/-! Real affine sets and their coordinate algebras. -/

namespace JointGeometry.RealAffine

noncomputable section

abbrev Point := @Specs.JointGeometry.RealAffine.Point
abbrev Poly := @Specs.JointGeometry.RealAffine.Poly

abbrev zeroLocus := @Specs.JointGeometry.RealAffine.zeroLocus
abbrev vanishingIdeal := @Specs.JointGeometry.RealAffine.vanishingIdeal
abbrev zariskiClosure := @Specs.JointGeometry.RealAffine.zariskiClosure
abbrev isAlgebraic := @Specs.JointGeometry.RealAffine.isAlgebraic
abbrev coordRing := @Specs.JointGeometry.RealAffine.coordRing
abbrev principalOpen := @Specs.JointGeometry.RealAffine.principalOpen
abbrev zariskiTopology := @Specs.JointGeometry.RealAffine.zariskiTopology
abbrev representsQuotientOn := @Specs.JointGeometry.RealAffine.representsQuotientOn
abbrev isRegular := @Specs.JointGeometry.RealAffine.isRegular
abbrev isGlobalQuotient := @Specs.JointGeometry.RealAffine.isGlobalQuotient
abbrev realPoints := @Specs.JointGeometry.RealAffine.realPoints
abbrev evalPoint := @Specs.JointGeometry.RealAffine.evalPoint
abbrev pointIdeal := @Specs.JointGeometry.RealAffine.pointIdeal
abbrev localRingAt := @Specs.JointGeometry.RealAffine.localRingAt
abbrev localDimension := @Specs.JointGeometry.RealAffine.localDimension
abbrev jacobianRows := @Specs.JointGeometry.RealAffine.jacobianRows
abbrev jacobianRank := @Specs.JointGeometry.RealAffine.jacobianRank
abbrev isNonsingularAt := @Specs.JointGeometry.RealAffine.isNonsingularAt
abbrev isNonsingular := @Specs.JointGeometry.RealAffine.isNonsingular
abbrev normalization := @Specs.JointGeometry.RealAffine.normalization
abbrev normalizationMap := @Specs.JointGeometry.RealAffine.normalizationMap
abbrev normalizationProjection := @Specs.JointGeometry.RealAffine.normalizationProjection

variable {n : ℕ} {X Y : Set (Point n)} {p q : Poly n}

@[simp]
theorem mem_vanishingIdeal : p ∈ vanishingIdeal X ↔ ∀ x ∈ X, MvPolynomial.eval x p = 0 := by
  change p ∈ (⨅ x : X, RingHom.ker (MvPolynomial.eval x.val)) ↔ _
  exact Ideal.mem_iInf.trans ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.val x.property⟩

theorem subset_zariskiClosure : X ⊆ zariskiClosure X :=
  fun _ hx _ hp => mem_vanishingIdeal.mp hp _ hx

theorem zariskiClosure_minimal (hY : isAlgebraic Y) (hXY : X ⊆ Y) :
    zariskiClosure X ⊆ Y := by
  obtain ⟨equations, rfl⟩ := hY
  intro x hx p hp
  apply hx p
  exact mem_vanishingIdeal.mpr fun y hy => hXY hy p hp

theorem isAlgebraic_zariskiClosure : isAlgebraic (zariskiClosure X) :=
  ⟨_, rfl⟩

theorem zariskiClosure_eq (hX : isAlgebraic X) : zariskiClosure X = X :=
  Set.Subset.antisymm (zariskiClosure_minimal hX Set.Subset.rfl) subset_zariskiClosure

@[simp]
theorem vanishingIdeal_zariskiClosure : vanishingIdeal (zariskiClosure X) = vanishingIdeal X := by
  ext p
  rw [mem_vanishingIdeal, mem_vanishingIdeal]
  exact ⟨fun h x hx => h x (subset_zariskiClosure hx),
    fun h _ hx => hx p (mem_vanishingIdeal.mpr h)⟩

@[simp]
theorem principalOpen_one (X : Set (Point n)) : principalOpen X 1 = Set.univ := by
  ext x
  change (MvPolynomial.eval x.val 1 ≠ 0) ↔ True
  simp

theorem principalOpen_mul (X : Set (Point n)) :
    principalOpen X (p * q) = principalOpen X p ∩ principalOpen X q := by
  ext x
  change MvPolynomial.eval x.val (p * q) ≠ 0 ↔
    MvPolynomial.eval x.val p ≠ 0 ∧ MvPolynomial.eval x.val q ≠ 0
  rw [map_mul, mul_ne_zero_iff]

theorem principalOpen_basis (X : Set (Point n)) :
    @TopologicalSpace.IsTopologicalBasis X (zariskiTopology X) (Set.range (principalOpen X)) := by
  let _ : TopologicalSpace X := zariskiTopology X
  have hUniv : Set.univ ∈ Set.range (principalOpen X) := ⟨1, principalOpen_one X⟩
  have hInsert : insert Set.univ (Set.range (principalOpen X)) = Set.range (principalOpen X) :=
    Set.insert_eq_of_mem hUniv
  rw [← hInsert]
  refine TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter rfl ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact ⟨p * q, principalOpen_mul X⟩

theorem mem_zariskiClosure_iff_mem_closure {U : Set X} {x : X} :
    x.val ∈ zariskiClosure (Subtype.val '' U) ↔ x ∈ @closure X (zariskiTopology X) U := by
  classical
  let _ : TopologicalSpace X := zariskiTopology X
  rw [(principalOpen_basis X).mem_closure_iff]
  constructor
  · intro hx o ho hxp
    obtain ⟨p, hp⟩ := ho
    subst o
    change MvPolynomial.eval x.val p ≠ 0 at hxp
    by_contra hEmpty
    apply hxp
    apply hx p
    apply mem_vanishingIdeal.mpr
    rintro _ ⟨y, hy, rfl⟩
    by_contra hyp
    exact hEmpty ⟨y, hyp, hy⟩
  · intro hx p hp
    by_contra hxp
    obtain ⟨y, hyp, hy⟩ := hx (principalOpen X p) ⟨p, rfl⟩ hxp
    exact hyp (mem_vanishingIdeal.mp hp y.val ⟨y, hy, rfl⟩)

theorem isRegular_of_isGlobalQuotient {f : X → ℝ} (h : isGlobalQuotient f) : isRegular f := by
  obtain ⟨p, q, hpq⟩ := h
  intro x
  exact ⟨1, p, q, by simp, by simpa only [principalOpen_one] using hpq⟩

@[simp]
theorem evalPoint_mk (x : X) (p : Poly n) :
    evalPoint x (Ideal.Quotient.mk (vanishingIdeal X) p) = MvPolynomial.eval x.val p :=
  Ideal.Quotient.lift_mk _ _ _

/-- For a real algebraic locus, its geometric points are precisely the real
algebra maps from its coordinate ring. -/
def pointsEquiv (hX : isAlgebraic X) : X ≃ realPoints (coordRing X) where
  toFun := evalPoint
  invFun φ := by
    let π := Ideal.Quotient.mkₐ ℝ (vanishingIdeal X)
    let x := (φ.comp π) ∘ MvPolynomial.X
    have hx : x ∈ zariskiClosure X := by
      intro p hp
      change MvPolynomial.aeval x p = 0
      rw [← MvPolynomial.aeval_unique (φ.comp π)]
      change φ (Ideal.Quotient.mk (vanishingIdeal X) p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    exact ⟨x, zariskiClosure_eq hX ▸ hx⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change evalPoint x (Ideal.Quotient.mk (vanishingIdeal X) (MvPolynomial.X i)) = x.val i
    simp
  right_inv φ := by
    apply Ideal.Quotient.algHom_ext
    change (evalPoint _).comp (Ideal.Quotient.mkₐ ℝ (vanishingIdeal X)) =
      φ.comp (Ideal.Quotient.mkₐ ℝ (vanishingIdeal X))
    rw [MvPolynomial.aeval_unique (φ.comp (Ideal.Quotient.mkₐ ℝ (vanishingIdeal X)))]
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, evalPoint_mk, MvPolynomial.eval_X]
end

end JointGeometry.RealAffine
