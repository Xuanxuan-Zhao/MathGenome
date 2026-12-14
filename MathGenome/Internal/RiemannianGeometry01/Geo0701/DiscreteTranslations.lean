import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicLines
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData P202.ConnectionData P202.MetricData
  P202.GeodesicData P202.LeviCivitaData P202.CompleteExponentialData
  P202.KillingHopfData P202Specs.Topology

/-- Distances from 0 and 1 determine a real isometry, including its orientation. -/
private theorem real_isometry_translation_or_reflection (f : ℝ → ℝ)
    (hf : ∀ s t, |f t - f s| = |t - s|) :
    (∀ t, f t = t + f 0) ∨ (∀ t, f t = f 0 - t) := by
  have h₁ : (f 1 - f 0) * (f 1 - f 0) = (1 : ℝ) := by
    simpa using abs_eq_iff_mul_self_eq.mp (hf 0 1)
  have hsign : f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 := by
    have hz : (f 1 - f 0 - 1) * (f 1 - f 0 + 1) = 0 := by
      nlinarith only [h₁]
    rcases mul_eq_zero.mp hz with h | h
    · left
      linarith
    · right
      linarith
  have hdist (s t : ℝ) : (f t - f s) * (f t - f s) = (t - s) * (t - s) :=
    abs_eq_iff_mul_self_eq.mp (hf s t)
  rcases hsign with hp | hn
  · left
    intro t
    have h : f 1 = f 0 + 1 := by linarith
    have ht := hdist 1 t
    rw [h] at ht
    nlinarith only [ht, hdist 0 t]
  · right
    intro t
    have h : f 1 = f 0 - 1 := by linarith
    have ht := hdist 1 t
    rw [h] at ht
    nlinarith only [ht, hdist 0 t]

/-- A subgroup of isometric deck transformations preserving a unit line acts by
a faithful discrete group of translations. When nontrivial it is infinite cyclic. -/
theorem deckLineTranslations {n : ℕ} {X B : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [ConnectedSpace X]
    {S : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (p : C(X, B)) (hp : Covering p) (H : Subgroup (DeckGroup p)) (q : ℝ → Phase S)
    (hq : IsUnitLine g C hC q) (hiso : ∀ A : H, IsRiemannianIsometry g g A.val.val)
    (hline : ∀ A : H, A.val.val '' Set.range (linePosition q) = Set.range (linePosition q)) :
    ∃ τ : H →* Multiplicative ℝ,
      (∀ (A : H) (t : ℝ), A.val.val (linePosition q t) = linePosition q (t + (τ A).toAdd)) ∧
      Function.Injective τ ∧ DiscreteTopology τ.range ∧
      (Nontrivial H → Nonempty (H ≃* Multiplicative ℤ)) := by
  classical
  let γ : ℝ → X := linePosition q
  change ∀ A : H, A.val.val '' Set.range γ = Set.range γ at hline
  have hd (s t : ℝ) : lengthDistance g (γ s) (γ t) = |t - s| := hq.2.2 s t
  have hinj : Function.Injective γ := by
    intro s t hst
    have he := hd s t
    rw [hst, hd t t, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at he
    exact he.symm
  have hγ : Continuous γ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (continuousWithinAt_univ γ t).mp (hq.1 t (Set.mem_univ t)).1.1
  have hcover : IsCoveringMap p := P202.Topology.covering_to_library hp
  have hproj (A : H) : p ∘ A.val.val = p := A.val.property
  have hdet (A D : H) (x : X) (he : A.val.val x = D.val.val x) : A = D := by
    have hmaps := hcover.eq_of_comp_eq A.val.val.continuous D.val.val.continuous
      ((hproj A).trans (hproj D).symm) x he
    apply Subtype.ext
    apply Subtype.ext
    exact Homeomorph.ext (congrFun hmaps)
  have hparam : ∀ (A : H) (t : ℝ), ∃ s, γ s = A.val.val (γ t) := by
    intro A t
    rw [← Set.mem_range, ← hline A]
    exact Set.mem_image_of_mem _ (Set.mem_range_self t)
  choose f hf using hparam
  have hf_dist (A : H) (s t : ℝ) : |f A t - f A s| = |t - s| := by
    rw [← hd, hf A s, hf A t, (hiso A).2.2, hd]
  have htranslate (A : H) (t : ℝ) : A.val.val (γ t) = γ (t + f A 0) := by
    rcases real_isometry_translation_or_reflection (f A) (hf_dist A) with ht | hr
    · rw [← hf A t, ht]
    · let m := f A 0 / 2
      have hm : f A m = m := by
        rw [hr]
        dsimp [m]
        ring
      have hfix : A.val.val (γ m) = γ m := by rw [← hf A m, hm]
      have hA : A = 1 := hdet A 1 (γ m) hfix
      subst A
      have hzero : f 1 0 = 0 := hinj (hf 1 0)
      simp [hzero]
  let τ : H →* Multiplicative ℝ :=
    { toFun := fun A => Multiplicative.ofAdd (f A 0)
      map_one' := by
        apply Multiplicative.toAdd.injective
        exact hinj (hf 1 0)
      map_mul' := by
        intro A D
        apply Multiplicative.toAdd.injective
        apply hinj
        change γ (f (A * D) 0) = γ (f A 0 + f D 0)
        rw [hf, show (A * D).val.val (γ 0) = A.val.val (D.val.val (γ 0)) from rfl,
          ← hf D 0, htranslate, add_comm] }
  have hτ : Function.Injective τ := by
    intro A D he
    apply hdet A D (γ 0)
    rw [← hf A 0, ← hf D 0]
    exact congrArg γ (congrArg Multiplicative.toAdd he)
  let L : AddSubgroup ℝ := τ.range.toAddSubgroup'
  obtain ⟨e, hx, he⟩ := hcover.isLocalHomeomorph (γ 0)
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball (0 : ℝ) ε ⊆ γ ⁻¹' e.source :=
    Metric.isOpen_iff.mp (e.open_source.preimage hγ) 0 hx
  -- A small positive translation would move γ 0 within a single covering sheet.
  have hnotDense : ¬ Dense (L : Set ℝ) := by
    intro hDense
    obtain ⟨r, hr, hrI⟩ := hDense.exists_mem_open (U := Set.Ioo 0 ε)
      isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.mp (Subgroup.mem_toAddSubgroup' _ _ |>.mp hr)
    have hAt : f A 0 = r := congrArg Multiplicative.toAdd hA
    have hrball : r ∈ Metric.ball (0 : ℝ) ε := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hrI.1] using hrI.2
    have hfiber : p (γ r) = p (γ 0) := by rw [← hAt, hf]; exact congrFun (hproj A) (γ 0)
    have hEq : γ r = γ 0 := e.injOn (hball hrball) hx (by
      rw [← congrFun he, ← congrFun he]
      exact hfiber)
    exact hrI.1.ne (hinj hEq).symm
  have hcyc : IsAddCyclic L := (L.dense_or_isCyclic).resolve_left hnotDense
  refine ⟨τ, htranslate, hτ, ?_, ?_⟩
  · exact (AddSubgroup.isAddCyclic_iff_discreteTopology (H := L)).mp hcyc
  · intro hH
    let eH := MonoidHom.ofInjective hτ
    have : Nontrivial L := eH.injective.nontrivial
    obtain ⟨eL⟩ := LinearOrderedAddCommGroup.isAddCyclic_iff_nonempty_equiv_int.mp hcyc
    exact ⟨eH.trans eL.toAddEquiv.toMultiplicative⟩

end Geo0701
