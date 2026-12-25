import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RetractFinite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.FreeModule.PID
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A coordinate-chain triangulation computes the homology of the finite cubical
space. The continuous retraction splits the induced maps. For the Euler number,
a bounded complex of finite free abelian groups models the integral singular
chains up to homotopy, so both fields use the same alternating chain ranks. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits P202.Cellular
open scoped BigOperators TensorProduct

universe u w

namespace JointGeometry.RetractFinite

open JointGeometry.RetractFinite.Specs

private theorem retractHomology {R : Type u} [CommRing R] {X Y : TopCat.{w}}
    (s : X ⟶ Y) (r : Y ⟶ X) (hr : s ≫ r = 𝟙 X) (n : ℤ) :
    Function.LeftInverse ((Homology.homologyFunctor R n).map r).hom
      ((Homology.homologyFunctor R n).map s).hom := by
  let F := Homology.homologyFunctor R n
  have h := congrArg F.map hr
  rw [F.map_comp, F.map_id] at h
  intro a
  exact congrArg (fun f : F.obj X ⟶ F.obj X => f.hom a) h

private theorem retractFiniteHomology {R : Type u} [CommRing R]
    {X Y : TopCat.{w}} (s : X ⟶ Y) (r : Y ⟶ X) (hr : s ≫ r = 𝟙 X)
    (n : ℤ) (hY : Module.Finite R (Homology.H R Y n)) :
    Module.Finite R (Homology.H R X n) := by
  let := hY
  exact Module.Finite.of_surjective ((Homology.homologyFunctor R n).map r).hom
    (retractHomology s r hr n).surjective

private theorem retractZeroHomology {R : Type u} [CommRing R]
    {X Y : TopCat.{w}} (s : X ⟶ Y) (r : Y ⟶ X) (hr : s ≫ r = 𝟙 X)
    (n : ℤ) (hY : IsZero (Homology.H R Y n)) :
    IsZero (Homology.H R X n) := by
  let := ModuleCat.subsingleton_of_isZero hY
  have := (retractHomology (R := R) s r hr n).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

open P202Specs.OrientedSimplicialAlgebra

private def simplicialHomologyIso (R : Type u) [CommRing R]
    {V : Type w} (K : AbstractSimplicialComplex V) (n : ℕ) :
    ((complex R R (K := K)).homology n) ≅ Homology.H R (TopCat.of K.Realization) (n : ℤ) := by
  let B := P202Specs.RelativeParametrizations.Simplicial.Subcomplex.empty K
  let h := P202.SimplicialComparison.simplicialComparison R R K B
  let F := h.choose
  let := h.choose_spec.1 n
  let C := P202Specs.SingularChains.complex R R (TopCat.of K.Realization)
  exact asIso (HomologicalComplex.homologyMap F.absolute n) ≪≫
    (C.extendHomologyIso (P202Specs.SingularChains.degreeEmbedding 0)
      (j := n) (j' := (n : ℤ)) (zero_add (n : ℤ))).symm

private theorem finiteSimplicialHomology (R : Type u) [CommRing R] [IsNoetherianRing R]
    {V : Type w} (K : AbstractSimplicialComplex V) (hK : K.IsFinite) :
    (∀ n : ℤ, Module.Finite R (Homology.H R (TopCat.of K.Realization) n)) ∧
      ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → IsZero (Homology.H R (TopCat.of K.Realization) n) := by
  classical
  let C := complex R R (K := K)
  have hfinite (n : ℕ) : Finite (Simplex K n) := by
    have : Finite K.Simplex := hK.to_subtype
    exact Finite.of_injective (fun s => (⟨(simplexEquiv K n s).1,
      (simplexEquiv K n s).2.1⟩ : K.Simplex)) (fun s t h =>
        (simplexEquiv K n).injective (Subtype.ext (congrArg (fun z : K.Simplex => z.1) h)))
  constructor
  · intro n
    by_cases hn : n < 0
    · have hz : Subsingleton (Homology.H R (TopCat.of K.Realization) n) := ModuleCat.subsingleton_of_isZero
        (P202.SingularChains.ordinary_negative_homology R R (TopCat.of K.Realization) n hn)
      exact Module.Finite.of_surjective (0 : R →ₗ[R] _) (fun a => ⟨0, Subsingleton.elim _ a⟩)
    · lift n to ℕ using le_of_not_gt hn
      let := Fintype.ofFinite (Simplex K n)
      have : Module.Finite R (C.X n) := by
        change Module.Finite R (Chains K R n)
        infer_instance
      have : Module.Finite R (C.cycles n) :=
        Module.Finite.of_injective (C.iCycles n).hom (ModuleCat.mono_iff_injective _ |>.mp inferInstance)
      have : Module.Finite R (C.homology n) :=
        Module.Finite.of_surjective (C.homologyπ n).hom (ModuleCat.epi_iff_surjective _ |>.mp inferInstance)
      let e := (simplicialHomologyIso R K n).toLinearEquiv
      exact Module.Finite.of_surjective e.toLinearMap e.surjective
  · let N := hK.toFinset.sup Finset.card
    refine ⟨N, ?_⟩
    intro n hn
    lift n to ℕ using (by omega : 0 ≤ n)
    have hEmpty : IsEmpty (Simplex K n) := ⟨fun s => by
      have hs := (simplexEquiv K n s).2
      have hc := Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hs.1)
      change _ ≤ N at hc
      omega⟩
    have hz : IsZero (C.X n) := by
      have : Subsingleton (C.X n) := by
        change Subsingleton (Simplex K n →₀ R)
        constructor
        intro f g
        ext s
        exact isEmptyElim s
      exact ModuleCat.isZero_of_subsingleton _
    exact (ShortComplex.isZero_homology_of_isZero_X₂ _ hz).of_iso
      (simplicialHomologyIso R K n).symm


private abbrev Vertex (d : ℕ) := ULift.{w} (Fin d → ℝ)

private def IsVertex {d : ℕ} (C : Cube d) (v : Vertex.{w} d) : Prop :=
  ∀ j, v.down j = C.lower j ∨ v.down j = C.upper j

private def ChainSupport {d : ℕ} (s : Finset (Vertex.{w} d)) : Prop :=
  ∀ v ∈ s, ∀ z ∈ s, v.down ≤ z.down ∨ z.down ≤ v.down

/-- A simplex is a coordinatewise chain of vertices in a single cube. -/
private def cubeTriangulation {d : ℕ} (K : CubicalComplex d) :
    AbstractSimplicialComplex (Vertex.{w} d) where
  simplices := {s | s.Nonempty ∧ ChainSupport s ∧
    ∃ C ∈ K.cubes, ∀ v ∈ s, IsVertex C v}
  nonempty := fun _ hs => hs.1
  face := fun ⟨_, hc, C, hC, hv⟩ hst ht =>
    ⟨ht, fun v hv' z hz' => hc v (hst hv') z (hst hz'), C, hC, fun v h => hv v (hst h)⟩

private theorem finiteVertices {d : ℕ} (C : Cube d) : {v : Vertex.{w} d | IsVertex C v}.Finite := by
  classical
  let f : (Fin d → Bool) → Vertex.{w} d :=
    fun p => ⟨fun j => if p j then C.upper j else C.lower j⟩
  apply (Set.finite_range f).subset
  intro v hv
  refine ⟨fun j => decide (v.down j = C.upper j), ?_⟩
  apply ULift.ext
  funext j
  obtain hj | hj := hv j
  · by_cases h : v.down j = C.upper j
    · simpa only [f, decide_eq_true h, ite_true] using h.symm
    · change (if decide (v.down j = C.upper j) = true then _ else _) = _
      rw [decide_eq_false h, ite_eq_right (by decide : ¬ false = true)]
      exact hj.symm
  · simp [f, hj]

private theorem finiteCubeTriangulation {d : ℕ} (K : CubicalComplex d) :
    (cubeTriangulation.{w} K).IsFinite := by
  classical
  let S := ⋃ C ∈ (↑K.cubes : Set (Cube d)), {v : Vertex.{w} d | IsVertex C v}
  have hS : S.Finite := K.cubes.finite_toSet.biUnion fun C _ => finiteVertices C
  apply (hS.toFinset.powerset.finite_toSet).subset
  intro s hs
  obtain ⟨_, _, C, hC, hv⟩ := hs
  apply Finset.mem_powerset.mpr
  intro v h
  exact hS.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨C, hC, hv v h⟩)

private def weightedValue {V : Type w} (f : V → ℝ) : (V →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun v => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (f v))

private theorem weightedValue_eq_sum {V : Type w} (f : V → ℝ) (p : V →₀ ℝ)
    (s : Finset V) (hs : p.support ⊆ s) :
    weightedValue f p = ∑ v ∈ s, p v * f v := by
  classical
  rw [weightedValue, Finsupp.lsum_apply, Finsupp.sum_of_support_subset p hs]
  · rfl
  · simp

private def coordinateMean {d : ℕ} (p : Convexity.StdSimplex ℝ (Vertex.{w} d)) :
    Fin d → ℝ := fun j => weightedValue (fun v => v.down j) p.weights

private theorem weighted_bounds {d : ℕ} (C : Cube d)
    (p : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v) :
    coordinateMean p ∈ C.carrier := by
  classical
  have total : ∑ v ∈ p.weights.support, p.weights v = 1 := p.total
  constructor <;> intro j <;> dsimp [coordinateMean] <;>
    rw [weightedValue_eq_sum _ _ _ (Finset.Subset.refl _)]
  · calc
      C.lower j = (∑ v ∈ p.weights.support, p.weights v) * C.lower j := by rw [total, one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro v hv
        rcases hp v hv j with h | h
        · rw [h]
        · rw [h]
          exact mul_le_mul_of_nonneg_left (C.lower_le_upper j) (p.nonneg v)
  · calc
      _ ≤ (∑ v ∈ p.weights.support, p.weights v) * C.upper j := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro v hv
        rcases hp v hv j with h | h
        · rw [h]
          exact mul_le_mul_of_nonneg_left (C.lower_le_upper j) (p.nonneg v)
        · rw [h]
      _ = C.upper j := by rw [total, one_mul]

private theorem weightedValue_const {V : Type w} (p : Convexity.StdSimplex ℝ V) (a : ℝ) :
    weightedValue (fun _ => a) p.weights = a := by
  have ht : ∑ v ∈ p.weights.support, p.weights v = 1 := p.total
  rw [weightedValue_eq_sum _ _ _ (Finset.Subset.refl _), ← Finset.sum_mul, ht, one_mul]

private theorem weightedValue_lt {V : Type w} (p : Convexity.StdSimplex ℝ V)
    (f g : V → ℝ) (h : ∀ v ∈ p.weights.support, f v ≤ g v)
    {v : V} (hv : v ∈ p.weights.support) (hstrict : f v < g v) :
    weightedValue f p.weights < weightedValue g p.weights := by
  rw [weightedValue_eq_sum _ _ _ (Finset.Subset.refl _),
    weightedValue_eq_sum _ _ _ (Finset.Subset.refl _)]
  apply Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left (h z hz) (p.nonneg z))
  exact ⟨v, hv, mul_lt_mul_of_pos_left hstrict
    (lt_of_le_of_ne (p.nonneg v) (Ne.symm (Finsupp.mem_support_iff.mp hv)))⟩

private theorem supported_at_lower {d : ℕ} (C : Cube d)
    (p : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v)
    {v : Vertex.{w} d} (hv : v ∈ p.weights.support) (j : Fin d)
    (hj : coordinateMean p j = C.lower j) : v.down j = C.lower j := by
  have hle z hz : C.lower j ≤ (z : Vertex.{w} d).down j :=
    (hp z hz j).elim (fun h => h ▸ le_rfl) (fun h => h ▸ C.lower_le_upper j)
  refine (hle v hv).antisymm' (le_of_not_gt fun hlt => ?_)
  have h := weightedValue_lt p (fun _ => C.lower j) (fun z => z.down j) hle hv hlt
  rw [weightedValue_const] at h
  change C.lower j < coordinateMean p j at h
  rw [hj] at h
  exact (lt_irrefl _ h)

private theorem supported_at_upper {d : ℕ} (C : Cube d)
    (p : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v)
    {v : Vertex.{w} d} (hv : v ∈ p.weights.support) (j : Fin d)
    (hj : coordinateMean p j = C.upper j) : v.down j = C.upper j := by
  have hle z hz : (z : Vertex.{w} d).down j ≤ C.upper j :=
    (hp z hz j).elim (fun h => h ▸ C.lower_le_upper j) (fun h => h ▸ le_rfl)
  refine (hle v hv).antisymm (le_of_not_gt fun hlt => ?_)
  have h := weightedValue_lt p (fun z => z.down j) (fun _ => C.upper j) hle hv hlt
  rw [weightedValue_const] at h
  change coordinateMean p j < C.upper j at h
  rw [hj] at h
  exact (lt_irrefl _ h)

private theorem support_on_face {d : ℕ} {C A : Cube d} (hA : A.IsFace C)
    (p : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v)
    (hx : coordinateMean p ∈ A.carrier) :
    ∀ v ∈ p.weights.support, IsVertex A v := by
  intro v hv j
  rcases hA j with ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩
  · simpa only [hl, hu] using hp v hv j
  · have h : coordinateMean p j = C.lower j :=
      le_antisymm (by simpa only [hu] using hx.2 j) (by simpa only [hl] using hx.1 j)
    exact Or.inl ((supported_at_lower C p hp hv j h).trans hl.symm)
  · have h : coordinateMean p j = C.upper j :=
      le_antisymm (by simpa only [hu] using hx.2 j) (by simpa only [hl] using hx.1 j)
    exact Or.inl ((supported_at_upper C p hp hv j h).trans hl.symm)

/-- The normalized coordinate closest to its lower endpoint determines the weight
of the vertex supported on the active coordinates. The residual point has fewer
active coordinates, so induction produces a chain of vertices. -/
private theorem cube_mean_surjective {d : ℕ} (C : Cube d) (x : Fin d → ℝ)
    (hx : x ∈ C.carrier) :
    ∃ p : Convexity.StdSimplex ℝ (Vertex.{w} d),
      ChainSupport p.weights.support ∧
        (∀ v ∈ p.weights.support, IsVertex C v) ∧ coordinateMean p = x := by
  classical
  let active (y : Fin d → ℝ) := Finset.univ.filter (fun j => C.lower j < y j)
  suffices H : ∀ n : ℕ, ∀ x ∈ C.carrier, (active x).card = n →
      ∃ p : Convexity.StdSimplex ℝ (Vertex.{w} d),
        ChainSupport p.weights.support ∧
          (∀ v ∈ p.weights.support, IsVertex C v) ∧ coordinateMean p = x from
    H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hn
    let v : Vertex.{w} d := ⟨fun j => if j ∈ active x then C.upper j else C.lower j⟩
    have hv : IsVertex C v := by
      intro j
      by_cases h : j ∈ active x
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (ite_eq_right h)
    have inactive {j} (hj : j ∉ active x) : x j = C.lower j := by
      apply le_antisymm _ (hx.1 j)
      exact le_of_not_gt (by simpa [active] using hj)
    have singleCase (heq : v.down = x) :
        ∃ p : Convexity.StdSimplex ℝ (Vertex.{w} d),
          ChainSupport p.weights.support ∧
            (∀ z ∈ p.weights.support, IsVertex C z) ∧ coordinateMean p = x := by
      let p := Convexity.StdSimplex.single (R := ℝ) v
      have hs : p.weights.support = {v} := by simp [p]
      refine ⟨p, ?_, ?_, ?_⟩
      · rw [hs]
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact Or.inl le_rfl
      · rw [hs]
        intro a ha
        simpa only [Finset.mem_singleton.mp ha] using hv
      · funext j
        rw [coordinateMean, weightedValue_eq_sum _ _ _ (Finset.Subset.refl _), hs]
        simpa [p] using congrFun heq j
    by_cases hnon : (active x).Nonempty
    swap
    · apply singleCase
      funext j
      have hj : j ∉ active x := fun hj => hnon ⟨j, hj⟩
      exact (ite_eq_right hj).trans (inactive hj).symm
    let frac (j : Fin d) := (x j - C.lower j) / (C.upper j - C.lower j)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (active x) frac hnon
    let t := frac i
    have hactive {j} (hj : j ∈ active x) : C.lower j < x j := by
      simpa [active] using hj
    have width {j} (hj : j ∈ active x) : 0 < C.upper j - C.lower j :=
      sub_pos.mpr ((hactive hj).trans_le (hx.2 j))
    have htpos : 0 < t := div_pos (sub_pos.mpr (hactive hi)) (width hi)
    have htle : t ≤ 1 := (div_le_one (width hi)).2 (by linarith [hx.2 i])
    have hsplit {j} (hj : j ∈ active x) :
        t * (C.upper j - C.lower j) ≤ x j - C.lower j :=
      (le_div_iff₀ (width hj)).mp (hmin j hj)
    by_cases ht : t = 1
    · apply singleCase
      funext j
      by_cases hj : j ∈ active x
      · change (if j ∈ active x then C.upper j else C.lower j) = x j
        rw [ite_eq_left hj]
        have h := hsplit hj
        rw [ht, one_mul] at h
        linarith [hx.2 j]
      · exact (ite_eq_right hj).trans (inactive hj).symm
    have hu : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne htle ht)
    let y : Fin d → ℝ := fun j => (x j - t * v.down j) / (1 - t)
    have blend (j : Fin d) : t * v.down j + (1 - t) * y j = x j := by
      dsimp [y]
      field_simp
      ring
    have yinactive {j} (hj : j ∉ active x) : y j = C.lower j := by
      have h := blend j
      change t * (if j ∈ active x then C.upper j else C.lower j) + _ = _ at h
      rw [ite_eq_right hj, inactive hj] at h
      nlinarith [mul_pos hu (show 0 < (1 : ℝ) from one_pos)]
    have hy : y ∈ C.carrier := by
      constructor <;> intro j
      · by_cases hj : j ∈ active x
        · change C.lower j ≤ (x j - t * v.down j) / (1 - t)
          apply (le_div_iff₀ hu).2
          change C.lower j * (1 - t) ≤ x j -
            t * (if j ∈ active x then C.upper j else C.lower j)
          rw [ite_eq_left hj]
          nlinarith only [hsplit hj]
        · exact (yinactive hj).ge
      · by_cases hj : j ∈ active x
        · change (x j - t * v.down j) / (1 - t) ≤ C.upper j
          apply (div_le_iff₀ hu).2
          change x j - t * (if j ∈ active x then C.upper j else C.lower j) ≤ _
          rw [ite_eq_left hj]
          nlinarith only [hx.2 j]
        · rw [yinactive hj]
          exact C.lower_le_upper j
    have hyi : y i = C.lower i := by
      have hfrac : t * (C.upper i - C.lower i) = x i - C.lower i :=
        (div_mul_cancel₀ _ (ne_of_gt (width hi)))
      have h := blend i
      change t * (if i ∈ active x then C.upper i else C.lower i) + _ = _ at h
      rw [ite_eq_left hi] at h
      have hz : (1 - t) * (y i - C.lower i) = 0 := by nlinarith only [h, hfrac]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hu))
    have yinactive' {j} (hj : j ∉ active x) : j ∉ active y := by
      simp [active, yinactive hj]
    have hlt : (active y).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => by
        by_contra hn; exact yinactive' hn hj, ?_⟩
      intro h
      have : i ∈ active y := h ▸ hi
      simp [active, hyi] at this
    obtain ⟨q, hqchain, hqbox, hqy⟩ := ih _ hlt y hy rfl
    let p : Convexity.StdSimplex ℝ (Vertex.{w} d) :=
      ⟨Finsupp.single v t + (1 - t) • q.weights, by
        intro z
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg (by by_cases h : v = z <;> simp [h, htpos.le])
          (mul_nonneg hu.le (q.nonneg z)), by
        have mass (a : Vertex.{w} d →₀ ℝ) :
            a.sum (fun _ r => r) = weightedValue (fun _ => 1) a := by
          rw [weightedValue_eq_sum _ _ _ (Finset.Subset.refl _)]
          simp [Finsupp.sum]
        rw [mass]
        rw [map_add, map_smul, weightedValue_eq_sum (fun _ => 1) (Finsupp.single v t)
          {v} (Finsupp.support_single_subset), weightedValue_const]
        simp⟩
    have hps : p.weights.support ⊆ insert v q.weights.support := by
      intro z hz
      by_contra hh
      have h₁ : z ≠ v := fun he => hh (Finset.mem_insert.mpr (Or.inl he))
      have h₂ : z ∉ q.weights.support := fun he => hh (Finset.mem_insert.mpr (Or.inr he))
      apply (Finsupp.mem_support_iff.mp hz)
      simp [p, Finsupp.single_eq_of_ne h₁, Finsupp.notMem_support_iff.mp h₂]
    have maxv (z : Vertex.{w} d) (hz : z ∈ q.weights.support) : (z : Vertex.{w} d).down ≤ v.down := by
      intro j
      change z.down j ≤ if j ∈ active x then C.upper j else C.lower j
      by_cases hj : j ∈ active x
      · rw [ite_eq_left hj]
        rcases hqbox z hz j with he | he
        · rw [he]
          exact C.lower_le_upper j
        · rw [he]
      · rw [ite_eq_right hj, supported_at_lower C q hqbox hz j (by rw [hqy, yinactive hj])]
    refine ⟨p, ?_, ?_, ?_⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp (hps ha) with rfl | ha
      · rcases Finset.mem_insert.mp (hps hb) with rfl | hb
        · exact Or.inl le_rfl
        · exact Or.inr (maxv b hb)
      · rcases Finset.mem_insert.mp (hps hb) with rfl | hb
        · exact Or.inl (maxv a ha)
        · exact hqchain a ha b hb
    · intro z hz
      rcases Finset.mem_insert.mp (hps hz) with rfl | hz
      · exact hv
      · exact hqbox z hz
    · funext j
      change weightedValue _ (Finsupp.single v t + (1 - t) • q.weights) = _
      rw [map_add, map_smul, weightedValue_eq_sum _ (Finsupp.single v t)
        {v} Finsupp.support_single_subset]
      simp only [Finset.sum_singleton, Finsupp.single_eq_same, smul_eq_mul]
      change t * v.down j + (1 - t) * coordinateMean q j = x j
      rw [hqy]
      exact blend j

private def upperIndicator {d : ℕ} (C : Cube d) (j : Fin d) (v : Vertex.{w} d) : ℝ :=
  if v.down j = C.lower j then 0 else 1

private theorem coordinateMean_indicator {d : ℕ} (C : Cube d)
    (p : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v) (j : Fin d) :
    coordinateMean p j = C.lower j +
      (C.upper j - C.lower j) * weightedValue (upperIndicator C j) p.weights := by
  classical
  have total : ∑ v ∈ p.weights.support, p.weights v = 1 := p.total
  rw [coordinateMean, weightedValue_eq_sum _ _ _ (Finset.Subset.refl _),
    weightedValue_eq_sum _ _ _ (Finset.Subset.refl _), Finset.mul_sum]
  calc
    _ = ∑ v ∈ p.weights.support, (p.weights v * C.lower j +
          (C.upper j - C.lower j) * (p.weights v * upperIndicator C j v)) := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : v.down j = C.lower j
      · simp [upperIndicator, h]
      · have he := (hp v hv j).resolve_left h
        simp only [upperIndicator, ite_eq_right h]
        rw [he]
        ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]

private theorem indicator_order {d : ℕ} (C : Cube d)
    (p : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v) (hc : ChainSupport p.weights.support)
    {v : Vertex.{w} d} (hv : v ∈ p.weights.support) {j k : Fin d}
    (hj : C.lower j < v.down j) (hk : v.down k = C.lower k) :
    weightedValue (upperIndicator C k) p.weights < weightedValue (upperIndicator C j) p.weights := by
  refine weightedValue_lt p _ _ ?_ hv (by simp [upperIndicator, hk, hj.ne'])
  · intro z hz
    rcases hc z hz v hv with hzv | hvz
    · have he : z.down k = C.lower k := by
        have h := hzv k
        rw [hk] at h
        rcases hp z hz k with he | he
        · exact he
        · exact h.antisymm (he ▸ C.lower_le_upper k)
      simp only [upperIndicator, ite_eq_left he]
      split <;> norm_num
    · have he : z.down j ≠ C.lower j := ne_of_gt (hj.trans_le (hvz j))
      simp only [upperIndicator, ite_eq_right he]
      split <;> norm_num

/-- Incomparable vertices would force opposite strict orders on the same pair of
normalized mean coordinates. -/
private theorem common_mean_chain {d : ℕ} (C : Cube d)
    (p q : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v)
    (hq : ∀ v ∈ q.weights.support, IsVertex C v)
    (hpc : ChainSupport p.weights.support) (hqc : ChainSupport q.weights.support)
    (he : coordinateMean p = coordinateMean q) :
    ∀ v ∈ p.weights.support, ∀ z ∈ q.weights.support, v.down ≤ z.down ∨ z.down ≤ v.down := by
  intro v hv z hz
  by_contra h
  push Not at h
  have notLe (a b : Fin d → ℝ) (hab : ¬ a ≤ b) : ∃ j, b j < a j := by
    by_contra hh
    push Not at hh
    exact hab hh
  obtain ⟨j, hj⟩ := notLe v.down z.down h.1
  obtain ⟨k, hk⟩ := notLe z.down v.down h.2
  have endpoints {a b : Vertex.{w} d} {i : Fin d}
      (ha : IsVertex C a) (hb : IsVertex C b) (hab : a.down i < b.down i) :
      a.down i = C.lower i ∧ C.lower i < b.down i ∧ C.lower i < C.upper i := by
    rcases ha i with ha | ha <;> rcases hb i with hb | hb
    · simp [ha, hb] at hab
    · exact ⟨ha, ha ▸ hab, ha ▸ hb ▸ hab⟩
    · exact (not_lt_of_ge (C.lower_le_upper i) (by simpa only [ha, hb] using hab)).elim
    · simp [ha, hb] at hab
  obtain ⟨hzj, hvj, hwj⟩ := endpoints (hq z hz) (hp v hv) hj
  obtain ⟨hvk, hzk, hwk⟩ := endpoints (hp v hv) (hq z hz) hk
  have eqIndicator (i : Fin d) (hi : C.lower i < C.upper i) :
      weightedValue (upperIndicator C i) p.weights =
        weightedValue (upperIndicator C i) q.weights := by
    have h := congrFun he i
    rw [coordinateMean_indicator C p hp, coordinateMean_indicator C q hq] at h
    exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hi)) (add_left_cancel h)
  have h₁ := indicator_order C p hp hpc hv hvj hvk
  have h₂ := indicator_order C q hq hqc hz hzk hzj
  rw [eqIndicator j hwj, eqIndicator k hwk] at h₁
  exact (lt_asymm h₁ h₂)


private theorem chain_least {d : ℕ} (s : Finset (Vertex.{w} d))
    (hc : ChainSupport s) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ v ∈ s, m.down ≤ v.down := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s (fun v => ∑ j, v.down j) hs
  refine ⟨m, hm, fun v hv => ?_⟩
  rcases hc m hm v hv with h | h
  · exact h
  · by_contra hh
    have hstrict : ∃ j, v.down j < m.down j := by
      by_contra hn
      push Not at hn
      exact hh hn
    obtain ⟨j, hj⟩ := hstrict
    exact (not_lt_of_ge (hmin v hv)) (Finset.sum_lt_sum (fun i _ => h i)
      ⟨j, Finset.mem_univ _, hj⟩)

private theorem zero_weights_of_chain {d : ℕ} (C : Cube d)
    (a : Vertex.{w} d →₀ ℝ) (hc : ChainSupport a.support)
    (hv : ∀ v ∈ a.support, IsVertex C v)
    (hmass : weightedValue (fun _ => 1) a = 0)
    (hcoord : ∀ j : Fin d, weightedValue (fun v => v.down j) a = 0) : a = 0 := by
  classical
  by_contra hn
  have hs : a.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => hn (Finsupp.support_eq_empty.mp he))
  obtain ⟨m, hm, hmmin⟩ := chain_least a.support hc hs
  have hm0 := Finsupp.mem_support_iff.mp hm
  have ht : ∑ v ∈ a.support, a v = 0 := by
    simpa only [weightedValue_eq_sum _ _ _ (Finset.Subset.refl _), mul_one] using hmass
  by_cases hne : (a.support.erase m).Nonempty
  swap
  · apply hm0
    convert ht using 1
    symm
    apply Finset.sum_eq_single m _ (fun h => (h hm).elim)
    intro v hv hvm
    exact (hne ⟨v, Finset.mem_erase.mpr ⟨hvm, hv⟩⟩).elim
  obtain ⟨m', hm', hmin'⟩ := chain_least (a.support.erase m)
    (fun v hv z hz => hc v (Finset.mem_of_mem_erase hv) z (Finset.mem_of_mem_erase hz)) hne
  have hmem := Finset.mem_erase.mp hm'
  have hj' : ∃ j, m.down j < m'.down j := by
    by_contra hh
    push Not at hh
    exact hmem.1 (ULift.ext (le_antisymm hh (hmmin m' hmem.2)))
  obtain ⟨j, hj⟩ := hj'
  have hl : m.down j = C.lower j := by
    rcases hv m hm j with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge ((hv m' hmem.2 j).elim
        (fun he => he ▸ C.lower_le_upper j) (fun he => he ▸ le_rfl))) (h ▸ hj))
  have hu : m'.down j = C.upper j := by
    rcases hv m' hmem.2 j with h | h
    · exact False.elim (lt_irrefl _ (by simpa only [hl, h] using hj))
    · exact h
  have others (z : Vertex.{w} d) (hz : z ∈ a.support) (hne : z ≠ m) :
      z.down j = C.upper j := by
    have h := hmin' z (Finset.mem_erase.mpr ⟨hne, hz⟩) j
    rw [hu] at h
    exact h.antisymm' ((hv z hz j).elim
      (fun he => he ▸ C.lower_le_upper j) (fun he => he ▸ le_rfl))
  have hzero : ∑ z ∈ a.support, a z * (z.down j - C.upper j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, zero_mul, sub_zero]
    exact (weightedValue_eq_sum (fun v => v.down j) a _ (Finset.Subset.refl _)).symm.trans
      (hcoord j)
  rw [Finset.sum_eq_single m (fun z hz hn => by rw [others z hz hn, sub_self, mul_zero])
    (fun h => (h hm).elim)] at hzero
  exact (mul_ne_zero hm0 (sub_ne_zero.mpr (by rw [← hu]; exact hj.ne))) hzero

private theorem equal_of_common_cube_mean {d : ℕ} (C : Cube d)
    (p q : Convexity.StdSimplex ℝ (Vertex.{w} d))
    (hp : ∀ v ∈ p.weights.support, IsVertex C v)
    (hq : ∀ v ∈ q.weights.support, IsVertex C v)
    (hpc : ChainSupport p.weights.support) (hqc : ChainSupport q.weights.support)
    (he : coordinateMean p = coordinateMean q) : p = q := by
  classical
  have hcross := common_mean_chain C p q hp hq hpc hqc he
  have hunion : ChainSupport (p.weights.support ∪ q.weights.support) := by
    intro a ha b hb
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hpc a ha b hb
    · exact hcross a ha b hb
    · exact (hcross b hb a ha).symm
    · exact hqc a ha b hb
  have hz := zero_weights_of_chain C (p.weights - q.weights)
    (fun v hv z hz => hunion v (Finsupp.support_sub hv) z (Finsupp.support_sub hz))
    (fun v hv => (Finset.mem_union.mp (Finsupp.support_sub hv)).elim (hp v) (hq v))
    (by rw [map_sub, weightedValue_const, weightedValue_const, sub_self])
    (fun j => by
      rw [map_sub]
      change coordinateMean p j - coordinateMean q j = 0
      rw [he, sub_self])
  exact Convexity.StdSimplex.ext (sub_eq_zero.mp hz)

private def realizationMap {d : ℕ} (K : CubicalComplex d) :
    (cubeTriangulation.{w} K).Realization → K.carrier :=
  fun p => ⟨coordinateMean p.1, by
    obtain ⟨_, _, C, hC, hv⟩ := p.2
    exact ⟨C, hC, weighted_bounds C p.1 hv⟩⟩

private theorem realizationMap_injective {d : ℕ} (K : CubicalComplex d) :
    Function.Injective (realizationMap.{w} K) := by
  intro p q h
  have he : coordinateMean p.1 = coordinateMean q.1 := congrArg Subtype.val h
  obtain ⟨_, hc, C, hC, hv⟩ := p.2
  obtain ⟨_, hd, D, hD, hz⟩ := q.2
  have hpx := weighted_bounds C p.1 hv
  have hqx := weighted_bounds D q.1 hz
  rcases K.commonFace C hC D hD with hdis | ⟨A, hAC, hAD, hA⟩
  · exact False.elim (Set.disjoint_left.mp hdis hpx (he ▸ hqx))
  · have hpa : coordinateMean p.1 ∈ A.carrier := by
      rw [hA]
      exact ⟨hpx, he ▸ hqx⟩
    have hqa : coordinateMean q.1 ∈ A.carrier := he ▸ hpa
    exact Subtype.ext (equal_of_common_cube_mean A p.1 q.1
      (support_on_face hAC p.1 hv hpa) (support_on_face hAD q.1 hz hqa) hc hd he)

private theorem realizationMap_surjective {d : ℕ} (K : CubicalComplex d) :
    Function.Surjective (realizationMap.{w} K) := by
  intro x
  obtain ⟨C, hC, hx⟩ := x.2
  obtain ⟨p, hc, hv, he⟩ := cube_mean_surjective.{w} C x.1 hx
  exact ⟨⟨p, Convexity.StdSimplex.support_weights_nonempty p, hc, C, hC, hv⟩, Subtype.ext he⟩

private theorem realizationMap_continuous {d : ℕ} (K : CubicalComplex d) :
    Continuous (realizationMap.{w} K) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  let S := ⋃ C ∈ (↑K.cubes : Set (Cube d)), {v : Vertex.{w} d | IsVertex C v}
  have hS : S.Finite := K.cubes.finite_toSet.biUnion fun C _ => finiteVertices C
  have he (p : (cubeTriangulation.{w} K).Realization) :
      coordinateMean p.1 j = ∑ v ∈ hS.toFinset, p.1.weights v * v.down j := by
    apply weightedValue_eq_sum
    obtain ⟨_, _, C, hC, hv⟩ := p.2
    intro v h
    exact hS.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨C, hC, hv v h⟩)
  change Continuous (fun p : (cubeTriangulation.{w} K).Realization => coordinateMean p.1 j)
  simp only [he]
  exact continuous_finsetSum _ (fun v _ =>
    (P202.Topology.continuous_realization_weight _ v).mul continuous_const)

private def cubicalRealization {d : ℕ} (K : CubicalComplex d) :
    (cubeTriangulation.{w} K).Realization ≃ₜ K.carrier := by
  letI := P202.SimplicialComparison.finiteSimplicialRealization_compact
    (cubeTriangulation.{w} K) (finiteCubeTriangulation K)
  let e := Equiv.ofBijective _ ⟨realizationMap_injective.{w} K, realizationMap_surjective.{w} K⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (realizationMap_continuous K)

private theorem finiteCubicalRetractHomology (R : Type u) [CommRing R] [IsNoetherianRing R]
    {d : ℕ} (K : CubicalComplex d) (X : TopCat.{w})
    (s : C(X, K.carrier)) (r : C(K.carrier, X)) (hr : Function.LeftInverse r s) :
    (∀ n : ℤ, Module.Finite R (Homology.H R X n)) ∧
      ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → IsZero (Homology.H R X n) := by
  let e := cubicalRealization.{w} K
  let es : C(K.carrier, (cubeTriangulation.{w} K).Realization) := ⟨e.symm, e.symm.continuous⟩
  let er : C((cubeTriangulation.{w} K).Realization, K.carrier) := ⟨e, e.continuous⟩
  let s' := TopCat.ofHom (es.comp s)
  let r' := TopCat.ofHom (r.comp er)
  have hr' : s' ≫ r' = 𝟙 X := by
    ext x
    change r (e (e.symm (s x))) = x
    rw [e.apply_symm_apply]
    exact hr x
  obtain ⟨hfin, N, hN⟩ := finiteSimplicialHomology R _ (finiteCubeTriangulation K)
  exact ⟨fun n => retractFiniteHomology s' r' hr' n (hfin n),
    N, fun n hn => retractZeroHomology s' r' hr' n (hN n hn)⟩

theorem integralFinite : Expected.integralFinite_type.{w} := by
  intro d K X s r hr
  exact finiteCubicalRetractHomology ℤ K X s r hr

theorem fieldFinite : Expected.fieldFinite_type.{u,w} := by
  intro F _ d K X s r hr
  obtain ⟨hfin, N, hN⟩ := finiteCubicalRetractHomology F K X s r hr
  exact ⟨fun n => hfin n, N, fun n hn => hN n (by exact_mod_cast hn)⟩


open HomologicalComplex

private abbrev generators (a : ℕ → ℕ) (n : ℕ) := ULift.{w} (Fin (a n) → ℤ)

private theorem finitePresentationInDegrees (C : ChainComplex (ModuleCat.{w} ℤ) ℕ)
    (hfin : ∀ n, Module.Finite ℤ (C.homology n)) (N : ℕ)
    (hz : ∀ n, N ≤ n → IsZero (C.homology n)) :
    ∃ (a : ℕ → ℕ) (p : ∀ n, generators.{w} a n →ₗ[ℤ] C.homology n),
      (∀ n, Function.Surjective (p n)) ∧ (∀ n, N ≤ n → a n = 0) := by
  have h (n : ℕ) : ∃ (m : ℕ) (p : (Fin m → ℤ) →ₗ[ℤ] C.homology n),
      Function.Surjective p ∧ (N ≤ n → m = 0) := by
    by_cases hn : N ≤ n
    · let := ModuleCat.subsingleton_of_isZero (hz n hn)
      exact ⟨0, 0, fun x => ⟨0, Subsingleton.elim _ x⟩, fun _ => rfl⟩
    · let := hfin n
      obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' (R := ℤ) (M := C.homology n)
      exact ⟨m, p, hp, fun hn' => (hn hn').elim⟩
  choose a p hp ha using h
  exact ⟨a, fun n => (p n).comp ULift.moduleEquiv.toLinearMap,
    fun n => (hp n).comp ULift.moduleEquiv.surjective, ha⟩

section Presentation

variable {C : ChainComplex (ModuleCat.{w} ℤ) ℕ} {a : ℕ → ℕ}
  (p : ∀ n, generators.{w} a n →ₗ[ℤ] C.homology n)

private abbrev relations (n : ℕ) : Submodule ℤ (generators a n) := (p n).ker

private abbrev previousRelations (n : ℕ) : Submodule ℤ (generators a n.pred) :=
  match n with
  | 0 => ⊥
  | n + 1 => relations p n

private abbrev presentationTerm (n : ℕ) := generators a n × previousRelations p n

private def presentationDifferential (n : ℕ) :
    presentationTerm p (n+1) →ₗ[ℤ] presentationTerm p n :=
  (LinearMap.inl ℤ _ _).comp ((relations p n).subtype.comp (LinearMap.snd ℤ _ _))

/-- In each degree, place the generators of that homology group alongside the
relations of the preceding group. The differential is inclusion of those
relations into the preceding generators. -/
private def presentationComplex : ChainComplex (ModuleCat.{w} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (presentationTerm p n))
    (fun n => ModuleCat.ofHom (presentationDifferential p n))
    (fun n => by ext x <;> simp [presentationDifferential])

private theorem presentationComplex_d (n : ℕ) :
    (presentationComplex p).d (n+1) n = ModuleCat.ofHom (presentationDifferential p n) := by
  exact ChainComplex.of_d
    (fun i => ModuleCat.of ℤ (presentationTerm p i))
    (fun i => ModuleCat.ofHom (presentationDifferential p i)) n

private def presentationInclusion (n : ℕ) :
    ModuleCat.of ℤ (generators a n) ⟶ (presentationComplex p).X n :=
  ModuleCat.ofHom (LinearMap.inl ℤ _ _)

private def presentationProjection (n : ℕ) :
    (presentationComplex p).X (n+1) ⟶ ModuleCat.of ℤ (generators a n) :=
  ModuleCat.ofHom ((relations p n).subtype.comp (LinearMap.snd ℤ _ _))

private theorem presentation_homologyProjection_exact (n : ℕ) :
    Function.Exact (presentationProjection p n).hom (p n) := by
  intro y
  constructor
  · intro hy
    exact ⟨(0, ⟨y, hy⟩), rfl⟩
  · rintro ⟨⟨_, y⟩, rfl⟩
    exact y.property

private theorem presentation_cycles_exact (n : ℕ) :
    Function.Exact (presentationInclusion p n).hom ((presentationComplex p).sc' (n+1) n n.pred).g.hom := by
  cases n with
  | zero =>
      intro x
      change ((presentationComplex p).d 0 0).hom x = 0 ↔ _
      rw [(presentationComplex p).shape 0 0 (by decide)]
      constructor
      · intro _
        refine ⟨x.1, Prod.ext rfl ?_⟩
        exact Subsingleton.elim (α := previousRelations p 0) _ _
      · intro _
        rfl
  | succ n =>
      intro x
      change ((presentationComplex p).d (n+1) n).hom x = 0 ↔ _
      have hd : (presentationComplex p).d (n+1) n =
          ModuleCat.ofHom (presentationDifferential p n) := presentationComplex_d p n
      rw [hd]
      constructor
      · intro hx
        refine ⟨x.1, Prod.ext rfl (Subtype.ext ?_)⟩
        exact (congrArg Prod.fst hx).symm
      · rintro ⟨t, rfl⟩
        rfl

private abbrev presentationHomologyData (hp : ∀ n, Function.Surjective (p n)) (n : ℕ) :
    ((presentationComplex p).sc' (n+1) n n.pred).LeftHomologyData := by
  let D := presentationComplex p
  let S := D.sc' (n+1) n n.pred
  let i := presentationInclusion p n
  let π := ModuleCat.ofHom (p n)
  have hiinj : Function.Injective i.hom := fun x y h => congrArg Prod.fst h
  have : Mono i := (ModuleCat.mono_iff_injective _).mpr hiinj
  let hi := ModuleCat.isLimitKernelFork i S.g (presentation_cycles_exact p n) hiinj
  have hlift : hi.lift (KernelFork.ofι _ S.zero) = presentationProjection p n := by
    apply (cancel_mono i).mp
    have hf : hi.lift (KernelFork.ofι S.f S.zero) ≫ i = S.f := Fork.IsLimit.lift_ι hi
    have hd : S.f = presentationProjection p n ≫ i :=
      (presentationComplex_d p n).trans (by rfl)
    exact hf.trans hd
  have he := presentation_homologyProjection_exact p n
  have hπ := ModuleCat.isColimitCokernelCofork (presentationProjection p n) π he (hp n)
  refine ⟨_, _, i, π, ?_, hi, ?_, ?_⟩
  · ext x
    exact (presentation_cycles_exact p n).apply_apply_eq_zero x
  · rw [hlift]
    ext x
    exact he.apply_apply_eq_zero x
  · let aux (f : S.X₁ ⟶ ModuleCat.of ℤ (generators a n))
        (h : f = presentationProjection p n) :
        IsColimit (CokernelCofork.ofπ (f := f) π (by
          rw [h]
          ext x
          exact he.apply_apply_eq_zero x)) := by
        subst f
        exact hπ
    exact aux _ hlift

end Presentation


private def changeCoefficients (F : Type) [Field F] : ModuleCat.{w} ℤ ⥤ ModuleCat.{w} F where
  obj M := ModuleCat.of F (F ⊗[ℤ] M)
  map f := ModuleCat.ofHom (f.hom.baseChange F)
  map_id M := by
    apply ModuleCat.hom_ext
    refine TensorProduct.AlgebraTensorModule.ext ?_
    intro s m
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine TensorProduct.AlgebraTensorModule.ext ?_
    intro s m
    rfl

private instance changeCoefficients_additive (F : Type) [Field F] :
    (changeCoefficients.{w} F).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    refine TensorProduct.AlgebraTensorModule.ext ?_
    intro s m
    change s ⊗ₜ[ℤ] (f m + g m) = s ⊗ₜ[ℤ] f m + s ⊗ₜ[ℤ] g m
    exact TensorProduct.tmul_add _ _ _

private def freeCoefficientEquiv (F : Type) [Field F] (I : Type w) :
    (F ⊗[ℤ] (I →₀ ℤ)) ≃ₗ[F] (I →₀ F) :=
  (Finsupp.basisSingleOne (R := ℤ) (ι := I)).baseChange F |>.repr

private theorem freeCoefficientEquiv_single (F : Type) [Field F] {I : Type w}
    (s : F) (i : I) :
    freeCoefficientEquiv F I (s ⊗ₜ[ℤ] Finsupp.single i 1) = Finsupp.single i s := by
  classical
  let b : Module.Basis I ℤ (I →₀ ℤ) := Finsupp.basisSingleOne
  change (b.baseChange F).repr (s ⊗ₜ[ℤ] b i) = _
  have he : s ⊗ₜ[ℤ] b i = s • (1 ⊗ₜ[ℤ] b i : F ⊗[ℤ] (I →₀ ℤ)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [he, ← Module.Basis.baseChange_apply, map_smul, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

set_option maxHeartbeats 800000 in
private def singularChangeCoefficientsIso (F : Type) [Field F] (X : TopCat.{w}) :
    ((changeCoefficients.{w} F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (P202Specs.SingularChains.complex ℤ ℤ X) ≅
      P202Specs.SingularChains.complex F F X := by
  classical
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (freeCoefficientEquiv F (P202Specs.SingularChains.Simplex X n)).toModuleIso) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply ModuleCat.hom_ext
  apply (Finsupp.basisSingleOne (R := ℤ)
    (ι := P202Specs.SingularChains.Simplex X (j+1))).baseChange F |>.ext
  intro x
  simp only [Module.Basis.baseChange_apply, Finsupp.coe_basisSingleOne]
  symm
  change freeCoefficientEquiv F _ (1 ⊗ₜ[ℤ]
      P202Specs.SingularChains.boundary ℤ ℤ X j (Finsupp.single x 1)) =
    P202Specs.SingularChains.boundary F F X j
      (freeCoefficientEquiv F _ (1 ⊗ₜ[ℤ] Finsupp.single x 1))
  rw [freeCoefficientEquiv_single]
  rw [P202.SingularChains.boundary_single, P202.SingularChains.boundary_single]
  simp only [TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (freeCoefficientEquiv F _)
    ((TensorProduct.mk ℤ F _ 1) ((-1 : ℤ)^i.val • Finsupp.single _ 1)) = _
  rw [map_zsmul, map_zsmul]
  change (-1 : ℤ)^i.val • (freeCoefficientEquiv F _) (1 ⊗ₜ[ℤ] Finsupp.single _ 1) = _
  rw [freeCoefficientEquiv_single]



/-- Lift the chosen generators to cycles and the chosen relations to chains.
The resulting map induces the identity under the presentation descriptions of
homology. Both complexes are bounded below and degreewise projective, so the
quasi-isomorphism is a chain homotopy equivalence. -/
private theorem finiteFreeHomotopyModel (C : ChainComplex (ModuleCat.{w} ℤ) ℕ)
    (hfin : ∀ n, Module.Finite ℤ (C.homology n)) [∀ n, Projective (C.X n)]
    (N : ℕ) (hz : ∀ n, N ≤ n → IsZero (C.homology n)) :
    ∃ D : ChainComplex (ModuleCat.{w} ℤ) ℕ, Nonempty (HomotopyEquiv D C) ∧
      (∀ n, Module.Free ℤ (D.X n)) ∧ (∀ n, Module.Finite ℤ (D.X n)) ∧
      (∀ n, N+1 ≤ n → IsZero (D.X n)) := by
  classical
  obtain ⟨a, p, hp, ha⟩ := finitePresentationInDegrees C hfin N hz
  let D := presentationComplex p
  let P n := ModuleCat.of ℤ (generators.{w} a n)
  let Q n := ModuleCat.of ℤ (relations p n)
  have hPF (n : ℕ) : Module.Free ℤ (P n) := by
    change Module.Free ℤ (ULift.{w} (Fin (a n) → ℤ))
    exact Module.Free.of_equiv ULift.moduleEquiv.symm
  have hQF (n : ℕ) : Module.Free ℤ (Q n) := by
    let := hPF n
    change Module.Free ℤ (relations p n)
    infer_instance
  have hPP (n : ℕ) : Projective (P n) := by
    let := hPF n
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (P n))
  have hQP (n : ℕ) : Projective (Q n) := by
    let := hQF n
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (Q n))
  let l (n : ℕ) : P n ⟶ C.cycles n := Projective.factorThru (ModuleCat.ofHom (p n)) (C.homologyπ n)
  have hl (n : ℕ) : l n ≫ C.homologyπ n = ModuleCat.ofHom (p n) :=
    Projective.factorThru_comp _ _
  let inc (n : ℕ) : Q n ⟶ P n := ModuleCat.ofHom (relations p n).subtype
  let B (n : ℕ) := ShortComplex.mk (C.toCycles (n+1) n) (C.homologyπ n)
    (C.toCycles_comp_homologyπ (n+1) n)
  have hB (n : ℕ) : (B n).Exact :=
    (B n).exact_of_g_is_cokernel (C.homologyIsCokernel (n+1) n (ChainComplex.prev ℕ n))
  have hik (n : ℕ) : (inc n ≫ l n) ≫ (B n).g = 0 := by
    change (inc n ≫ l n) ≫ C.homologyπ n = 0
    rw [Category.assoc, hl]
    ext x
    exact x.property
  let k (n : ℕ) : Q n ⟶ C.X (n+1) := (hB n).liftFromProjective (inc n ≫ l n) (hik n)
  have hk (n : ℕ) : k n ≫ C.toCycles (n+1) n = inc n ≫ l n :=
    (hB n).liftFromProjective_comp _ _
  let g (n : ℕ) : P n ⟶ C.X n := l n ≫ C.iCycles n
  let upper (n : ℕ) : previousRelations p n →ₗ[ℤ] C.X n :=
    match n with
    | 0 => 0
    | n+1 => (k n).hom
  let f (n : ℕ) : D.X n ⟶ C.X n := ModuleCat.ofHom ((g n).hom.coprod (upper n))
  have hg (n : ℕ) : presentationInclusion p n ≫ f n = g n := by
    ext x
    change (g n).hom x + upper n 0 = (g n).hom x
    rw [map_zero, add_zero]
  let φ : D ⟶ C :=
    { f := f
      comm' := fun i j hij => by
        change j + 1 = i at hij
        subst i
        rw [show D.d (j+1) j = presentationProjection p j ≫ presentationInclusion p j
          by
            calc
              _ = ModuleCat.ofHom (presentationDifferential p j) := presentationComplex_d p j
              _ = _ := rfl,
          Category.assoc, hg]
        ext x
        change (C.d (j+1) j).hom ((g (j+1)).hom x.1 + (k j).hom x.2) =
          (g j).hom x.2.val
        rw [map_add]
        have hzero : g (j+1) ≫ C.d (j+1) j = 0 := by
          dsimp [g]
          rw [Category.assoc, C.iCycles_d, comp_zero]
        have hkk : k j ≫ C.d (j+1) j = inc j ≫ g j := by
          rw [← C.toCycles_i, ← Category.assoc, hk, Category.assoc]
        change (g (j+1) ≫ C.d (j+1) j).hom x.1 +
          (k j ≫ C.d (j+1) j).hom x.2 = _
        rw [hzero, hkk]
        rw [ModuleCat.hom_zero, LinearMap.zero_apply, zero_add]
        rfl }
  have hq : QuasiIso φ := by
    rw [quasiIso_iff]
    intro n
    have hn : (ComplexShape.down ℕ).next n = n.pred := by
      cases n with
      | zero => exact ChainComplex.next_nat_zero
      | succ n => exact ChainComplex.next_nat_succ n
    rw [quasiIsoAt_iff' φ (n+1) n n.pred (ChainComplex.prev ℕ n) hn, ShortComplex.quasiIso_iff]
    let d := presentationHomologyData p hp n
    let S := C.sc' (n+1) n n.pred
    have hc₁ : C.iCycles n ≫ S.g = 0 := C.iCycles_d n n.pred
    let hlc : IsLimit (KernelFork.ofι (C.iCycles n) hc₁) := C.cyclesIsKernel n n.pred hn
    have hc₂ : hlc.lift (KernelFork.ofι S.f S.zero) = C.toCycles (n+1) n := by
      apply (cancel_mono (C.iCycles n)).mp
      calc
        _ = S.f := Fork.IsLimit.lift_ι hlc
        _ = _ := (C.toCycles_i (n+1) n).symm
    let c : S.LeftHomologyData :=
      ⟨_, _, C.iCycles n, C.homologyπ n, hc₁, hlc,
        by rw [hc₂]; exact C.toCycles_comp_homologyπ (n+1) n,
        by
          let aux (f : S.X₁ ⟶ C.cycles n) (h : f = C.toCycles (n+1) n) :
              IsColimit (CokernelCofork.ofπ (f := f) (C.homologyπ n) (by
                rw [h]; exact C.toCycles_comp_homologyπ (n+1) n)) := by
            subst f
            exact C.homologyIsCokernel (n+1) n (ChainComplex.prev ℕ n)
          exact aux _ hc₂⟩
    let m := (shortComplexFunctor' _ _ (n+1) n n.pred).map φ
    let md : ShortComplex.LeftHomologyMapData m d c :=
      { φK := l n
        φH := 𝟙 _
        commi := by
          change g n = presentationInclusion p n ≫ f n
          exact (hg n).symm
        commf' := by
          have hcf : c.f' = C.toCycles (n+1) n := hc₂
          change d.f' ≫ l n = f (n+1) ≫ c.f'
          rw [hcf]
          apply (cancel_mono (C.iCycles n)).mp
          calc
            _ = (d.f' ≫ presentationInclusion p n) ≫ f n := by
              rw [Category.assoc]
              change d.f' ≫ g n = d.f' ≫ (presentationInclusion p n ≫ f n)
              rw [hg]
            _ = D.d (n+1) n ≫ f n := congrArg (fun z => z ≫ f n) d.f'_i
            _ = f (n+1) ≫ C.d (n+1) n := (φ.comm (n+1) n).symm
            _ = _ := by rw [Category.assoc, C.toCycles_i]
        commπ := by
          change ModuleCat.ofHom (p n) ≫ 𝟙 _ = l n ≫ C.homologyπ n
          rw [Category.comp_id, hl] }
    have h := ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality (φ := m) d c
    rw [md.leftHomologyMap'_eq] at h
    have hmd : md.φH = 𝟙 (C.homology n) := rfl
    rw [hmd, Category.comp_id] at h
    change IsIso (ShortComplex.homologyMap m)
    have he : ShortComplex.homologyMap m = d.homologyIso.hom ≫ c.homologyIso.inv := by
      rw [← cancel_mono c.homologyIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact h.symm
    rw [he]
    infer_instance
  have hDF (n : ℕ) : Module.Free ℤ (D.X n) := by
    cases n with
    | zero =>
        change Module.Free ℤ (generators.{w} a 0 × (⊥ : Submodule ℤ (generators.{w} a 0)))
        infer_instance
    | succ n =>
        change Module.Free ℤ (generators.{w} a (n+1) × relations p n)
        infer_instance
  have hDP (n : ℕ) : Projective (D.X n) := by
    let := hDF n
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (D.X n))
  obtain ⟨e, _⟩ := (ChainComplex.quasiIso_iff_of_projective φ).mp hq
  refine ⟨D, ⟨e⟩, hDF, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
        change Module.Finite ℤ (generators.{w} a 0 × (⊥ : Submodule ℤ (generators.{w} a 0)))
        infer_instance
    | succ n =>
        change Module.Finite ℤ (generators.{w} a (n+1) × relations p n)
        infer_instance
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
        have ha₀ := ha n (by omega)
        have ha₁ := ha (n+1) (by omega)
        have ht (i : ℕ) (he : a i = 0) : Subsingleton (generators.{w} a i) := by
          change Subsingleton (ULift (Fin (a i) → ℤ))
          rw [he]
          infer_instance
        have := ht n ha₀
        have := ht (n+1) ha₁
        have : Subsingleton (D.X (n+1)) := by
          change Subsingleton (generators.{w} a (n+1) × relations p n)
          infer_instance
        exact ModuleCat.isZero_of_subsingleton _


private theorem fieldEulerFromIntegralModel {X : TopCat.{w}}
    (D : ChainComplex (ModuleCat.{w} ℤ) ℕ)
    (e : HomotopyEquiv D (P202Specs.SingularChains.complex ℤ ℤ X))
    (hfree : ∀ n, Module.Free ℤ (D.X n)) (hfin : ∀ n, Module.Finite ℤ (D.X n))
    (N : ℕ) (hzero : ∀ n, N ≤ n → IsZero (D.X n))
    (F : Type) [Field F] (hF : FieldFinite F X) :
    Homology.ordinaryEuler F X hF =
      ∑ n ∈ Finset.range N, (-1 : ℤ)^n * (Module.finrank ℤ (D.X n) : ℤ) := by
  let G := changeCoefficients.{w} F
  let DF := (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj D
  have hDFfin (n : ℕ) : FiniteDimensional F (DF.X n) := by
    change Module.Finite F (F ⊗[ℤ] D.X n)
    infer_instance
  have hDFzero (n : ℕ) (hn : N ≤ n) : IsZero (DF.X n) := by
    change IsZero (G.obj (D.X n))
    exact G.map_isZero (hzero n hn)
  let HF (n : ℕ) : DF.homology n ≅ Homology.H F X (n : ℤ) :=
    (G.mapHomotopyEquiv e).toHomologyIso n ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso (singularChangeCoefficientsIso F X) ≪≫
      ((P202Specs.SingularChains.complex F F X).extendHomologyIso
        (P202Specs.SingularChains.degreeEmbedding 0)
        (j := n) (j' := (n : ℤ)) (zero_add (n : ℤ))).symm
  have hFzero (n : ℕ) (hn : N ≤ n) : IsZero (Homology.H F X (n : ℤ)) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ _ (hDFzero n hn)).of_iso (HF n).symm
  have ht := Homology.eulerNumber_eq_sum F (fun n : ℕ => Homology.H F X (n : ℤ)) hF N hFzero
  change Homology.ordinaryEuler F X hF = _ at ht
  rw [ht]
  calc
    _ = ∑ n ∈ Finset.range N, (-1 : ℤ)^n * (Module.finrank F (DF.homology n) : ℤ) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [(HF n).toLinearEquiv.finrank_eq]
    _ = ∑ n ∈ Finset.range N, (-1 : ℤ)^n * (Module.finrank F (DF.X n) : ℤ) :=
      (P202.Homology.EulerPoincare.chainEulerFiniteSum DF N (hDFzero N le_rfl)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      change (-1 : ℤ)^n * (Module.finrank F (F ⊗[ℤ] D.X n) : ℤ) = _
      rw [Module.finrank_baseChange]

theorem euler_eq : Expected.euler_eq_type.{w} := by
  intro d K X s r hr
  have hQ := fieldFinite ℚ K X s r hr
  have h₂ := fieldFinite (ZMod 2) K X s r hr
  obtain ⟨hfin, N, hzero⟩ := integralFinite K X s r hr
  let C := P202Specs.SingularChains.complex ℤ ℤ X
  let H (n : ℕ) : Homology.H ℤ X (n : ℤ) ≅ C.homology n :=
    C.extendHomologyIso (P202Specs.SingularChains.degreeEmbedding 0)
      (j := n) (j' := (n : ℤ)) (zero_add (n : ℤ))
  have hCfin (n : ℕ) : Module.Finite ℤ (C.homology n) := by
    let := hfin (n : ℤ)
    exact Module.Finite.of_surjective (H n).toLinearEquiv.toLinearMap
      (H n).toLinearEquiv.surjective
  have hCzero (n : ℕ) (hn : N ≤ n) : IsZero (C.homology n) :=
    (hzero n (by exact_mod_cast hn)).of_iso (H n).symm
  have hCproj (n : ℕ) : Projective (C.X n) := by
    change Projective (ModuleCat.of ℤ
      (P202Specs.SingularChains.Simplex X n →₀ ℤ))
    exact ModuleCat.projective_of_free Finsupp.basisSingleOne
  obtain ⟨D, ⟨e⟩, hf, hfinD, hz⟩ := finiteFreeHomotopyModel C hCfin N hCzero
  exact ⟨hQ, h₂,
    (fieldEulerFromIntegralModel D e hf hfinD _ hz ℚ hQ).trans
      (fieldEulerFromIntegralModel D e hf hfinD _ hz (ZMod 2) h₂).symm⟩

end JointGeometry.RetractFinite
