import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPairModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Sort

open scoped BigOperators

namespace LocalUniformity.InvPairModel

open InvPairSpec InvSizeSpec

noncomputable section

universe u v

private theorem layer_mem_iff {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : BchSpec.LieFiltration N k} {i : ℕ}
    (h : (F.layer i : Set N.Algebra) = M.toFilteredLieGroup.lieLayer i) (z : N.Algebra) :
    z ∈ M.lieLayer i ↔ z ∈ F.layer i :=
  Iff.of_eq (congrArg (fun S : Set N.Algebra => z ∈ S) h.symm)

/-- Algebraic closure of the pair layers. The off-diagonal bracket gains one
degree because at least one of its entries is an off-diagonal difference. -/
theorem pairLayer_bracket {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (i j : ℕ)
    {x y : N.Algebra × N.Algebra} (hx : x ∈ pairLayer M i) (hy : y ∈ pairLayer M j) :
    ⁅x, y⁆ ∈ pairLayer M (i + j) := by
  obtain ⟨F, hF⟩ := LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup
  have hF' (a : ℕ) (z : N.Algebra) : z ∈ M.toFilteredLieGroup.lieLayer a ↔ z ∈ F.layer a := by
    rw [← (hF a).1]
    rfl
  obtain ⟨hx₂, hx₁₂⟩ := hx
  obtain ⟨hy₂, hy₁₂⟩ := hy
  have h2 := F.bracket_mem _ _ ((hF' _ _).mp hx₂) ((hF' _ _).mp hy₂)
  have h3 := F.bracket_mem _ _ ((hF' _ _).mp hx₂) ((hF' _ _).mp hy₁₂)
  have h4 := F.bracket_mem _ _ ((hF' _ _).mp hx₁₂) ((hF' _ _).mp hy₂)
  have h5 := F.bracket_mem _ _ ((hF' _ _).mp hx₁₂) ((hF' _ _).mp hy₁₂)
  have hle : max 1 (i + j) ≤ max 1 i + max 1 j := by omega
  change ⁅x.2, y.2⁆ ∈ M.toFilteredLieGroup.lieLayer (max 1 (i + j)) ∧
    ⁅x.1, y.1⁆ - ⁅x.2, y.2⁆ ∈ M.toFilteredLieGroup.lieLayer (max 1 (i + j) + 1)
  refine ⟨(hF' _ _).mpr (F.decreasing hle h2), (hF' _ _).mpr ?_⟩
  have heq : ⁅x.1, y.1⁆ - ⁅x.2, y.2⁆ =
      ⁅x.2, y.1 - y.2⁆ + ⁅x.1 - x.2, y.2⁆ + ⁅x.1 - x.2, y.1 - y.2⁆ := by
    simp only [lie_sub, sub_lie]
    abel
  rw [heq]
  exact (F.layer _).add_mem
    ((F.layer _).add_mem (F.decreasing (by omega) h3) (F.decreasing (by omega) h4))
    (F.decreasing (by omega) h5)

/-- Each differenced layer is the underlying set of a Lie subalgebra. -/
def pairLieLayer {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (i : ℕ) :
    LieSubalgebra ℝ (N.Algebra × N.Algebra) where
  carrier := pairLayer M i
  zero_mem' := by
    obtain ⟨F, hF⟩ := LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup
    change 0 ∈ M.toFilteredLieGroup.lieLayer (max 1 i) ∧ 0 - 0 ∈ M.toFilteredLieGroup.lieLayer (max 1 i + 1)
    rw [sub_zero, ← (hF _).1, ← (hF _).1]
    exact ⟨(F.layer _).zero_mem, (F.layer _).zero_mem⟩
  add_mem' := by
    obtain ⟨F, hF⟩ := LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    change x.2 + y.2 ∈ M.toFilteredLieGroup.lieLayer (max 1 i) ∧
      (x.1 + y.1) - (x.2 + y.2) ∈ M.toFilteredLieGroup.lieLayer (max 1 i + 1)
    rw [add_sub_add_comm]
    have h₀ := layer_mem_iff (M := M) (hF (max 1 i)).1
    have h₁ := layer_mem_iff (M := M) (hF (max 1 i + 1)).1
    exact ⟨(h₀ _).mpr ((F.layer _).add_mem ((h₀ _).mp hx) ((h₀ _).mp hy)),
      (h₁ _).mpr ((F.layer _).add_mem ((h₁ _).mp hx') ((h₁ _).mp hy'))⟩
  smul_mem' := by
    obtain ⟨F, hF⟩ := LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup
    rintro a x ⟨hx, hx'⟩
    change a • x.2 ∈ M.toFilteredLieGroup.lieLayer (max 1 i) ∧
      a • x.1 - a • x.2 ∈ M.toFilteredLieGroup.lieLayer (max 1 i + 1)
    rw [← smul_sub]
    have h₀ := layer_mem_iff (M := M) (hF (max 1 i)).1
    have h₁ := layer_mem_iff (M := M) (hF (max 1 i + 1)).1
    exact ⟨(h₀ _).mpr ((F.layer _).smul_mem a ((h₀ _).mp hx)),
      (h₁ _).mpr ((F.layer _).smul_mem a ((h₁ _).mp hx'))⟩
  lie_mem' {x y} hx hy := pairLayer_bracket M i i hx hy |>.imp
    (fun h => M.decreasing (by omega : max 1 i ≤ max 1 (i + i)) h)
    (fun h => M.decreasing (by omega : max 1 i + 1 ≤ max 1 (i + i) + 1) h)


theorem boundedRepresentative (hbox : GridsSpec.fundamentalBoxStatement.{u,v})
    (s k : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
      (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ g : N.G, ∃ a γ : N.G,
        a ∈ HaarBoxSpec.unitRegion (orderedExponential fun j => B.basis j) ∧
        γ ∈ X.lattice ∧ g = a * γ ∧
        ‖ChartSpec.logCoords B.basis a‖ ≤ (GridsSpec.budget d M C : ℝ) := by
  obtain ⟨C, hC⟩ := hbox s k
  refine ⟨C, ?_⟩
  intro N d M X B hs hM hB g
  obtain ⟨hhaar, hbound, _⟩ := hC N d M X B hs hM hB
  obtain ⟨a, ⟨ha, hcoset⟩, _⟩ := hhaar.2.2.2.1 (QuotientGroup.mk g)
  refine ⟨a, a⁻¹ * g, ha, QuotientGroup.eq.mp hcoset, ?_, (hbound a ha).1⟩
  group

section Translation

open InvPolySpec

private def binomialWeight {r : ℕ} (b : Point r) (a j : Fin r → ℕ) : ℝ :=
  ∏ i, ((a i).choose (j i) : ℝ) * (b i : ℝ) ^ (a i - j i)

private theorem binomialWeight_eq_zero {r : ℕ} (b : Point r) (a j : Fin r → ℕ)
    (h : ¬ ∀ i, j i ≤ a i) : binomialWeight b a j = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt hi]

theorem translated_eval {E : Type*} [AddCommMonoid E] [Module ℝ E] {r k : ℕ}
    (b : Point r) (c : MultiIndex r k → E) (x : Fin r → ℝ) :
    (∑ j, monomial j.val x • translatedCoefficients b c j) =
      ∑ a, monomial a.val (x + realPoint b) • c a := by
  classical
  simp only [translatedCoefficients, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_smul]
  congr 1
  let I := (i : Fin r) → Fin (a.val i + 1)
  let jOf (j : I) : MultiIndex r k :=
    ⟨fun i => j i, (Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (j i).isLt).trans a.prop⟩
  change (∑ j : MultiIndex r k, monomial j.val x * binomialWeight b a.val j.val) = _
  calc
    _ = ∑ j : I, monomial (jOf j).val x * binomialWeight b a.val (jOf j).val := by
      let S := (Finset.univ : Finset (MultiIndex r k)).filter (fun j => ∀ i, j.val i ≤ a.val i)
      have hS : (∑ j ∈ S, monomial j.val x * binomialWeight b a.val j.val) =
          ∑ j : MultiIndex r k, monomial j.val x * binomialWeight b a.val j.val := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rw [binomialWeight_eq_zero b _ _ (by simpa [S] using hj), mul_zero]
      rw [← hS]
      symm
      apply Finset.sum_bij (fun j _ => jOf j)
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Nat.le_of_lt_succ (j i).isLt⟩
      · intro y _ z _ he
        exact funext fun i => Fin.ext (congrFun (congrArg Subtype.val he) i)
      · intro j hj
        have h := (Finset.mem_filter.mp hj).2
        exact ⟨fun i => ⟨j.val i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intros
        rfl
    _ = _ := by
      simp only [monomial, binomialWeight, jOf, Pi.add_apply, realPoint, add_pow,
        ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum, ← Finset.prod_mul_distrib, mul_assoc]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro i _
      ring


end Translation

section FirstLayer

open InvPolySpec

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private idealProjection law_of_lie_eq_zero quotient_cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

private theorem degree_two_bracket {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (x y : N.Algebra) :
    ⁅x, y⁆ ∈ M.lieLayer 2 := by
  obtain ⟨L, hL⟩ := LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup
  change ⁅x, y⁆ ∈ M.toFilteredLieGroup.lieLayer 2
  rw [← (hL 2).1]
  exact L.bracket_mem 1 1 (by rw [L.layer_one]; trivial) (by rw [L.layer_one]; trivial)

private def firstLayerCoordinate {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (i : Fin j) : N.Algebra →ₗ[ℝ] ℝ :=
  (LinearMap.proj (Fin.castLE hj i)).comp B.basis.equivFun.toLinearMap

private theorem firstLayerCoordinate_vanishes {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra))
    (i : Fin j) {z : N.Algebra} (hz : z ∈ M.lieLayer 2) :
    firstLayerCoordinate B hj i z = 0 := by
  rw [ht] at hz
  exact (mem_tail_iff_coords B.basis _ _).mp hz _ i.isLt

private theorem firstLayer_log_mul {N : NilpotentLieGroup.{u,v}} {k d j s : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra))
    (hs : N.lowerCentral (s + 1) = ⊥)
    (i : Fin j) (g h : N.G) :
    firstLayerCoordinate B hj i (N.log (g * h)) =
      firstLayerCoordinate B hj i (N.log g) + firstLayerCoordinate B hj i (N.log h) := by
  let I : LieIdeal ℝ N.Algebra :=
    { (basisTail (fun i => B.basis i) j) with
      lie_mem := fun hx => B.ideal_tail j _ _ hx }
  let f := firstLayerCoordinate B hj i
  have hI : I.toSubmodule ≤ LinearMap.ker f := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    apply firstLayerCoordinate_vanishes B hj ht i
    rw [ht]
    exact hz
  let F := I.toSubmodule.liftQ f hI
  change F (idealProjection I (N.log (g * h))) =
    F (idealProjection I (N.log g)) + F (idealProjection I (N.log h))
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  rw [LocalUniformity.Bch.coordinateLaw N s hs,
    BchPolynomial.naturality s s hs' (quotient_cutoff I hs') (idealProjection I)]
  have hbr : ⁅idealProjection I (N.log g), idealProjection I (N.log h)⁆ = 0 := by
    rw [← LieHom.map_lie]
    change I.toSubmodule.mkQ _ = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change _ ∈ basisTail (fun i => B.basis i) j
    exact (congrArg (fun S : Set N.Algebra => ⁅N.log g, N.log h⁆ ∈ S) ht).mp
      (degree_two_bracket M _ _)
  rw [law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
    (quotient_cutoff I hs') hbr, map_add]

private theorem firstLayer_ordered {N : NilpotentLieGroup.{u,v}} {k d j s : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra))
    (hs : N.lowerCentral (s + 1) = ⊥) (i : Fin j) (t : Fin d → ℝ) :
    firstLayerCoordinate B hj i (N.log (orderedExponential (fun l => B.basis l) t)) =
      t (Fin.castLE hj i) := by
  classical
  let f := firstLayerCoordinate B hj i
  have hlexp (x : N.Algebra) : N.log (N.exp x) = x :=
    (LocalUniformity.Bch.diffeomorphism N).1 x
  have ho : N.log 1 = 0 := (congrArg N.log (ExpDerivative.exponential N).1.1).symm.trans (hlexp 0)
  have hprod (l : List N.G) : f (N.log l.prod) = (l.map (fun g => f (N.log g))).sum := by
    induction l with
    | nil => simp [ho]
    | cons g l ih =>
      rw [List.prod_cons, List.map_cons, List.sum_cons, ← ih]
      exact firstLayer_log_mul B hj ht hs i g l.prod
  unfold orderedExponential
  rw [hprod, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hlexp, map_smul, smul_eq_mul]
  have hf (l : Fin d) : f (B.basis l) = if l = Fin.castLE hj i then 1 else 0 := by
    change B.basis.repr (B.basis l) (Fin.castLE hj i) = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp [hf, mul_ite]

theorem firstLayer_fractionalPart {N : NilpotentLieGroup.{u,v}} {k d j s r : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra))
    (hs : N.lowerCentral (s + 1) = ⊥) (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (hp : p.eval 0 = 1) (h : Point r) (a γ : N.G)
    (ha : a ∈ HaarBoxSpec.unitRegion (orderedExponential fun j => B.basis j))
    (hγ : γ ∈ M.lattice) (hdecomp : p.eval (realPoint h) = a * γ) (i : Fin j) :
    firstLayerCoords B hj (N.log a) i =
      Int.fract (firstLayerCoords B hj (linearPartAt p h) i) := by
  classical
  let f := firstLayerCoordinate B hj i
  change f (N.log a) = Int.fract (f (linearPartAt p h))
  have hzero : p.logPolynomial 0 = 0 := by
    apply (LocalUniformity.Bch.diffeomorphism N).1.injective
    simpa only [AdaptedPolynomial.eval, (ExpDerivative.exponential N).1.1] using hp
  have hmon (β : MultiIndex r k) (hβ : totalDegree β.val = 0) :
      monomial β.val (realPoint h) = monomial β.val 0 := by
    unfold monomial
    apply Finset.prod_congr rfl
    intro l _
    have hz : β.val l = 0 := by
      have := Finset.single_le_sum (f := β.val) (fun l _ => Nat.zero_le (β.val l)) (Finset.mem_univ l)
      change β.val l ≤ totalDegree β.val at this
      omega
    simp [hz]
  have hvanish (β : MultiIndex r k) (hβ : 2 ≤ totalDegree β.val) : f (p.coefficient β) = 0 :=
    firstLayerCoordinate_vanishes B hj ht i (M.decreasing hβ (p.mem_layer β))
  have he : f (linearPartAt p h) = f (p.logPolynomial (realPoint h)) := by
    have hsum : f (p.logPolynomial (realPoint h) - p.logPolynomial 0) = f (linearPartAt p h) := by
      simp only [AdaptedPolynomial.logPolynomial, linearPartAt, map_sub, map_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro β _
      by_cases hβ : totalDegree β.val = 1
      · have hold : monomial β.val 0 = 0 := by
          have hex : ∃ l, β.val l ≠ 0 := by
            by_contra! hn
            simp [totalDegree, hn] at hβ
          obtain ⟨l, hl⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ l) (zero_pow hl)
        simp [hβ, hold]
      · by_cases hβ₀ : totalDegree β.val = 0
        · rw [hmon β hβ₀]
          simp [hβ]
        · simp [hβ, hvanish β (by omega), map_smul]
    rw [hzero, sub_zero] at hsum
    exact hsum.symm
  obtain ⟨t, ht', rfl⟩ := ha
  change γ ∈ (M.lattice : Set N.G) at hγ
  rw [← B.integral] at hγ
  obtain ⟨z, rfl⟩ := hγ
  have hcoords := firstLayer_log_mul B hj ht hs i
    (orderedExponential (fun l => B.basis l) t)
    (orderedExponential (fun l => B.basis l) (fun l => z l))
  have hlog : N.log (p.eval (realPoint h)) = p.logPolynomial (realPoint h) :=
    (LocalUniformity.Bch.diffeomorphism N).1 _
  rw [← hdecomp, hlog, ← he, firstLayer_ordered B hj ht hs, firstLayer_ordered B hj ht hs] at hcoords
  rw [firstLayer_ordered B hj ht hs]
  rw [hcoords, Int.fract_add_intCast]
  exact (Int.fract_eq_self.mpr (ht' _ (Set.mem_univ _))).symm

end FirstLayer

section PairAlgebra

open InvPolySpec

private abbrev LieLayers {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) := (Classical.choose (LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup))

private theorem lieLayers_eq {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (i : ℕ) :
    (LieLayers M |>.layer i : Set N.Algebra) = M.lieLayer i :=
  (Classical.choose_spec (LocalUniformity.Bch.logarithmFiltration N k M.toFilteredLieGroup) i).1

theorem translated_coefficient_sub {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (b : Point r) (j : MultiIndex r k) :
    translatedCoefficients b p.coefficient j - p.coefficient j ∈ M.lieLayer (totalDegree j.val + 1) := by
  classical
  let L := LieLayers M
  have hmem (a : MultiIndex r k) (ha : a ≠ j) :
      binomialWeight b a.val j.val • p.coefficient a ∈ L.layer (totalDegree j.val + 1) := by
    by_cases h : ∀ i, j.val i ≤ a.val i
    · have hlt : totalDegree j.val < totalDegree a.val := by
        apply Finset.sum_lt_sum (fun i _ => h i)
        by_contra! hn
        apply ha
        apply Subtype.ext
        funext i
        exact le_antisymm (hn i (Finset.mem_univ i)) (h i)
      refine (L.layer _).smul_mem _ (L.decreasing (Nat.succ_le_of_lt hlt) ?_)
      exact (layer_mem_iff (lieLayers_eq M _) _).mp (p.mem_layer a)
    · rw [binomialWeight_eq_zero b _ _ h, zero_smul]
      exact (L.layer _).zero_mem
  apply (layer_mem_iff (lieLayers_eq M _) _).mpr
  change (∑ a, binomialWeight b a.val j.val • p.coefficient a) - p.coefficient j ∈ L.layer _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hself : binomialWeight b j.val j.val = 1 := by simp [binomialWeight]
  rw [hself, one_smul, add_sub_cancel_right]
  exact (L.layer _).toSubmodule.sum_mem (fun a ha => hmem a (Finset.ne_of_mem_erase ha))

open private centralSeries_le_layer from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket

/-- The last lower-central term is contained in the corresponding filtration layer. -/
theorem central_mem_filtration {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (hs : 0 < s) {z : N.Algebra}
    (hz : z ∈ N.lowerCentral s) : z ∈ M.lieLayer s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply (layer_mem_iff (lieLayers_eq M _) _).mpr
  exact centralSeries_le_layer (LieLayers M) j (by simpa [NilpotentLieGroup.lowerCentral] using hz)

theorem centralKernel_subset_pair {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (hs : 2 ≤ s)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) :
    centralKernel N s η ⊆ pairLayer M 0 := by
  rintro _ ⟨z, w, rfl, _⟩
  change w.val ∈ M.lieLayer 1 ∧ z.val - w.val ∈ M.lieLayer 2
  have hw := central_mem_filtration M (by omega : 0 < s) w.property
  have hsub : (z - w).val ∈ M.lieLayer s :=
    central_mem_filtration M (by omega) (z - w).property
  exact ⟨M.decreasing (by omega) hw, M.decreasing hs hsub⟩

end PairAlgebra

section PairPolynomial

open InvPolySpec LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

variable {N : NilpotentLieGroup.{u,v}} {k r : ℕ}

private def pairGrade (M : FilteredNilmanifold N k) (i : ℕ) :
    Submodule ℝ (N.Algebra × N.Algebra) :=
  (LieLayers M |>.layer i).toSubmodule.comap (LinearMap.snd ℝ N.Algebra N.Algebra) ⊓
    (LieLayers M |>.layer (i + 1)).toSubmodule.comap
      (LinearMap.fst ℝ N.Algebra N.Algebra - LinearMap.snd ℝ N.Algebra N.Algebra)

private theorem mem_pairGrade {M : FilteredNilmanifold N k} {i : ℕ} {z : N.Algebra × N.Algebra} :
    z ∈ pairGrade M i ↔ z.2 ∈ (LieLayers M).layer i ∧ z.1 - z.2 ∈ (LieLayers M).layer (i + 1) :=
  Iff.rfl

private theorem pairGrade_zero (M : FilteredNilmanifold N k) : pairGrade M 0 = ⊤ := by
  rw [pairGrade, (LieLayers M).layer_zero, (LieLayers M).layer_one]
  simp

private theorem pairGrade_trivial (M : FilteredNilmanifold N k) (i : ℕ) (hi : k < i) :
    pairGrade M i = ⊥ := by
  ext z
  rw [mem_pairGrade, (LieLayers M).trivial i hi, (LieLayers M).trivial (i + 1) (by omega)]
  simp [Prod.ext_iff, sub_eq_zero]
  exact ⟨fun ⟨h₂, h₁⟩ => ⟨h₁.trans h₂, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁.trans h₂.symm⟩⟩

private theorem pairGrade_bracket {M : FilteredNilmanifold N k} {i j : ℕ}
    {x y : N.Algebra × N.Algebra} (hx : x ∈ pairGrade M i) (hy : y ∈ pairGrade M j) :
    ⁅x, y⁆ ∈ pairGrade M (i + j) := by
  let L := LieLayers M
  obtain ⟨hx₂, hxd⟩ := mem_pairGrade.mp hx
  obtain ⟨hy₂, hyd⟩ := mem_pairGrade.mp hy
  refine mem_pairGrade.mpr ⟨L.bracket_mem _ _ hx₂ hy₂, ?_⟩
  change ⁅x.1, y.1⁆ - ⁅x.2, y.2⁆ ∈ L.layer (i + j + 1)
  have he : ⁅x.1, y.1⁆ - ⁅x.2, y.2⁆ =
      ⁅x.2, y.1 - y.2⁆ + ⁅x.1 - x.2, y.2⁆ + ⁅x.1 - x.2, y.1 - y.2⁆ := by
    simp only [lie_sub, sub_lie]
    abel
  rw [he]
  exact (L.layer _).add_mem
    ((L.layer _).add_mem (L.decreasing (by omega) (L.bracket_mem _ _ hx₂ hyd))
      (L.decreasing (by omega) (L.bracket_mem _ _ hxd hy₂)))
    (L.decreasing (by omega) (L.bracket_mem _ _ hxd hyd))

private def pairPolynomials (M : FilteredNilmanifold N k) (r : ℕ) :
    Submodule ℝ ((Fin r → ℝ) → N.Algebra × N.Algebra) where
  carrier := { f | ∃ c : MultiIndex r k → N.Algebra × N.Algebra,
    (∀ j, c j ∈ pairGrade M (totalDegree j.val)) ∧
    ∀ x, (∑ j, monomial j.val x • c j) = f x }
  zero_mem' := ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨d, hd, hg⟩
    exact ⟨fun j => c j + d j, fun j => Submodule.add_mem _ (hc j) (hd j),
      fun x => by simp [smul_add, Finset.sum_add_distrib, hf, hg]⟩
  smul_mem' := by
    rintro t f ⟨c, hc, hf⟩
    refine ⟨fun j => t • c j, fun j => Submodule.smul_mem _ t (hc j), fun x => ?_⟩
    change _ = t • f x
    rw [← hf x, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

private theorem pairPolynomials_monomial (M : FilteredNilmanifold N k)
    (a : Fin r → ℕ) {z : N.Algebra × N.Algebra}
    (hz : z ∈ pairGrade M (totalDegree a)) :
    (fun x => monomial a x • z) ∈ pairPolynomials M r := by
  classical
  by_cases h : totalDegree a ≤ k
  · let b : MultiIndex r k := ⟨a, h⟩
    refine ⟨fun j => if j = b then z else 0, fun j => ?_, fun x => ?_⟩
    · by_cases hj : j = b
      · subst j
        simpa only [ite_true] using hz
      · simp [hj]
    · rw [Finset.sum_eq_single b]
      · change monomial a x • (if b = b then z else 0) = monomial a x • z
        simp
      · intro j _ hj
        simp [hj]
      · simp
  · rw [pairGrade_trivial M _ (by omega), Submodule.mem_bot] at hz
    subst z
    convert (pairPolynomials M r).zero_mem
    simp

private theorem pairPolynomials_const (M : FilteredNilmanifold N k) (z : N.Algebra × N.Algebra) :
    (fun _ => z) ∈ pairPolynomials M r := by
  have hz : z ∈ pairGrade M (totalDegree (0 : Fin r → ℕ)) := by
    simp [totalDegree, pairGrade_zero]
  simpa [monomial] using pairPolynomials_monomial M (0 : Fin r → ℕ) hz

open private degree_add monomial_add from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket

private theorem pairPolynomials_bracket {M : FilteredNilmanifold N k}
    {f g : (Fin r → ℝ) → N.Algebra × N.Algebra}
    (hf : f ∈ pairPolynomials M r) (hg : g ∈ pairPolynomials M r) :
    (fun x => ⁅f x, g x⁆) ∈ pairPolynomials M r := by
  obtain ⟨c, hc, hfc⟩ := hf
  obtain ⟨d, hd, hgd⟩ := hg
  have he : (fun x => ⁅f x, g x⁆) = ∑ i : MultiIndex r k, ∑ j : MultiIndex r k,
        (fun x => monomial (i.val + j.val) x • ⁅c i, d j⁆) := by
    funext x
    simp only [Finset.sum_apply]
    rw [← hfc x, ← hgd x, sum_lie]
    simp only [lie_sum, smul_lie, lie_smul, smul_smul, monomial_add,
      mul_comm (monomial _ _) (monomial _ _)]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply pairPolynomials_monomial
  rw [degree_add]
  exact pairGrade_bracket (hc i) (hd j)

private theorem pairPolynomials_bch {M : FilteredNilmanifold N k}
    (s : ℕ) {f g : (Fin r → ℝ) → N.Algebra × N.Algebra}
    (hf : f ∈ pairPolynomials M r) (hg : g ∈ pairPolynomials M r) :
    (fun x => BchPolynomialSpec.lawValue s (f x) (g x)) ∈ pairPolynomials M r := by
  let P := NilpotentBCH.truncatedPolynomial ℚ s
  change (fun x => P.eval (NilpotentBCH.inputMap (f x) (g x))) ∈ pairPolynomials M r
  have hw (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
      (fun x => w.eval (k := ℚ) (NilpotentBCH.inputMap (f x) (g x))) ∈ pairPolynomials M r := by
    induction w with
    | letter a =>
      exact (pairPolynomials M r).add_mem
        ((pairPolynomials M r).smul_mem (a 0 : ℝ) hf)
        ((pairPolynomials M r).smul_mem (a 1 : ℝ) hg)
    | bracket _ _ ha hb => exact pairPolynomials_bracket ha hb
  induction P with
  | nil =>
    convert (pairPolynomials M r).zero_mem
    simp [NilpotentBCH.Polynomial.eval]
  | cons a P ih =>
    exact (pairPolynomials M r).add_mem ((pairPolynomials M r).smul_mem (a.1 : ℝ) (hw a.2)) ih

private theorem product_cutoff (N : NilpotentLieGroup.{u,v}) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) :
    LieModule.lowerCentralSeries ℝ (N.Algebra × N.Algebra) (N.Algebra × N.Algebra) s = ⊥ := by
  let f := LieHom.fst ℝ N.Algebra N.Algebra
  let g := LieHom.snd ℝ N.Algebra N.Algebra
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  apply bot_unique
  intro z hz
  have lower (φ : (N.Algebra × N.Algebra) →ₗ⁅ℝ⁆ N.Algebra) : φ z = 0 := by
    have hz' : φ z ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s :=
      LieIdeal.map_lowerCentralSeries_le (f := φ) s (LieIdeal.mem_map (f := φ) hz)
    simpa [hs'] using hz'
  exact (LieSubmodule.mem_bot z).mpr (Prod.ext (lower f) (lower g))

private theorem pairBch_map {s : ℕ} (hs : N.lowerCentral (s + 1) = ⊥)
    (x y : N.Algebra × N.Algebra) :
    BchPolynomialSpec.lawValue s x y =
      (BchPolynomialSpec.lawValue s x.1 y.1, BchPolynomialSpec.lawValue s x.2 y.2) := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  apply Prod.ext
  · exact BchPolynomial.naturality s s (product_cutoff N s hs) hs'
      (LieHom.fst ℝ N.Algebra N.Algebra) x y
  · exact BchPolynomial.naturality s s (product_cutoff N s hs) hs'
      (LieHom.snd ℝ N.Algebra N.Algebra) x y

private theorem monomial_zero_away {a : Fin r → ℕ} (h : 0 < totalDegree a) :
    monomial a 0 = 0 := by
  classical
  have hex : ∃ i, a i ≠ 0 := by
    by_contra! hn
    simp [totalDegree, hn] at h
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

/-- A positive-order coefficient of the normalized pair is in the ordinary
relative-square layer, and the constant coefficient is zero. -/
theorem pairTrajectory_coefficients {M : FilteredNilmanifold N k}
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (h : Point r) (a γ : N.G)
    (hp : p.eval 0 = 1) (hh : p.eval (realPoint h) = a * γ)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ c : MultiIndex r k → N.Algebra × N.Algebra,
      (∀ j, c j ∈ pairLayer M (totalDegree j.val)) ∧
      ∀ x, (∑ j, monomial j.val x • c j) =
        (N.log (pairTrajectory p h a γ x).1, N.log (pairTrajectory p h a γ x).2) := by
  classical
  let z (x : Fin r → ℝ) := (p.logPolynomial (x + realPoint h), p.logPolynomial x)
  have hz : z ∈ pairPolynomials M r := by
    refine ⟨fun j => (translatedCoefficients h p.coefficient j, p.coefficient j),
      fun j => mem_pairGrade.mpr ⟨(layer_mem_iff (lieLayers_eq M _) _).mp (p.mem_layer j),
        (layer_mem_iff (lieLayers_eq M _) _).mp (translated_coefficient_sub p h j)⟩, fun x => ?_⟩
    apply Prod.ext
    · simpa only [z, AdaptedPolynomial.logPolynomial, Prod.fst_sum, Prod.smul_fst] using
        (translated_eval h p.coefficient x)
    · simp only [z, AdaptedPolynomial.logPolynomial, Prod.snd_sum, Prod.smul_snd]
  let A : N.Algebra × N.Algebra := (N.log a⁻¹, 0)
  let C : N.Algebra × N.Algebra := (N.log γ⁻¹, 0)
  obtain ⟨c, hc, he⟩ :=
    pairPolynomials_bch s (pairPolynomials_bch s (pairPolynomials_const M A) hz)
      (pairPolynomials_const M C)
  have he' (x : Fin r → ℝ) : (∑ j, monomial j.val x • c j) =
        (N.log (pairTrajectory p h a γ x).1, N.log (pairTrajectory p h a γ x).2) := by
    rw [he x]
    dsimp only
    rw [pairBch_map hs, pairBch_map hs]
    have hlog (X : N.Algebra) : N.log (N.exp X) = X := (LocalUniformity.Bch.diffeomorphism N).1 X
    have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
      simpa [NilpotentLieGroup.lowerCentral] using hs
    have hunit := (BchPolynomial.group s hs').2.1
    simp only [pairTrajectory, A, C, z, LocalUniformity.Bch.coordinateLaw N s hs,
      AdaptedPolynomial.eval, hlog, (hunit _).1, (hunit _).2]
  let j₀ : MultiIndex r k := ⟨0, by simp [totalDegree]⟩
  have hm (j : MultiIndex r k) (hj : j ≠ j₀) : 0 < totalDegree j.val := by
    by_contra! h
    apply hj
    apply Subtype.ext
    funext i
    have hi : j.val i ≤ totalDegree j.val :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (j.val i)) (Finset.mem_univ i)
    change j.val i = 0
    omega
  have hconst : c j₀ = 0 := by
    have hh' : a⁻¹ * p.eval (realPoint h) * γ⁻¹ = 1 := by rw [hh]; group
    have h₀ := he' 0
    rw [Finset.sum_eq_single j₀] at h₀
    · simpa [j₀, monomial, pairTrajectory, hh', hp, Prod.zero_eq_mk,
        show N.log 1 = 0 from (congrArg N.log (ExpDerivative.exponential N).1.1).symm.trans
          ((LocalUniformity.Bch.diffeomorphism N).1 0)] using h₀
    · intro j _ hj
      rw [monomial_zero_away (hm j hj), zero_smul]
    · simp
  refine ⟨c, fun j => ?_, he'⟩
  by_cases hj : j = j₀
  · subst j
    rw [hconst]
    exact (pairLieLayer M _).zero_mem
  · have hh := mem_pairGrade.mp (hc j)
    rwa [pairLayer, max_eq_right (hm j hj), ← lieLayers_eq M, ← lieLayers_eq M]

end PairPolynomial

section ProductGroup

open scoped Manifold ContDiff
open private realizeBchGroup exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- Realize the actual product group with the component Lie algebra
identification used by the differenced group. -/
theorem realizeProductGroup (N : NilpotentLieGroup.{u,v}) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ (P : NilpotentLieGroup.{u,v}) (e : P.G ≃* (N.G × N.G))
      (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra)),
      Continuous e ∧ Continuous e.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ x, e (P.exp x) = (N.exp (L x).1, N.exp (L x).2) := by
  let : NormedAddCommGroup N.Algebra := inferInstanceAs (NormedAddCommGroup N.Model)
  let : NormedSpace ℝ N.Algebra := inferInstanceAs (NormedSpace ℝ N.Model)
  let : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  obtain ⟨hleft, hright, hExp, hLog⟩ := LocalUniformity.Bch.diffeomorphism N
  let E : N.Algebra ≃ₜ N.G :=
    ⟨⟨N.exp, N.log, hleft, hright⟩, hExp.continuous, hLog.continuous⟩
  let F := E.prodCongr E
  have hF (z : N.Algebra × N.Algebra) : F z = (N.exp z.1, N.exp z.2) := rfl
  have hm (x y : N.Algebra × N.Algebra) :
      F (BchPolynomialSpec.lawValue s x y) = F x * F y := by
    rw [pairBch_map hs, hF, hF, hF]
    exact Prod.ext (BchPolynomial.exponential N s hs _ _) (BchPolynomial.exponential N s hs _ _)
  have hi (x : N.Algebra × N.Algebra) : F (-x) = (F x)⁻¹ :=
    Prod.ext (exp_neg N _) (exp_neg N _)
  have h0 : F 0 = 1 :=
    Prod.ext (ExpDerivative.exponential N).1.1 (ExpDerivative.exponential N).1.1
  have hr (x : N.Algebra × N.Algebra) (t r : ℝ) :
      F ((t + r) • x) = F (t • x) * F (r • x) :=
    Prod.ext ((ExpDerivative.oneParameter N x.1).2 t r) ((ExpDerivative.oneParameter N x.2).2 t r)
  exact realizeBchGroup (LinearEquiv.refl ℝ (N.Algebra × N.Algebra)) F s
    (product_cutoff N s hs) hm hi h0 hr

end ProductGroup

section RelativeFiltration

open InvPolySpec

theorem realizePairFiltration {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0) :
    ∃ X : FilteredLieGroup P k, ∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i := by
  let L₀ := LieLayers M
  let ι : P.Algebra →ₗ⁅ℝ⁆ (N.Algebra × N.Algebra) := (pairLieLayer M 0).incl.comp l.toLieHom
  let Layers (i : ℕ) := (pairLieLayer M i).comap ι
  have hmem (i : ℕ) (z : P.Algebra) : z ∈ Layers i ↔ (l z).val ∈ pairLayer M i := Iff.rfl
  have hm0 (z : P.Algebra) : (l z).val ∈ pairLayer M 0 := (l z).property
  have h01 : pairLayer M 0 = pairLayer M 1 := rfl
  have hZ (i : ℕ) (hi : k < i) {z : N.Algebra} (hz : z ∈ M.lieLayer i) : z = 0 := by
    have hz' := (layer_mem_iff (lieLayers_eq M i) z).mp hz
    rw [L₀.trivial i hi] at hz'
    exact (LieSubalgebra.mem_bot z).mp hz'
  let L : BchSpec.LieFiltration P k :=
    { layer := Layers
      layer_zero := top_unique fun z _ => (hmem _ _).mpr (hm0 z)
      layer_one := top_unique fun z _ => (hmem _ _).mpr (h01 ▸ hm0 z)
      decreasing := by
        intro i j hij z hz
        obtain ⟨hz₂, hzD⟩ := (hmem j z).mp hz
        exact (hmem i z).mpr ⟨M.decreasing (by omega) hz₂, M.decreasing (by omega) hzD⟩
      trivial := by
        intro i hi
        apply bot_unique
        intro z hz
        obtain ⟨hz₂, hzD⟩ := (hmem i z).mp hz
        have h₂ := hZ _ (by omega) hz₂
        have h₁ := (sub_eq_zero.mp (hZ _ (by omega) hzD)).trans h₂
        apply (LieSubalgebra.mem_bot z).mpr
        apply l.injective
        rw [map_zero]
        exact Subtype.ext (Prod.ext h₁ h₂)
      bracket_mem := by
        intro i j z w hz hw
        apply (hmem (i + j) _).mpr
        change ι ⁅z, w⁆ ∈ pairLayer M (i + j)
        rw [LieHom.map_lie]
        exact pairLayer_bracket M i j ((hmem i z).mp hz) ((hmem j w).mp hw) }
  obtain ⟨X, hX⟩ := LocalUniformity.Bch.exponentiateFiltration P k L
  refine ⟨X, fun i z => ?_⟩
  rw [(hX i).2]
  exact hmem i z

theorem lift_pairTrajectory {N P : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (X : FilteredLieGroup P k)
    (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0) (U : Subgroup (N.G × N.G)) (f : P.G ≃* U)
    (hX : ∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i)
    (hf : ∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2))
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (h : Point r) (a γ : N.G)
    (hp : p.eval 0 = 1) (hh : p.eval (realPoint h) = a * γ)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ g : AdaptedPolynomial X r, g.eval 0 = 1 ∧
      ∀ x, (f (g.eval x)).val = pairTrajectory p h a γ x := by
  classical
  obtain ⟨c, hc, hval⟩ := pairTrajectory_coefficients p h a γ hp hh s hs
  have hS (j : MultiIndex r k) : c j ∈ pairLieLayer M 0 := by
    obtain ⟨h₂, h₁⟩ := hc j
    exact ⟨M.decreasing (by omega : max 1 0 ≤ max 1 (totalDegree j.val)) h₂,
      M.decreasing (by omega : max 1 0 + 1 ≤ max 1 (totalDegree j.val) + 1) h₁⟩
  let g : AdaptedPolynomial X r :=
    ⟨fun j => l.symm ⟨c j, hS j⟩, fun j => (hX _ _).mpr (by simpa using hc j)⟩
  let e : P.Algebra →ₗ[ℝ] N.Algebra × N.Algebra :=
    (pairLieLayer M 0).toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap
  have hl (x : Fin r → ℝ) : (l (g.logPolynomial x)).val =
      (N.log (pairTrajectory p h a γ x).1, N.log (pairTrajectory p h a γ x).2) := by
    change e (∑ j, monomial j.val x • l.symm ⟨c j, hS j⟩) = _
    simp only [map_sum, map_smul]
    simpa [e] using hval x
  have hg (x : Fin r → ℝ) : (f (g.eval x)).val = pairTrajectory p h a γ x := by
    unfold AdaptedPolynomial.eval
    rw [hf, hl, (LocalUniformity.Bch.diffeomorphism N).2.1,
      (LocalUniformity.Bch.diffeomorphism N).2.1]
  refine ⟨g, ?_, hg⟩
  apply f.injective
  apply Subtype.ext
  rw [hg, map_one]
  have hh' : a⁻¹ * p.eval (realPoint h) * γ⁻¹ = 1 := by rw [hh]; group
  simp [pairTrajectory, hp, hh']


theorem realizeRelativeSquare {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ (U : Subgroup (N.G × N.G)) (P : NilpotentLieGroup.{u,v}) (X : FilteredLieGroup P k)
      (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      (∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2)) ∧
      ∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i := by
  obtain ⟨D, e, L, he, hes, hd, heL⟩ := realizeProductGroup N s hs
  let S := pairLieLayer M 0
  let T := S.comap L.toLieHom
  have hT : T.map L.toLieHom = S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨L.symm z, by change L (L.symm z) ∈ S; simpa, L.apply_symm_apply z⟩
  let LE := L.ofSubalgebras T S hT
  obtain ⟨V, hV, _, _⟩ := LocalUniformity.Bch.subalgebra D T
  obtain ⟨P, g, K, hg, hgs, hps, hExp⟩ :=
    GridsInducedCoordinates.realizeExponentialSubgroup hd T V hV
  let U := V.map e.toMonoidHom
  let E : V ≃* U := V.equivMapOfInjective e.toMonoidHom e.injective
  have hE (z : V) : (E z).val = e z.val := Subgroup.coe_equivMapOfInjective_apply _ _ _ z
  have hEc : Continuous E :=
    (he.comp continuous_subtype_val).subtype_mk _
  have hEs : Continuous E.symm := by
    have hl (z : U) : (E.symm z).val = e.symm z.val := by
      apply e.injective
      rw [e.apply_symm_apply, ← hE, E.apply_symm_apply]
    have heq : (fun z : U => (E.symm z).val) = fun z : U => e.symm z.val := funext hl
    apply continuous_induced_rng.mpr
    change Continuous (fun z : U => (E.symm z).val)
    rw [heq]
    exact hes.comp continuous_subtype_val
  let f := g.trans E
  let l := K.trans LE
  obtain ⟨X, hX⟩ := realizePairFiltration M l
  refine ⟨U, P, X, f, l, hEc.comp hg, hgs.comp hEs, hps, fun z => ?_, hX⟩
  change (E (g (P.exp z))).val = (N.exp (l z).val.1, N.exp (l z).val.2)
  rw [hE, hExp, heL]
  rfl

end RelativeFiltration

section ProductGrids

open GridsSpec

def pairLattice {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) {U : Subgroup (N.G × N.G)} (f : P.G ≃* U) :
    Subgroup P.G := ((productLattice M).subgroupOf U).comap f.toMonoidHom

theorem pairLattice_map {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) {U : Subgroup (N.G × N.G)} (f : P.G ≃* U) :
    (pairLattice M f).map f.toMonoidHom = (productLattice M).subgroupOf U :=
  Subgroup.map_comap_eq_self_of_surjective f.surjective _

/-- Both spacings are preserved in the diagonal and difference coordinates.
The coordinate equations allow any ordering of the two families. -/
theorem pairLogarithmicGrids {N P : NilpotentLieGroup.{u,v}} {k d e inner outer : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (b : Module.Basis (Fin e) ℝ P.Algebra)
    {U : Subgroup (N.G × N.G)} (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0)
    (he : ∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2))
    (hgrid : HasLogarithmicGrids B.basis M.lattice outer inner)
    (D : Fin d ↪ Fin e) (O : Fin e → Option (Fin d))
    (hcoeff : ∀ (z : P.Algebra) (j : Fin d),
      B.basis.repr (l z).val.2 j = b.repr z (D j) ∧
      B.basis.repr (l z).val.1 j = b.repr z (D j) +
        ∑ i : Fin e, if O i = some j then b.repr z i else 0)
    (hinv : ∀ (z : P.Algebra) (i : Fin e),
      b.repr z i = match O i with
      | none => ∑ j : Fin d, if D j = i then B.basis.repr (l z).val.2 j else 0
      | some j => B.basis.repr (l z).val.1 j - B.basis.repr (l z).val.2 j) :
    HasLogarithmicGrids b (pairLattice M f) outer inner := by
  classical
  have hf {Q : NilpotentLieGroup.{u,v}} {r : ℕ} (c : Module.Basis (Fin r) ℝ Q.Algebra)
      (x : Fin r → ℝ) : c.equivFun.symm x = ChartSpec.fromCoords c x :=
    c.equivFun_symm_apply x
  refine ⟨hgrid.1, hgrid.2.1, ?_, ?_⟩
  · intro z
    rw [← hf]
    let x := b.equivFun.symm (fun i => (inner : ℝ) * (z i : ℝ))
    have hx (i : Fin e) : b.repr x i = (inner : ℝ) * (z i : ℝ) := by
      change b.equivFun x i = _
      rw [b.equivFun.apply_symm_apply]
    change (f (P.exp x)).val ∈ productLattice M
    rw [he, productLattice, Subgroup.mem_prod]
    constructor
    · convert hgrid.2.2.1 (fun j => z (D j) + ∑ i : Fin e, if O i = some j then z i else 0) using 2
      rw [← hf]
      apply B.basis.equivFun.injective
      ext j
      rw [B.basis.equivFun.apply_symm_apply]
      change B.basis.repr (l x).val.1 j = _
      rw [(hcoeff x j).2, hx]
      push_cast
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : O i = some j <;> simp [hi, hx]
    · convert hgrid.2.2.1 (fun j => z (D j)) using 2
      rw [← hf]
      apply B.basis.equivFun.injective
      ext j
      rw [B.basis.equivFun.apply_symm_apply]
      exact (hcoeff x j).1.trans (hx (D j))
  · intro g hg
    let z := P.log g
    have hgz : P.exp z = g := (LocalUniformity.Bch.diffeomorphism P).2.1 g
    have hmem : (f (P.exp z)).val ∈ productLattice M := by
      rw [hgz]
      exact hg
    rw [he, productLattice, Subgroup.mem_prod] at hmem
    obtain ⟨a, ha⟩ := hgrid.2.2.2 _ hmem.1
    obtain ⟨b₀, hb⟩ := hgrid.2.2.2 _ hmem.2
    have ha' (j : Fin d) : B.basis.repr (l z).val.1 j = (a j : ℝ) / outer :=
      ((congrArg (fun w => B.basis.repr w j) ((LocalUniformity.Bch.diffeomorphism N).1 _)).symm).trans (ha j)
    have hb' (j : Fin d) : B.basis.repr (l z).val.2 j = (b₀ j : ℝ) / outer :=
      ((congrArg (fun w => B.basis.repr w j) ((LocalUniformity.Bch.diffeomorphism N).1 _)).symm).trans (hb j)
    refine ⟨fun i => match O i with
      | none => ∑ j : Fin d, if D j = i then b₀ j else 0
      | some j => a j - b₀ j, fun i => ?_⟩
    change b.repr z i = _
    rw [hinv z i]
    cases hi : O i with
    | none =>
      simp only [hi, hb', Int.cast_sum]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : D j = i <;> simp [hj]
    | some j =>
      simp only [hi]
      rw [ha', hb', Int.cast_sub, sub_div]

end ProductGrids

theorem class_le_degree_of_frequency {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (hs : 0 < s)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (hη : η ≠ 0) :
    s ≤ k := by
  by_contra! h
  have hz (z : (N.lowerCentral s).toSubmodule) : z = 0 := by
    have hw := central_mem_filtration M hs z.property
    rw [← lieLayers_eq M s, (LieLayers M).trivial s h] at hw
    exact Subtype.ext ((LieSubalgebra.mem_bot _).mp hw)
  exact hη (LinearMap.ext fun z => by rw [hz z]; simp)

/-- Uniform reduction in the original lattice, including the fractional
coordinates needed for the normalized pair. -/
theorem controlledPairRepresentative :
    ∀ k C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d s r : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → ControlledCount A C d → s ≤ k →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r), p.eval 0 = 1 →
      ∀ h : Point r, ∃ a γ : N.G,
        a ∈ HaarBoxSpec.unitRegion (orderedExponential fun j => B.basis j) ∧
        γ ∈ M.lattice ∧ p.eval (realPoint h) = a * γ ∧ ‖ChartSpec.logCoords B.basis a‖ ≤ Q A D ∧
        ∀ j (hj : j ≤ d), M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra) →
          ∀ i, firstLayerCoords B hj (N.log a) i =
            Int.fract (firstLayerCoords B hj (linearPartAt p h) i) := by
  classical
  intro k C
  have hob (s : Fin (k + 1)) :=
    boundedRepresentative Grids.fundamentalBox.{u,v} s.val k
  choose T hT using hob
  have huniform (s : Fin (k + 1)) := Grids.budget.2.2 (T s) C C
  choose D hD using huniform
  let D' := Finset.univ.sup D
  refine ⟨D', ?_⟩
  intro A N d s r M B hA hd hs hcut hB p hp h
  let j : Fin (k + 1) := ⟨s, by omega⟩
  let M₀ := ⌊Q A C⌋₊
  have hQ : 1 ≤ Q A C := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hM : 1 ≤ M₀ := (Nat.le_floor_iff (by positivity : 0 ≤ Q A C)).mpr (by simpa using hQ)
  have hMQ : (M₀ : ℝ) ≤ Q A C := Nat.floor_le (by positivity)
  have hB' : ChartSpec.RationalBasis B.basis M₀ := by
    intro x y z
    obtain ⟨a, ha, hb⟩ := hB x y z
    refine ⟨a, ha, ?_⟩
    exact_mod_cast (Nat.le_floor_iff (by positivity : 0 ≤ Q A C)).mpr hb
  obtain ⟨a, γ, ha, hγ, hg, hbound⟩ :=
    hT j N d M₀ M B hcut hM hB' (p.eval (realPoint h))
  refine ⟨a, γ, ha, hγ, hg, hbound.trans ?_, fun i hi ht j =>
    firstLayer_fractionalPart B hi ht hcut p hp h a γ ha hγ hg j⟩
  exact (hD j A d M₀ hA hM hd hMQ).trans
    (InvSize.boundsMonotone A _ _ hA (Finset.le_sup (f := D) (Finset.mem_univ j))).2


section CoordinatePair

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

abbrev PairCoordinateIndex (d t : ℕ) := Fin d ⊕ {j : Fin d // t ≤ j.val}

def pairCoordinateEquiv {N : NilpotentLieGroup.{u,v}} {k d t : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) t : Set N.Algebra)) :
    pairLieLayer M 0 ≃ₗ[ℝ] (PairCoordinateIndex d t → ℝ) := by
  classical
  let b := B.basis.equivFun
  let C (x : PairCoordinateIndex d t → ℝ) : Fin d → ℝ :=
    fun j => if h : t ≤ j.val then x (Sum.inr ⟨j, h⟩) else 0
  let F (x : PairCoordinateIndex d t → ℝ) : pairLieLayer M 0 := by
    let y := b.symm (fun j => x (Sum.inl j))
    let z := b.symm (C x)
    refine ⟨(z + y, y), ?_⟩
    change y ∈ M.lieLayer 1 ∧ z + y - y ∈ M.lieLayer 2
    refine ⟨?_, ?_⟩
    · change N.exp y ∈ M.layer 1
      rw [M.layer_one]
      trivial
    · rw [add_sub_cancel_right, ht]
      apply (mem_tail_iff_coords B.basis t z).mpr
      intro j hj
      change b (b.symm (C x)) j = _
      rw [b.apply_symm_apply]
      simp [C, show ¬ t ≤ j.val by omega]
  let G (z : pairLieLayer M 0) : PairCoordinateIndex d t → ℝ :=
    Sum.elim (b z.val.2) (fun j => b (z.val.1 - z.val.2) j.val)
  refine
    { toFun := G
      invFun := F
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro z w
    funext j
    cases j with
    | inl j =>
      change b (z.val.2 + w.val.2) j = _
      rw [map_add]
      rfl
    | inr j =>
      change b ((z.val.1 + w.val.1) - (z.val.2 + w.val.2)) j.val = _
      rw [add_sub_add_comm, map_add]
      rfl
  · intro t z
    funext j
    cases j with
    | inl j =>
      change b (t • z.val.2) j = _
      rw [map_smul]
      rfl
    | inr j =>
      change b (t • z.val.1 - t • z.val.2) j.val = _
      rw [← smul_sub, map_smul]
      rfl

  · intro z
    have he : C (G z) = b (z.val.1 - z.val.2) := by
      ext j
      by_cases hj : t ≤ j.val
      · simp [C, G, hj]
      · have hz : z.val.1 - z.val.2 ∈ M.lieLayer 2 := z.property.2
        rw [ht] at hz
        exact (dite_eq_right hj).trans ((mem_tail_iff_coords B.basis t _).mp hz j (by omega)).symm
    apply Subtype.ext
    change (b.symm (C (G z)) + b.symm (b z.val.2), b.symm (b z.val.2)) = z.val
    rw [he, b.symm_apply_apply, b.symm_apply_apply]
    exact Prod.ext (sub_add_cancel _ _) rfl
  · intro v
    funext j
    cases j with
    | inl j =>
      change b (b.symm (fun j => v (Sum.inl j))) j = _
      rw [b.apply_symm_apply]
    | inr j =>
      change b (b.symm (C v) + b.symm (fun j => v (Sum.inl j)) -
        b.symm (fun j => v (Sum.inl j))) j.val = _
      rw [add_sub_cancel_right, b.apply_symm_apply]
      simp [C, j.property]

private theorem pairCoordinateEquiv_left {N : NilpotentLieGroup.{u,v}} {k d t : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) t : Set N.Algebra))
    (z : pairLieLayer M 0) (j : Fin d) :
    pairCoordinateEquiv B ht z (Sum.inl j) = B.basis.repr z.val.2 j := rfl

private theorem pairCoordinateEquiv_right {N : NilpotentLieGroup.{u,v}} {k d t : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) t : Set N.Algebra))
    (z : pairLieLayer M 0) (j : {j : Fin d // t ≤ j.val}) :
    pairCoordinateEquiv B ht z (Sum.inr j) =
      B.basis.repr (z.val.1 - z.val.2) j.val := rfl

/-- Exact reference coordinates of the relative square, with arbitrary
index order so the ordering may be chosen to refine its filtration. -/
theorem pairGridCoordinates {N P : NilpotentLieGroup.{u,v}} {k d e t : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) t : Set N.Algebra))
    (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0) (I : PairCoordinateIndex d t ≃ Fin e) :
    ∃ (b : Module.Basis (Fin e) ℝ P.Algebra) (D : Fin d ↪ Fin e) (O : Fin e → Option (Fin d)),
      (∀ (z : P.Algebra) (j : Fin d),
        B.basis.repr (l z).val.2 j = b.repr z (D j) ∧
        B.basis.repr (l z).val.1 j = b.repr z (D j) +
          ∑ i : Fin e, if O i = some j then b.repr z i else 0) ∧
      (∀ (z : P.Algebra) (i : Fin e),
        b.repr z i = match O i with
        | none => ∑ j : Fin d, if D j = i then B.basis.repr (l z).val.2 j else 0
        | some j => B.basis.repr (l z).val.1 j - B.basis.repr (l z).val.2 j) ∧
      ∀ z i, b.repr z i = pairCoordinateEquiv B ht (l z) (I.symm i) := by
  classical
  let E := l.toLinearEquiv.trans ((pairCoordinateEquiv B ht).trans (LinearEquiv.funCongrLeft ℝ ℝ I.symm))
  let b := Module.Basis.ofEquivFun E
  let D : Fin d ↪ Fin e := ⟨fun j => I (.inl j), fun _ _ h => Sum.inl.inj (I.injective h)⟩
  let O (i : Fin e) : Option (Fin d) := (I.symm i).elim (fun _ => none) (fun j => some j.val)
  have hb (z : P.Algebra) (i : Fin e) :
      b.repr z i = pairCoordinateEquiv B ht (l z) (I.symm i) := by
    change b.equivFun z i = _
    rw [Module.Basis.equivFun_ofEquivFun]
    rfl
  have hD (z : P.Algebra) (j : Fin d) : b.repr z (D j) = B.basis.repr (l z).val.2 j := by
    rw [hb, show I.symm (D j) = Sum.inl j from I.symm_apply_apply _, pairCoordinateEquiv_left]
  have hO (j : {j : Fin d // t ≤ j.val}) : O (I (.inr j)) = some j.val := by
    simp [O]
  refine ⟨b, D, O, ?_, ?_, hb⟩
  · intro z j
    refine ⟨(hD z j).symm, ?_⟩
    rw [hD]
    by_cases hj : t ≤ j.val
    · let j' : {j : Fin d // t ≤ j.val} := ⟨j, hj⟩
      rw [Finset.sum_eq_single (I (.inr j')), hO, ite_eq_left rfl, hb, I.symm_apply_apply,
        pairCoordinateEquiv_right, map_sub, Finsupp.sub_apply, add_sub_cancel]
      · intro i _ hne
        have hout : O i ≠ some j := by
          intro hi
          cases h : I.symm i with
          | inl a => simp [O, h] at hi
          | inr a =>
            exact hne (I.symm.injective (h.trans (by
              rw [I.symm_apply_apply]
              exact congrArg Sum.inr (Subtype.ext (Option.some.inj (by simpa [O, h] using hi))))))
        rw [ite_eq_right hout]
      · simp
    · have hout (i : Fin e) : O i ≠ some j := by
        intro h
        cases hi : I.symm i with
        | inl a => simp [O, hi] at h
        | inr a => exact hj ((Option.some.inj (by simpa [O, hi] using h)) ▸ a.property)
      simp only [hout, ite_false, Finset.sum_const_zero, add_zero]
      have hz : (l z).val.1 - (l z).val.2 ∈ M.lieLayer 2 := (l z).property.2
      rw [ht] at hz
      have hzero := (mem_tail_iff_coords B.basis t _).mp hz j (by omega)
      rw [map_sub, Finsupp.sub_apply] at hzero
      exact sub_eq_zero.mp hzero
  · intro z i
    rw [hb]
    cases hi : I.symm i with
    | inl j =>
      have he : i = D j := I.symm.injective (hi.trans (I.symm_apply_apply _).symm)
      have hnone : O i = none := by simp only [O, hi, Sum.elim_inl]
      rw [hnone, pairCoordinateEquiv_left]
      change _ = ∑ v : Fin d, if D v = i then B.basis.repr (l z).val.2 v else 0
      rw [Finset.sum_eq_single j, ite_eq_left he.symm]
      · intro v _ hv
        have hnon : D v ≠ i := fun h => hv (D.injective (h.trans he))
        rw [ite_eq_right hnon]
      · simp
    | inr j =>
      have hsome : O i = some j.val := by simp only [O, hi, Sum.elim_inr]
      rw [hsome, pairCoordinateEquiv_right, map_sub, Finsupp.sub_apply]

end CoordinatePair

section FlagFromWeights

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem monotone_nat_cut {e : ℕ} (w : Fin e → ℕ) (hw : Monotone w) (i : ℕ) :
    ∃ j ≤ e, ∀ v : Fin e, i ≤ w v ↔ j ≤ v.val := by
  classical
  let S := Finset.univ.filter (fun u : Fin e => i ≤ w u)
  by_cases h : S.Nonempty
  · let a := S.min' h
    have ha : a ∈ S := Finset.min'_mem _ _
    refine ⟨a.val, a.isLt.le, fun v => ?_⟩
    constructor
    · intro hv
      exact Finset.min'_le S v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    · intro hv
      exact (Finset.mem_filter.mp ha).2.trans (hw hv)
  · refine ⟨e, le_rfl, fun v => ⟨fun hv => ?_, fun hv => False.elim (v.isLt.not_ge hv)⟩⟩
    exact False.elim (h ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)

/-- An increasingly ordered basis of filtration weights supplies the strong
ideal-tail flag used by the reduction of logarithmic grids. -/
theorem adaptedFlag_of_weights {N : NilpotentLieGroup.{u,v}} {k e : ℕ}
    (X : FilteredLieGroup N k) (b : Module.Basis (Fin e) ℝ N.Algebra)
    (w : Fin e → ℕ) (hw : Monotone w)
    (hcoeff : ∀ i z, z ∈ X.lieLayer i ↔ ∀ j, w j < i → b.repr z j = 0) :
    GridsSpec.IsAdaptedFlag X b := by
  obtain ⟨L, hL⟩ := LocalUniformity.Bch.logarithmFiltration N k X
  constructor
  · intro t x y hy
    have htail := (mem_tail_iff_coords b t y).mp hy
    apply (mem_tail_iff_coords b (t + 1) _).mpr
    intro j hj
    by_cases ht : t < e
    · let t' : Fin e := ⟨t, ht⟩
      have hy' : y ∈ X.lieLayer (w t') :=
        (hcoeff _ _).mpr (fun i hi => htail i (lt_of_not_ge (fun hh => hi.not_ge (hw hh))))
      have hxy : ⁅x, y⁆ ∈ X.lieLayer (w t' + 1) := by
        have hyL : y ∈ L.layer (w t') :=
          (congrArg (fun S : Set N.Algebra => y ∈ S) (hL _).1).mpr hy'
        have hxL : x ∈ L.layer 1 := by rw [L.layer_one]; trivial
        have hm := L.bracket_mem 1 (w t') hxL hyL
        rw [Nat.add_comm 1] at hm
        exact (congrArg (fun S : Set N.Algebra => ⁅x, y⁆ ∈ S) (hL _).1).mp hm
      have hj' : j ≤ t' := by change j.val ≤ t; omega
      exact (hcoeff _ _).mp hxy j (Nat.lt_succ_of_le (hw hj'))
    · have hy' : y = 0 := by
        apply b.equivFun.injective
        ext i
        change b.repr y i = b.repr 0 i
        rw [map_zero, Finsupp.zero_apply]
        exact htail i (by have := i.isLt; omega)
      simp [hy']
  · intro i
    obtain ⟨j, hj, hcut⟩ := monotone_nat_cut w hw i
    refine ⟨j, hj, ?_⟩
    ext z
    change z ∈ X.lieLayer i ↔ z ∈ basisTail (fun l => b l) j
    rw [hcoeff, mem_tail_iff_coords]
    exact ⟨fun hz v hv => hz v ((not_le.mp fun h => hv.not_ge ((hcut v).mp h))),
      fun hz v hv => hz v ((not_le.mp fun h => hv.not_ge ((hcut v).mpr h)))⟩

end FlagFromWeights

section PairCoordinateSupport

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

/-- Every pair layer is a coordinate subspace in the diagonal and
off-diagonal reference coordinates. -/
theorem pairLayer_coordinateSupport {N : NilpotentLieGroup.{u,v}} {k d t : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (ht : M.lieLayer 2 = (basisTail (fun i => B.basis i) t : Set N.Algebra))
    (i m n : ℕ)
    (hm : M.lieLayer (max 1 i) = (basisTail (fun i => B.basis i) m : Set N.Algebra))
    (hn : M.lieLayer (max 1 i + 1) = (basisTail (fun i => B.basis i) n : Set N.Algebra))
    (z : pairLieLayer M 0) :
    z.val ∈ pairLayer M i ↔
      (∀ j : Fin d, j.val < m → pairCoordinateEquiv B ht z (.inl j) = 0) ∧
      (∀ j : {j : Fin d // t ≤ j.val}, j.val.val < n →
        pairCoordinateEquiv B ht z (.inr j) = 0) := by
  have hz : z.val.1 - z.val.2 ∈ M.lieLayer 2 := z.property.2
  rw [ht] at hz
  simp only [pairCoordinateEquiv_left, pairCoordinateEquiv_right]
  change (z.val.2 ∈ M.lieLayer (max 1 i) ∧ z.val.1 - z.val.2 ∈ M.lieLayer (max 1 i + 1)) ↔ _
  rw [hm, hn]
  simp only [SetLike.mem_coe, mem_tail_iff_coords]
  refine and_congr_right (fun _ => ⟨fun h j hj => h j.val hj, fun h j hj => ?_⟩)
  by_cases h' : t ≤ j.val
  · exact h ⟨j, h'⟩ hj
  · exact (mem_tail_iff_coords B.basis t _).mp hz j (by omega)

end PairCoordinateSupport

section ReferenceBasis

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

variable {N P : NilpotentLieGroup.{u,v}} {k d t e : ℕ}
  {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
  (ht : M.lieLayer 2 = (basisTail (fun j => B.basis j) t : Set N.Algebra))

private def pairVector (j : PairCoordinateIndex d t) : pairLieLayer M 0 := by
  have hzero : (0 : N.Algebra) ∈ M.lieLayer 2 := by rw [ht]; exact Submodule.zero_mem _
  have hone (x : N.Algebra) : x ∈ M.lieLayer 1 := by
    change N.exp x ∈ M.layer 1
    rw [M.layer_one]
    trivial
  rcases j with j | j
  · exact ⟨(B.basis j, B.basis j), hone _, by simpa using hzero⟩
  · refine ⟨(B.basis j.val, 0), hone _, ?_⟩
    change B.basis j.val - 0 ∈ M.lieLayer 2
    rw [sub_zero, ht]
    exact Submodule.subset_span ⟨j.val, j.property, rfl⟩

private theorem pairVector_coords (j : PairCoordinateIndex d t) :
    pairCoordinateEquiv B ht (pairVector B ht j) = Pi.single j 1 := by
  classical
  funext i
  rcases j with j | j <;> rcases i with i | i
  · rw [pairCoordinateEquiv_left]
    simp [pairVector, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  · rw [pairCoordinateEquiv_right]
    simp [pairVector]
  · rw [pairCoordinateEquiv_left]
    simp [pairVector]
  · rw [pairCoordinateEquiv_right]
    simp [pairVector, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm,
      Subtype.ext_iff]

private theorem sorted_index {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    ∃ I : ι ≃ Fin (Fintype.card ι), Monotone (w ∘ I.symm) := by
  classical
  let f (i : ι) : ℕ ×ₗ Fin (Fintype.card ι) := toLex (w i, Fintype.equivFin ι i)
  let : LinearOrder ι := LinearOrder.lift' f fun i j h =>
    (Fintype.equivFin ι).injective (congrArg (fun x => (ofLex x).2) h)
  let E := monoEquivOfFin ι rfl
  refine ⟨E.toEquiv.symm, fun _ _ hij => ?_⟩
  exact (Prod.Lex.le_iff'.mp (show f (E _) ≤ f (E _) from E.monotone hij)).1

private theorem pair_weights :
    ∃ w : PairCoordinateIndex d t → ℕ, ∀ i j,
      (pairVector B ht j).val ∈ pairLayer M i ↔ i ≤ w j := by
  classical
  let K (j : PairCoordinateIndex d t) :=
    Finset.univ.filter (fun i : Fin (k + 1) => (pairVector B ht j).val ∈ pairLayer M i.val)
  let w (j : PairCoordinateIndex d t) := (K j).sup Fin.val
  have hmono (i i' : ℕ) (hii : i ≤ i') : pairLayer M i' ⊆ pairLayer M i :=
    fun _ hz => ⟨M.decreasing (by omega) hz.1, M.decreasing (by omega) hz.2⟩
  refine ⟨w, fun i j => ⟨?_, ?_⟩⟩
  · intro H
    have hik : i ≤ k := by
      by_contra! hh
      have hz (n : ℕ) (hn : k < n) (v : N.Algebra) (hv : v ∈ M.lieLayer n) : v = 0 := by
        have hv' := (layer_mem_iff (lieLayers_eq M n) v).mp hv
        rw [(LieLayers M).trivial n hn] at hv'
        exact (LieSubalgebra.mem_bot _).mp hv'
      have h₂ := hz _ (by omega) _ H.1
      have h₁ := (sub_eq_zero.mp (hz _ (by omega) _ H.2)).trans h₂
      have hv : pairVector B ht j = 0 := Subtype.ext (Prod.ext h₁ h₂)
      have heq := congrFun (pairVector_coords B ht j) j
      simp [hv] at heq
    let u : Fin (k + 1) := ⟨i, by omega⟩
    have hu : u ∈ K j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H⟩
    exact Finset.le_sup (f := Fin.val) hu
  · intro H
    by_cases hi : i = 0
    · subst i
      exact (pairVector B ht j).property
    · obtain ⟨u, hu, hiu⟩ := (Finset.le_sup_iff (α := ℕ) (show 0 < i by omega)).mp H
      exact hmono i u.val hiu (Finset.mem_filter.mp hu).2

private theorem reference_flag (X : FilteredLieGroup P k)
    (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0)
    (hX : ∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i)
    (I : PairCoordinateIndex d t ≃ Fin e) (w : PairCoordinateIndex d t → ℕ)
    (hw : Monotone (w ∘ I.symm))
    (hweight : ∀ i j, (pairVector B ht j).val ∈ pairLayer M i ↔ i ≤ w j)
    (b : Module.Basis (Fin e) ℝ P.Algebra)
    (hb : ∀ z i, b.repr z i = pairCoordinateEquiv B ht (l z) (I.symm i)) :
    GridsSpec.IsAdaptedFlag X b := by
  apply adaptedFlag_of_weights X b (w ∘ I.symm) hw
  intro i z
  obtain ⟨m, _, hm⟩ := B.adapted_tail (max 1 i)
  obtain ⟨n, _, hn⟩ := B.adapted_tail (max 1 i + 1)
  have hs (y : pairLieLayer M 0) := pairLayer_coordinateSupport B ht i m n hm hn y
  let allowed (j : PairCoordinateIndex d t) : Prop :=
    j.elim (fun v => m ≤ v.val) (fun v => n ≤ v.val.val)
  have hs' (y : pairLieLayer M 0) :
      y.val ∈ pairLayer M i ↔ ∀ j, ¬ allowed j → pairCoordinateEquiv B ht y j = 0 := by
    rw [hs]
    constructor
    · rintro ⟨h₁, h₂⟩ (j | j) hj
      · exact h₁ j (lt_of_not_ge hj)
      · exact h₂ j (lt_of_not_ge hj)
    · intro H
      exact ⟨fun j hj => H (.inl j) (not_le.mpr hj), fun j hj => H (.inr j) (not_le.mpr hj)⟩
  have ha (j : PairCoordinateIndex d t) : i ≤ w j ↔ allowed j := by
    rw [← hweight, hs', pairVector_coords]
    classical
    constructor
    · intro H
      by_contra huv
      simpa using H j huv
    · intro H j' hj'
      apply Pi.single_eq_of_ne
      intro h
      subst j'
      exact hj' H
  rw [hX, hs']
  constructor
  · intro H j hj
    rw [hb]
    exact H _ (fun h => hj.not_ge ((ha _).mpr h))
  · intro H j hj
    simpa [hb, I.symm_apply_apply] using H (I j) (show w (I.symm (I j)) < i by
      rw [I.symm_apply_apply]
      exact lt_of_not_ge (fun h => hj ((ha j).mp h)))

private theorem reference_images (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0)
    (I : PairCoordinateIndex d t ≃ Fin e) (b : Module.Basis (Fin e) ℝ P.Algebra)
    (hb : ∀ z i, b.repr z i = pairCoordinateEquiv B ht (l z) (I.symm i)) (j : Fin e) :
    l (b j) = pairVector B ht (I.symm j) := by
  classical
  apply (pairCoordinateEquiv B ht).injective
  rw [pairVector_coords]
  funext i
  rw [← show I.symm (I i) = i from I.symm_apply_apply i, ← hb]
  have h : j = I i ↔ i = I.symm j := by
    rw [I.eq_symm_apply]
    exact eq_comm
  simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, h]

private theorem reference_rational (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0)
    (I : PairCoordinateIndex d t ≃ Fin e) (b : Module.Basis (Fin e) ℝ P.Algebra)
    (hb : ∀ z i, b.repr z i = pairCoordinateEquiv B ht (l z) (I.symm i))
    (H : ℕ) (hH : 1 ≤ H) (hB : ChartSpec.RationalBasis B.basis H) :
    ChartSpec.RationalBasis b H := by
  intro i j a
  have hz : RationalEntryHeightAtMost 0 (H : ℝ) := ⟨0, by norm_num, by
    exact_mod_cast hH⟩
  rw [hb, LieEquiv.map_lie, reference_images B ht l I b hb, reference_images B ht l I b hb]
  cases hI : I.symm i with
  | inl i => cases hJ : I.symm j with
    | inl j => cases hA : I.symm a with
      | inl a => simpa [pairCoordinateEquiv_left, pairVector] using hB i j a
      | inr a => simpa [pairCoordinateEquiv_right, pairVector] using hz
    | inr j => cases hA : I.symm a with
      | inl a => simpa [pairCoordinateEquiv_left, pairVector] using hz
      | inr a => simpa [pairCoordinateEquiv_right, pairVector] using hB i j.val a.val
  | inr i => cases hJ : I.symm j with
    | inl j => cases hA : I.symm a with
      | inl a => simpa [pairCoordinateEquiv_left, pairVector] using hz
      | inr a => simpa [pairCoordinateEquiv_right, pairVector] using hB i.val j a.val
    | inr j => cases hA : I.symm a with
      | inl a => simpa [pairCoordinateEquiv_left, pairVector] using hz
      | inr a => simpa [pairCoordinateEquiv_right, pairVector] using hB i.val j.val a.val

end ReferenceBasis

section ChangeOfBasis

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private height_zero_or_one entryHeight_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem entry_add_sub {H : ℕ} {x y : ℝ}
    (hx : RationalEntryHeightAtMost x H) (hy : RationalEntryHeightAtMost y H) :
    RationalEntryHeightAtMost (x + y) ((2 * H ^ 2 : ℕ) : ℝ) ∧
    RationalEntryHeightAtMost (x - y) ((2 * H ^ 2 : ℕ) : ℝ) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  have h := Nat.mul_le_mul (show rationalHeight a ≤ H by exact_mod_cast ha)
    (show rationalHeight b ≤ H by exact_mod_cast hb)
  have ha' := (RationalOps.arithmetic a b).2.1.trans (Nat.mul_le_mul_left 2 h)
  have hb' := (RationalOps.arithmetic a b).2.2.1.trans (Nat.mul_le_mul_left 2 h)
  refine ⟨⟨a + b, by push_cast; rfl, ?_⟩, ⟨a - b, by push_cast; rfl, ?_⟩⟩
  · change (RationalOpsSpec.height (a + b) : ℝ) ≤ _
    exact_mod_cast (show RationalOpsSpec.height (a + b) ≤ 2 * H ^ 2 by simpa [pow_two] using ha')
  · change (RationalOpsSpec.height (a - b) : ℝ) ≤ _
    exact_mod_cast (show RationalOpsSpec.height (a - b) ≤ 2 * H ^ 2 by simpa [pow_two] using hb')

private theorem pair_coordinate_maps
    {N P : NilpotentLieGroup.{u,v}} {k d t e : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d)
    (ht : M.lieLayer 2 = (basisTail (fun j => B.basis j) t : Set N.Algebra))
    (l : P.Algebra ≃ₗ⁅ℝ⁆ pairLieLayer M 0)
    (I : PairCoordinateIndex d t ≃ Fin e) (b a : Module.Basis (Fin e) ℝ P.Algebra)
    (hb : ∀ z i, b.repr z i = pairCoordinateEquiv B ht (l z) (I.symm i))
    (H : ℕ) (hH : 1 ≤ H) (hchange : GridsSpec.BoundedChange b a H) :
    ∃ J : ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin e → ℝ),
      (∀ i j,
        RationalEntryHeightAtMost (B.basis.repr (l (a i)).val.1 j) ((2 * H ^ 2 : ℕ) : ℝ) ∧
        RationalEntryHeightAtMost (B.basis.repr (l (a i)).val.2 j) ((2 * H ^ 2 : ℕ) : ℝ)) ∧
      (∀ j i, RationalEntryHeightAtMost (J (Pi.single j 1, 0) i) ((2 * H ^ 2 : ℕ) : ℝ) ∧
        RationalEntryHeightAtMost (J (0, Pi.single j 1) i) ((2 * H ^ 2 : ℕ) : ℝ)) ∧
      ∀ z, J (B.basis.equivFun (l z).val.1, B.basis.equivFun (l z).val.2) =
        a.equivFun z := by
  classical
  let D : PairCoordinateIndex d t → (((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun j => (LinearMap.proj j).comp (LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))
      (fun j => (LinearMap.proj j.val).comp
        (LinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ) - LinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))
  let C : ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin e → ℝ) :=
    LinearMap.pi fun i => D (I.symm i)
  let J := a.equivFun.toLinearMap.comp (b.equivFun.symm.toLinearMap.comp C)
  have hscale : H ≤ 2 * H ^ 2 := by
    have hh := Nat.mul_le_mul_left H hH
    nlinarith
  have hz : RationalEntryHeightAtMost 0 (H : ℝ) :=
    entryHeight_mono hH (height_zero_or_one (Or.inl rfl))
  have hc (x y : Fin d → ℝ) (j : PairCoordinateIndex d t) :
      C (x, y) (I j) = j.elim (fun i => y i) (fun i => x i.val - y i.val) := by
    change D (I.symm (I j)) (x, y) = _
    rw [I.symm_apply_apply]
    cases j <;> rfl
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i j
    have h₂ := hchange.1 i (I (.inl j))
    rw [hb, I.symm_apply_apply, pairCoordinateEquiv_left] at h₂
    refine ⟨?_, entryHeight_mono hscale h₂⟩
    by_cases hj : t ≤ j.val
    · have h₁ := hchange.1 i (I (.inr ⟨j, hj⟩))
      rw [hb, I.symm_apply_apply, pairCoordinateEquiv_right, map_sub, Finsupp.sub_apply] at h₁
      have hh := (entry_add_sub h₁ h₂).1
      rwa [sub_add_cancel] at hh
    · have hh : (l (a i)).val.1 - (l (a i)).val.2 ∈ M.lieLayer 2 := (l (a i)).property.2
      rw [ht] at hh
      have heq := (mem_tail_iff_coords B.basis t _).mp hh j (by omega)
      rw [map_sub, Finsupp.sub_apply] at heq
      rw [sub_eq_zero.mp heq]
      exact entryHeight_mono hscale h₂
  · intro j i
    let w : P.Algebra := if h : t ≤ j.val then b (I (.inr ⟨j, h⟩)) else 0
    have hw : RationalEntryHeightAtMost (a.repr w i) H := by
      by_cases h : t ≤ j.val
      · simpa [w, h] using hchange.2 (I (.inr ⟨j, h⟩)) i
      · simpa [w, h] using hz
    have h₁ : C (Pi.single j 1, 0) = b.equivFun w := by
      ext q
      obtain ⟨q, rfl⟩ := I.surjective q
      rw [hc]
      rcases q with q | q
      · by_cases h : t ≤ j.val
        · simp [w, h]
        · simp [w, h]
      · by_cases h : t ≤ j.val
        · simp [w, h, Pi.single_apply, Subtype.ext_iff, eq_comm]
        · have hne : q.val ≠ j := fun he => h (he ▸ q.property)
          simp [w, h, Pi.single_eq_of_ne hne]
    have h₂ : C (Pi.single j 1, Pi.single j 1) = b.equivFun (b (I (.inl j))) := by
      ext q
      obtain ⟨q, rfl⟩ := I.surjective q
      rw [hc]
      rcases q with q | q <;>
        simp [Pi.single_apply, eq_comm]
    have h₁' : J (Pi.single j 1, 0) i = a.repr w i := by
      change a.equivFun (b.equivFun.symm (C (Pi.single j 1, 0))) i = _
      rw [h₁, b.equivFun.symm_apply_apply]
      rfl
    have h₂' : J (Pi.single j 1, Pi.single j 1) i = a.repr (b (I (.inl j))) i := by
      change a.equivFun (b.equivFun.symm (C (Pi.single j 1, Pi.single j 1))) i = _
      rw [h₂, b.equivFun.symm_apply_apply]
      rfl
    have hsub : ((0, Pi.single j 1) : (Fin d → ℝ) × (Fin d → ℝ)) =
        (Pi.single j 1, Pi.single j 1) - (Pi.single j 1, 0) := by ext <;> simp
    exact ⟨h₁' ▸ entryHeight_mono hscale hw, by
      rw [hsub, map_sub, Pi.sub_apply, h₂', h₁']
      exact (entry_add_sub (hchange.2 (I (.inl j)) i) hw).2⟩
  · intro z
    have hC : C (B.basis.equivFun (l z).val.1, B.basis.equivFun (l z).val.2) =
        b.equivFun z := by
      ext i
      obtain ⟨j, rfl⟩ := I.surjective i
      change C _ (I j) = b.repr z (I j)
      rw [hc, hb, I.symm_apply_apply]
      rcases j with j | j
      · rfl
      · simp [pairCoordinateEquiv_right, Module.Basis.equivFun_apply, map_sub, Finsupp.sub_apply]
    change a.equivFun (b.equivFun.symm (C _)) = a.equivFun z
    rw [hC, b.equivFun.symm_apply_apply]

end ChangeOfBasis

open private budget_mono_depth entryHeight_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem budget_ge (d M c : ℕ) (hM : 1 ≤ M) :
    M ≤ GridsSpec.budget d M c := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  have hbase : M ≤ (d + 2) * M := by nlinarith
  exact hbase.trans (le_self_pow₀ (by omega : 1 ≤ (d + 2) * M)
    (pow_ne_zero _ (by omega)))

private theorem doubled_square_control (A : ℝ) (C : ℕ) (hA : 2 ≤ A) :
    2 * Q A C ^ 2 ≤ Q A (C + 2) := by
  have hp : (1 : ℝ) ≤ A ^ C := one_le_pow₀ (by linarith)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    2 * Q A C ^ 2 ≤ Real.exp 1 * Q A C ^ 2 := by gcongr
    _ ≤ Q A (C + 2) := by
      unfold Q power
      rw [pow_two (Real.exp (A ^ C)), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, pow_add]
      have ha : (4 : ℝ) ≤ A ^ 2 := by nlinarith
      have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ A ^ C by positivity)
      linarith

theorem model : InvPairModelSpec.modelStatement.{u,v} := by
  classical
  intro k r C
  obtain ⟨Drep, hrep⟩ := controlledPairRepresentative.{u,v} k C
  choose C₁ h₁ using fun j : Fin (k + 1) => Grids.ambientGrids.{u,v} j.val k
  choose C₂ h₂ using fun j : Fin (k + 1) => Grids.adaptedBasisFromGrids.{u,v} j.val k
  let c₁ := Finset.univ.sup C₁
  let c₂ := Finset.univ.sup C₂
  obtain ⟨E₁, hE₁⟩ := Grids.budget.2.2 c₁ C C
  obtain ⟨E₂, hE₂⟩ := Grids.budget.2.2 c₂ (C + 1) E₁
  let D := max Drep (max (C + 1) (E₂ + 2))
  refine ⟨D, ?_⟩
  intro A N d s M B hA hd hs hcut hB p η hp _ hη
  have hsk := class_le_degree_of_frequency M (by omega : 0 < s) η hη
  let j : Fin (k + 1) := ⟨s, by omega⟩
  let M₀ := ⌊Q A C⌋₊
  have hQ : 1 ≤ Q A C := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hM : 1 ≤ M₀ :=
    (Nat.le_floor_iff (by positivity : 0 ≤ Q A C)).mpr (by simpa using hQ)
  have hMQ : (M₀ : ℝ) ≤ Q A C := Nat.floor_le (by positivity)
  have hB' : ChartSpec.RationalBasis B.basis M₀ := by
    intro x y z
    obtain ⟨a, ha, hb⟩ := hB x y z
    refine ⟨a, ha, ?_⟩
    exact_mod_cast (Nat.le_floor_iff (by positivity : 0 ≤ Q A C)).mpr hb
  obtain ⟨inner, outer, hi, ho, hgrid, _⟩ := h₁ j N d M₀ M B hcut hM hB'
  obtain ⟨U, P, F, f, l, hf, hfs, hP, he, hF⟩ := realizeRelativeSquare M hcut
  obtain ⟨t, _, ht⟩ := B.adapted_tail 2
  obtain ⟨w, hw⟩ := pair_weights B ht
  obtain ⟨I, hI⟩ := sorted_index w
  let e := Fintype.card (PairCoordinateIndex d t)
  have hedim : e ≤ d + d := by
    change Fintype.card (Fin d ⊕ {i : Fin d // t ≤ i.val}) ≤ d + d
    rw [Fintype.card_sum, Fintype.card_fin]
    apply Nat.add_le_add_left
    simpa using (Fintype.card_le_of_injective
      (fun i : {i : Fin d // t ≤ i.val} => i.val) Subtype.val_injective)
  have hepow : (e : ℝ) ≤ power A (C + 1) := by
    have he' : (e : ℝ) ≤ (d : ℝ) + (d : ℝ) := by exact_mod_cast hedim
    have hh := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ C by positivity)
    change (d : ℝ) ≤ A ^ C at hd
    unfold power
    rw [pow_succ]
    linarith
  obtain ⟨b, Di, Off, hcoeff, hinv, hb⟩ := pairGridCoordinates B ht l I
  have hflag := reference_flag B ht F l hF I w hI hw b hb
  have hbg := reference_rational B ht l I b hb M₀ hM hB'
  have hg := pairLogarithmicGrids B b f l he hgrid Di Off hcoeff hinv
  let K := GridsSpec.budget d M₀ c₁
  have hK₀ : M₀ ≤ K := budget_ge _ _ _ hM
  have hK : 1 ≤ K := hM.trans hK₀
  have hKgrid : GridsSpec.budget d M₀ (C₁ j) ≤ K :=
    budget_mono_depth hM (Finset.le_sup (f := C₁) (Finset.mem_univ j))
  have hKQ : (K : ℝ) ≤ Q A E₁ := hE₁ A d M₀ hA hM hd hMQ
  have hbg' : ChartSpec.RationalBasis b K :=
    fun i j a => entryHeight_mono hK₀ (hbg i j a)
  obtain ⟨X, BX, hΓ, hXF, _, hchg, hrat⟩ :=
    h₂ j P e K F (pairLattice M f) b hP hK hbg' hflag inner outer
      (hi.trans hKgrid) (ho.trans hKgrid) hg
  let H := GridsSpec.budget e K (C₂ j)
  have hH : 1 ≤ H := hK.trans (budget_ge _ _ _ hK)
  have hHQ : (H : ℝ) ≤ Q A E₂ :=
    (show (H : ℝ) ≤ GridsSpec.budget e K c₂ by
      exact_mod_cast budget_mono_depth hK (Finset.le_sup (f := C₂) (Finset.mem_univ j))).trans
      (hE₂ A e K hA hK hepow hKQ)
  have hQD (n : ℕ) (hn : n ≤ D) : Q A n ≤ Q A D :=
    (InvSize.boundsMonotone A n D hA hn).2
  have hheight : ((2 * H ^ 2 : ℕ) : ℝ) ≤ Q A D := by
    push_cast
    calc
      2 * (H : ℝ) ^ 2 ≤ 2 * Q A E₂ ^ 2 := by gcongr
      _ ≤ Q A (E₂ + 2) := doubled_square_control A E₂ hA
      _ ≤ Q A D := hQD _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcast {a : ℝ} {H' : ℕ} (hH' : (H' : ℝ) ≤ Q A D)
      (ha : RationalEntryHeightAtMost a H') : RationalEntryHeightAtMost a (Q A D) :=
    let ⟨q, heq, hh⟩ := ha
    ⟨q, heq, hh.trans hH'⟩
  obtain ⟨J, hforward, hJ, hJL⟩ := pair_coordinate_maps B ht l I b BX.basis hb H hH hchg
  have hXX (i : ℕ) (z : P.Algebra) : z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i := by
    change P.exp z ∈ X.layer i ↔ _
    rw [hXF]
    exact hF i z
  refine ⟨pairLieLayer M 0, U, P, X, e, BX, f, l, J, rfl, hf, hfs, hP, ?_, ?_,
    fun i j => ⟨hcast hheight (hforward i j).1, hcast hheight (hforward i j).2⟩,
    fun j i => ⟨hcast hheight (hJ j i).1, hcast hheight (hJ j i).2⟩,
    hJL, he, by rw [hΓ]; exact pairLattice_map M f, hXX, ?_⟩
  · exact hepow.trans (InvSize.boundsMonotone A _ _ hA
      (le_trans (le_max_left _ _) (le_max_right _ _))).1
  · exact fun i j a => hcast (hHQ.trans (hQD _ (le_trans (Nat.le_add_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))) (hrat i j a)
  · intro h
    obtain ⟨a, γ, ha, hγ, hpγ, hbounded, hfract⟩ :=
      hrep A N d s r M B hA hd hsk hcut hB p hp h
    obtain ⟨g, hg0, hg⟩ := lift_pairTrajectory X.toFilteredLieGroup l U f hXX he p h a γ hp hpγ s hcut
    exact ⟨a, γ, g, ha, hγ, hpγ, hbounded.trans (hQD _ (le_max_left _ _)), hfract, hg0, hg⟩

end

end LocalUniformity.InvPairModel
