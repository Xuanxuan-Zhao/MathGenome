import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFiltrationRanks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero

noncomputable section
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open Module Finset
namespace JointTopology.FiltrationRanks
universe u w v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k]

private lemma middleFinite {S : ShortComplex (ModuleCat.{v} k)} (e : S.Exact)
    (a : FiniteDimensional k S.X₁) (c : FiniteDimensional k S.X₃) :
    FiniteDimensional k S.X₂ := by
  apply Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom.rangeRestrict) _
    S.g.hom.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, e.moduleCat_range_eq_ker]

private lemma balance {S : ShortComplex (ModuleCat.{v} k)} (e : S.Exact)
    (a : FiniteDimensional k S.X₂) :
    finrank k S.g.hom.range + finrank k S.f.hom.range = finrank k S.X₂ := by
  rw [e.moduleCat_range_eq_ker, LinearMap.finrank_range_add_finrank_ker]

private lemma rel {P : Pair.{w}} {n : ℕ} {a : Option ℕ} (s : Step k n P a) (j : ℕ) :
    FiniteDimensional k (R k P j) ∧ finrank k (R k P j) = countStep a j := by
  unfold countStep
  split
  next e =>
    obtain ⟨_, ⟨f⟩⟩ := (s j).1 e
    exact ⟨Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective,
      f.finrank_eq.trans (Module.finrank_self k)⟩
  next e =>
    have := (s j).2 e
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

private lemma rankStep {P : Pair.{w}} (h : SES k P) (j : ℕ)
    (a : FiniteDimensional k (H k P.sub j)) (c : FiniteDimensional k (R k P j)) :
    FiniteDimensional k (H k P.space j) ∧
    b k P.space j + rho k P h j + rho k P h (j+1) =
      b k P.sub j + finrank k (R k P j) := by
  have e := h.homology_exact₂ (j : ℤ)
  have d := middleFinite e a c
  refine ⟨d, ?_⟩
  have x := balance (h.homology_exact₁ (↑(j+1 : ℕ)) (j : ℤ)
    (by change (j : ℤ) + 1 = _; omega)) a
  have y := balance e d
  have z := balance (h.homology_exact₃ (j : ℤ) ((j : ℤ)-1)
    (by change (j : ℤ) - 1 + 1 = _; omega)) c
  have aux {A B C F G D E : ℕ} (hx : F + D = A) (hy : G + F = B)
      (hz : E + G = C) : B + E + D = A + C := by omega

  have shift (i : ℕ) (d : ℤ) (e : (i : ℤ) - 1 = d) :
      rho k P h i = finrank k (h.δ (i : ℤ) d
        (by change d + 1 = _; omega)).hom.range := by subst d; rfl
  rw [shift (j+1) j (by omega)]
  exact aux x y z

private lemma zeroImage {V W : ModuleCat.{v} k} (f : V ⟶ W) (z : ∀ x, f x = 0) :
    finrank k f.hom.range = 0 := by
  have : Subsingleton f.hom.range := by
    constructor
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext ((z x).trans (z y).symm)
  exact finrank_zero_of_subsingleton

private lemma rhoZero {P : Pair.{w}} (h : SES k P) : rho k P h 0 = 0 := by
  have ep : Epi (HomologicalComplex.homologyMap (sequence (ordinaryFunctor k k) P).g
      ((0 : ℕ) : ℤ)) := JointTopology.Singular.ordinary_endpoint_conditional k k P
  unfold rho
  have dz := h.comp_δ ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ)-1) (by decide)
  have de := (cancel_epi _).mp (dz.trans CategoryTheory.Limits.comp_zero.symm)
  rw [de]
  exact zeroImage _ (fun _ => rfl)

private lemma alternating (m b q : ℕ → ℕ)
    (e : ∀ j, m j = b j + q j + (if j = 0 then 0 else q (j-1))) (r : ℕ) :
    (∑ j ∈ range (r+1), (-1 : ℤ)^(r-j) * ((m j : ℤ) - b j)) = q r := by
  induction r with
  | zero => simp [e]
  | succ r ih =>
    rw [sum_range_succ, show (∑ j ∈ range (r+1), (-1 : ℤ)^(r+1-j) *
        ((m j : ℤ) - b j)) = -(q r : ℤ) from by
          rw [← ih, ← sum_neg_distrib]
          apply sum_congr rfl
          intro j hj
          rw [show r+1-j = r-j+1 by have := mem_range.mp hj; omega, pow_succ]
          ring]
    simp [e]
    omega


private lemma rankOff {P : Pair.{w}} (h : SES k P) (j : ℕ)
    (s : Subsingleton (R k P j)) : rho k P h j = 0 := by
  unfold rho
  apply zeroImage
  intro x
  have he : x = 0 := @Subsingleton.elim (R k P j) s _ _
  rw [he]
  exact map_zero (ModuleCat.Hom.hom (h.δ (j : ℤ) ((j : ℤ)-1) (by change (j : ℤ)-1+1 = _; omega)))

private lemma transfer {P : Pair.{w}} {n : ℕ} {a : Option ℕ} (s : Step k n P a)
    (h : SES k P) {A B : TopCat.{w}} (e : P.sub ≅ A) (f : P.space ≅ B)
    (j : ℕ) (ha : FiniteDimensional k (H k A j)) :
    FiniteDimensional k (H k B j) ∧
    b k B j + rho k P h j + rho k P h (j+1) = b k A j + countStep a j := by
  let u : H k P.sub j ≃ₗ[k] H k A j :=
    ((homologyFunctor k k (j : ℤ)).mapIso e).toLinearEquiv
  let v : H k P.space j ≃ₗ[k] H k B j :=
    ((homologyFunctor k k (j : ℤ)).mapIso f).toLinearEquiv
  obtain ⟨c, ce⟩ := rel s j
  obtain ⟨hb, he⟩ := rankStep h j
    (Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective) c
  refine ⟨Module.Finite.of_surjective v.toLinearMap v.surjective, ?_⟩
  unfold b
  rw [← v.finrank_eq, ← u.finrank_eq, ← ce]
  exact he

private lemma polynomial (q : ℕ → ℕ) (n : ℕ) (z : ∀ j ≥ n, q j = 0) :
    ∃ Q : Polynomial ℕ, ∀ j, Q.coeff j = q j := by
  refine ⟨∑ j ∈ range n, Polynomial.monomial j (q j), fun j => ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, sum_ite_eq', mem_range]
  split
  · rfl
  · exact (z j (by omega)).symm

private lemma accumulate (l : ℕ) (a : ℕ → Option ℕ) (B D : ℕ → ℕ → ℕ)
    (z : ∀ j, B 0 j = 0)
    (e : ∀ i < l, ∀ j, B (i+1) j + D i j + D i (j+1) = B i j + countStep (a i) j)
    (j : ℕ) :
    counts a l j = B l j + (∑ i ∈ range l, D i (j+1)) + ∑ i ∈ range l, D i j := by
  unfold counts
  induction l with
  | zero => simp [z]
  | succ l ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have := e l (by omega) j
    specialize ih (fun i hi => e i (by omega))
    omega

theorem ranks : ranks_type.{u,w} := by
  intro k _ n l X P a empty steps
  obtain ⟨hs, _⟩ := JointTopology.Singular.ordinary_les_conditional.{u,u,w} k k
  let h : ∀ i, SES k (P i) := fun i =>
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (hs (P i))
  let B := fun i => b k (X i)
  let D := fun i => rho k (P i) (h i)
  have zero (j : ℕ) : Subsingleton (H k (X 0) j) :=
    ModuleCat.subsingleton_of_isZero (P202.SingularDegreeZero.emptyOrdinary k k (X 0) j)
  have bz (j : ℕ) : B 0 j = 0 := by
    have := zero j
    exact finrank_zero_of_subsingleton
  have move (i : ℕ) (hi : i < l) (j : ℕ) (f : FiniteDimensional k (H k (X i) j)) :
      FiniteDimensional k (H k (X (i+1)) j) ∧
        B (i+1) j + D i j + D i (j+1) = B i j + countStep (a i) j := by
    obtain ⟨⟨e⟩, ⟨g⟩, s⟩ := steps i hi
    exact transfer s (h i) e g j f
  have off (i : ℕ) (hi : i < l) (j : ℕ) (hj : n < j) : a i ≠ some j :=
    fun he => hj.not_ge ((((steps i hi).2.2 j).1 he).1)
  have fd (i : ℕ) (hi : i ≤ l) (j : ℕ) :
      FiniteDimensional k (H k (X i) j) ∧ (n < j → Subsingleton (H k (X i) j)) := by
    induction i with
    | zero =>
      have := zero j
      exact ⟨inferInstance, fun _ => this⟩
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨f, e⟩ := move i hi j ih.1
      refine ⟨f, fun hj => (Module.finrank_eq_zero_iff_of_free k _).mp ?_⟩
      have := ih.2 hj
      have t : B i j = 0 := finrank_zero_of_subsingleton
      simp only [t, countStep, ite_eq_right (off i hi j hj)] at e
      change B (i+1) j = 0
      omega
  have eqn := fun i (hi : i < l) j => (move i hi j (fd i hi.le j).1).2
  have dz (i : ℕ) (hi : i < l) (j : ℕ) (ne : a i ≠ some j) : D i j = 0 :=
    rankOff (h i) j (((steps i hi).2.2 j).2 ne)
  refine ⟨fd, h, fun i hi => ⟨rhoZero _, fun j => ⟨dz i hi j, eqn i hi j⟩⟩, ?_⟩
  let q := fun j : ℕ => ∑ i ∈ range l, D i (j+1)
  have qz (j : ℕ) (hj : j ≥ n) : q j = 0 := by
    apply sum_eq_zero
    intro i hi
    exact dz i (mem_range.mp hi) _ (off i (mem_range.mp hi) _ (by omega))
  obtain ⟨Q, hQ⟩ := polynomial q n qz
  have formula (j : ℕ) : counts a l j = B l j + Q.coeff j +
      (if j = 0 then 0 else Q.coeff (j-1)) := by
    rw [accumulate l a B D bz eqn, hQ]
    congr 1
    split
    next hj =>
      subst j
      exact sum_eq_zero (fun i _ => rhoZero (h i))
    next hj =>
      rw [hQ]
      unfold q
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  exact ⟨Q, hQ, fun j hj => (hQ j).trans (qz j hj), formula,
    alternating _ _ _ formula⟩

end JointTopology.FiltrationRanks
