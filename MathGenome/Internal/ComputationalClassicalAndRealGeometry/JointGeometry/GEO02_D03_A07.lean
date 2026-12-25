import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Complement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Hilbert
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Differences

namespace JointGeometry.Groebner

open MvPolynomial
open GroebnerCones GroebnerCones.Splitting GroebnerCones.HilbertSpec

open private baseDegree_toCone from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Split

universe u v

variable {K : Type u} [Field K] {n : ℕ}

private theorem principal_eq_restrictScalars (f : MvPolynomial (Fin n) K) :
    principal f = (Ideal.span ({f} : Set (MvPolynomial (Fin n) K))).restrictScalars K := by
  ext p
  change (∃ q, f * q = p) ↔ p ∈ Ideal.span ({f} : Set (MvPolynomial (Fin n) K))
  rw [Ideal.mem_span_singleton, dvd_def]
  simp only [eq_comm]

private theorem disjoint_principal_sup
    {L W V : Submodule K (MvPolynomial (Fin n) K)}
    (hLW : Disjoint L W) (hLWV : Disjoint (L ⊔ W) V) :
    Disjoint L (W ⊔ V) := by
  rw [Submodule.disjoint_def]
  intro p hp hpWV
  obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp hpWV
  have hv' : v ∈ L ⊔ W := by
    have h := (L ⊔ W).sub_mem (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hw)
    simpa using h
  have hv0 := Submodule.disjoint_def.mp hLWV v hv' hv
  subst v
  simp only [add_zero] at hp ⊢
  exact Submodule.disjoint_def.mp hLW w hp hw

private theorem exactSplitting_degree_bound
    {ι κ : Type} [Fintype ι] [Fintype κ] {e : ℕ}
    {f : MvPolynomial (Fin n) K} {W V : Submodule K (MvPolynomial (Fin n) K)}
    {A : ι → Cone K n} {B : κ → Cone K n}
    (h : ExactSplitting f e W V A B) (hn : 3 ≤ n) (he : 2 ≤ e) :
    ∀ j, (B j).baseDegree < Specs.JointGeometry.homogeneousDegreeBound e (n - 2) := by
  let a := endpoint e A
  let b := endpoint 0 B
  have hn' : 0 < n := by omega
  have hlast := GEO02_D03_A07_Hilbert.full_dimension_endpoints h hn'
  have hantitone {s : ℕ} {ι : Type} [Fintype ι] {C : ι → Cone K n}
      (hC : IsStandard s C) : AntitoneOn (endpoint s C) (Set.Icc 1 n) := by
    intro i hi j _ hij
    exact GEO02_D03_A07_Separate.endpoint_antitone s C i j hC
      (lt_of_lt_of_le Nat.zero_lt_one hi.1) hij
  have hends : Specs.JointGeometry.ConeEndpointHypotheses n e a b :=
    ⟨hn, he, hantitone h.standardW, hantitone h.standardV, hlast.1, hlast.2,
      GEO02_D03_A07_Hilbert.polynomial_identity h hn'⟩
  have hsum := coneEndpointDegreeBound n e a b hends 1 (by rfl) (by omega)
  have hindex : n - 1 - 1 = n - 2 := by omega
  rw [hindex] at hsum
  intro j
  exact (GEO02_D03_A07_Hilbert.base_degree_bound h hn').2 j |>.trans_le
    ((max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans hsum)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous recursive degree bound for any reduced Gröbner basis. -/
theorem homogeneousReducedGroebnerDegreeBound :
    Specs.JointGeometry.Groebner.homogeneousReducedGroebnerDegreeBoundType.{u, v} := by
  classical
  intro n K _ m I S e hn he hproper hI hspan hgens hmax G hG g hg
  obtain ⟨f, hfS, hfe⟩ := hmax
  obtain ⟨fs, hfs, hspan'⟩ := GroebnerCones.Complement.finiteGenerators S f hfS
  have hlist : ∀ q ∈ f :: fs, q ≠ 0 ∧ q.IsHomogeneous q.totalDegree ∧
      q.totalDegree ≤ f.totalDegree := by
    intro q hq
    rw [hfe]
    exact hgens q ((List.mem_cons.mp hq).elim (fun h => h ▸ hfS) (hfs q))
  obtain ⟨W, ι, hι, C, hdisj, hsup, _, hC, hstdC⟩ :=
    GroebnerCones.Complement.idealComplement m f fs hlist
  let V := standardMonomialSpan m I
  have hcompl : IsCompl (I.restrictScalars K) V :=
    (standardMonomialSpanGradedComplement m I hI).1
  let J := initialIdeal m I
  have hJproper : J ≠ ⊤ := by
    intro htop
    have hV : V = ⊥ := by
      change Submodule.span K ((fun a : Exponent n => monomial a (1 : K)) ''
        {a | monomial a (1 : K) ∉ J}) = ⊥
      simp [htop]
    apply hproper
    have ht := hcompl.sup_eq_top
    rw [hV, sup_bot_eq] at ht
    ext p
    change p ∈ I.restrictScalars K ↔ _
    rw [ht]
    rfl
  let c : Cell n := ⟨0, Finset.univ⟩
  have hJ : ∃ T : Set (Exponent n), J = Ideal.span ((fun a => monomial a (1 : K)) '' T) := by
    refine ⟨m.degree '' {p | p ∈ I ∧ p ≠ 0}, ?_⟩
    change Ideal.span _ = Ideal.span _
    rw [Set.image_image]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image,
      Specs.JointGeometry.Groebner.leadingMonomialValue]
    constructor
    · rintro ⟨q, hq, hq0, rfl⟩
      exact ⟨q, ⟨hq, hq0⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      exact ⟨q, hq, hq0, rfl⟩
  obtain ⟨F, Q, R, hcolon, hsplit⟩ := splitMonomialIdeal J hJ c
  obtain ⟨_, _, hQ, _, hstdQ⟩ := partition hcolon hsplit
  have hnormal : NormalPart J c = {a | monomial a (1 : K) ∉ J} := by
    ext a
    exact ⟨fun h => h.2, fun h => ⟨⟨a, Finset.subset_univ _, (zero_add _).symm⟩, h⟩⟩
  rw [hnormal] at hQ
  obtain ⟨_, hminimal⟩ := minimalGeneratorBound hJproper hcolon hsplit
  rw [hfe] at hstdC
  obtain ⟨_, A, hA, hstdA, hexactA, _, _⟩ :=
    GEO02_D03_A07_Separate.exact_standard e C W hC hstdC
  obtain ⟨_, B, hB, hstdB, hexactB, hdominates, _⟩ :=
    GEO02_D03_A07_Separate.exact_standard 0 (fun q : Q => q.val.toCone K) V hQ
      (by simpa [c] using hstdQ)
  rw [← principal_eq_restrictScalars f] at hdisj hsup
  rw [hspan', hspan] at hsup
  have hPV : Disjoint (principal f ⊔ W) V := hsup ▸ hcompl.disjoint
  have hE : ExactSplitting f e W V A B :=
    ⟨(hgens f hfS).1, hfe ▸ (hgens f hfS).2.1, hA, hB, hstdA, hstdB, hexactA, hexactB,
      hPV.mono_left le_sup_right, disjoint_principal_sup hdisj hPV,
      by rw [← sup_assoc, hsup, hcompl.sup_eq_top]⟩
  have hdegree := exactSplitting_degree_bound hE hn he
  have hQbound : ∀ q ∈ Q, q.base.degree < Specs.JointGeometry.homogeneousDegreeBound e (n - 2) := by
    intro q hq
    obtain ⟨j, hj⟩ := hdominates ⟨q, hq⟩
    have h := hj.trans_lt (hdegree j)
    rwa [baseDegree_toCone] at h
  obtain ⟨hdegrees, hleaders⟩ := reducedGroebnerBasisHomogeneousLifts m I hI G hG
  have hgminimal := (hleaders (m.degree g)).mp ⟨g, hg, rfl⟩
  obtain ⟨⟨q, hq, x, hqx⟩, _⟩ := hminimal (m.degree g) hgminimal
  rw [(hdegrees g hg).2, hqx, map_add]
  have hx : (unit x).degree = 1 := by simp [unit, Finsupp.degree_single]
  rw [hx]
  exact hQbound q hq

end JointGeometry.Groebner
