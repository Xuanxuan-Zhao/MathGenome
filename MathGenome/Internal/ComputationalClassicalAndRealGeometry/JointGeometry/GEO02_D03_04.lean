import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_04_Estimate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_04_Specialize
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_04_Linear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_04_Family
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MonomialCount

namespace JointGeometry.Groebner

open MvPolynomial Homogenize

universe u v
variable {K : Type u} [Field K] {n : ℕ}
local notation "P" => MvPolynomial (Fin n) K

private theorem finiteNonzeroGenerators (S : Set P) :
    ∃ F : List P, Ideal.span {f | f ∈ F} = Ideal.span S ∧
      ∀ f ∈ F, f ∈ S ∧ f ≠ 0 := by
  classical
  let T := S \ {0}
  by_cases hT : T.Nonempty
  · obtain ⟨f, hf⟩ := hT
    obtain ⟨fs, hfs, hspan⟩ := GroebnerCones.Complement.finiteGenerators T f hf
    refine ⟨f :: fs, ?_, ?_⟩
    · rw [← Ideal.span_sdiff_singleton_zero (s := S), ← hspan]
      congr 1
      ext g
      exact List.mem_toFinset.symm
    · intro g hg
      have hgT : g ∈ T := (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs g)
      exact hgT
  · refine ⟨[], ?_, by simp⟩
    have h : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    rw [← Ideal.span_sdiff_singleton_zero (s := S)]
    change Ideal.span {f : P | f ∈ ([] : List P)} = Ideal.span T
    simp [h]

private noncomputable def degreeBound (n d : ℕ) : ℕ :=
  ⌈2 * ((d : ℝ) ^ 2 / 2 + d) ^ (2 ^ (n - 1) : ℕ)⌉₊

private theorem one_le_degreeBound (n d : ℕ) (hd : 1 ≤ d) :
    1 ≤ degreeBound n d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact Nat.one_le_ceil_iff.mpr (by positivity)

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem existsDegreeBoundedBasis (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P) (S : Set P) (d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hspan : Ideal.span S = I) (hdeg : ∀ f ∈ S, f.totalDegree ≤ d) :
    ∃ G : List P, isGroebnerBasis m I G ∧ ∀ g ∈ G, g.totalDegree ≤ degreeBound n d := by
  classical
  have linearCase (F : List P) (hF : Ideal.span {f | f ∈ F} = I)
      (h : ∀ f ∈ F, f.totalDegree ≤ 1) :
      ∃ G : List P, isGroebnerBasis m I G ∧ ∀ g ∈ G, g.totalDegree ≤ degreeBound n d := by
    obtain ⟨G, hG, hGdeg⟩ := linearGroebnerBasisExists m F h
    exact ⟨G, hF ▸ hG, fun g hg => (hGdeg g hg).trans (one_le_degreeBound n d hd)⟩
  by_cases hproper : I = ⊤
  · apply linearCase [1]
    · simp [hproper]
    · simp
  obtain ⟨F, hF, hFmem⟩ := finiteNonzeroGenerators S
  rw [hspan] at hF
  by_cases hlinear : ∀ f ∈ F, f.totalDegree ≤ 1
  · exact linearCase F hF hlinear
  push Not at hlinear
  obtain ⟨f, hf, hfdeg⟩ := hlinear
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image F.toFinset totalDegree
    ⟨f, List.mem_toFinset.mpr hf⟩
  let e := q.totalDegree
  have he : 2 ≤ e := (Nat.succ_le_of_lt hfdeg).trans (hmax f (List.mem_toFinset.mpr hf))
  have hed : e ≤ d := hdeg q (hFmem q (List.mem_toFinset.mp hq)).1
  let gens : Fin F.length → P := F.get
  have hgens : Ideal.span (Set.range gens) = I := by
    rw [← hF]
    congr 1
    ext g
    exact ⟨fun ⟨i, hi⟩ => hi ▸ F.get_mem i, fun hg => List.mem_iff_get.mp hg⟩
  obtain ⟨M, hM⟩ := existsGradedExtension m
  let T := Set.range fun i => homogenize (gens i)
  let J := Ideal.span T
  have hdehom (p : P) : dehomogenize (homogenize p) = p :=
    dehomogenize_homogenizeTo p le_rfl
  have hhom (p : P) : (homogenize p).IsHomogeneous p.totalDegree :=
    homogenizeTo_isHomogeneous p le_rfl
  have heq (p : P) : (homogenize p).totalDegree = p.totalDegree := by
    refine le_antisymm (hhom p).totalDegree_le ?_
    simpa only [hdehom] using totalDegree_dehomogenize_le (homogenize p)
  have hJproper : J ≠ ⊤ := by
    have hle : J ≤ Ideal.comap dehomogenize.toRingHom I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change dehomogenize (homogenize (gens i)) ∈ I
      rw [hdehom, ← hgens]
      exact Ideal.subset_span (Set.mem_range_self i)
    intro hj
    apply hproper
    apply (Ideal.eq_top_iff_one I).mpr
    have h := hle (show (1 : MvPolynomial (Fin (n + 1)) K) ∈ J by simp [hj])
    change dehomogenize 1 ∈ I at h
    simpa using h
  have hJhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hhom (gens i)⟩
  have hT : ∀ p ∈ T, p ≠ 0 ∧ p.IsHomogeneous p.totalDegree ∧ p.totalDegree ≤ e := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      apply (hFmem (gens i) (F.get_mem i)).2
      change homogenize (gens i) = 0 at hz
      rw [← hdehom (gens i), hz, map_zero]
    · rw [heq]
      exact hhom _
    · rw [heq]
      exact hmax _ (List.mem_toFinset.mpr (F.get_mem i))
  have hTmax : ∃ p ∈ T, p.totalDegree = e := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hq)
    exact ⟨homogenize (gens i), Set.mem_range_self i, (heq _).trans (congrArg totalDegree hi)⟩
  obtain ⟨G, hG⟩ := existsReducedGroebnerBasis M J
  have hrec := homogeneousReducedGroebnerDegreeBound M J T e (by omega) he
    hJproper hJhom rfl hT hTmax G hG
  have hindex : n + 1 - 2 = (n - 2) + 1 := by omega
  rw [hindex] at hrec
  let top := fun g : MvPolynomial (Fin (n + 1)) K => homogeneousComponent g.totalDegree g
  obtain ⟨hTop, hTopDeg⟩ := groebnerBasisTopComponents hM gens G hG.1
  have hTopHom : ∀ g ∈ G.map top, ∃ D, g.IsHomogeneous D := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact ⟨p.totalDegree, (hTopDeg p hp).1⟩
  obtain ⟨hSpec, hSpecDeg⟩ := groebnerBasisDehomogenize hM gens (G.map top) hTop hTopHom
  rw [hgens] at hSpec
  have hbound : Specs.JointGeometry.homogeneousDegreeBound e ((n - 2) + 1) ≤ degreeBound n d := by
    have hb := homogeneousDegreeBound_estimate e he (n - 2)
    have he' : (e : ℝ) ≤ d := by exact_mod_cast hed
    have hexp : n - 2 + 1 = n - 1 := by omega
    rw [hexp] at hb
    change _ ≤ ⌈2 * ((d : ℝ) ^ 2 / 2 + d) ^ (2 ^ (n - 1) : ℕ)⌉₊
    have hmono : 2 * ((e : ℝ) ^ 2 / 2 + e) ^ (2 ^ (n - 1) : ℕ) ≤
        2 * ((d : ℝ) ^ 2 / 2 + d) ^ (2 ^ (n - 1) : ℕ) := by gcongr
    rw [hexp]
    exact_mod_cast hb.trans (hmono.trans (Nat.le_ceil _))
  refine ⟨_, hSpec, ?_⟩
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (hSpecDeg _ (List.mem_map_of_mem hq)).trans
    ((hTopDeg q hq).2.trans ((hrec q hq).trans hbound))

private theorem card_of_degree_le (B : ℕ) (A : Finset (Fin n →₀ ℕ))
    (hA : ∀ a ∈ A, a.degree ≤ B) : A.card ≤ Nat.choose (n + B) n := by
  classical
  let toFun : (Fin n →₀ ℕ) → Fin n → ℕ := fun a => a
  have hinj : Function.Injective toFun := fun _ _ h => Finsupp.ext (congrFun h)
  have hsub : A.image toFun ⊆ MonomialCount.exponentsUpTo n B := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    apply (MonomialCount.memExponentsUpTo n B (toFun b)).mpr
    rw [MonomialCount.exponentDegree, ← Finsupp.degree_eq_sum b]
    exact hA b hb
  calc
    A.card = (A.image toFun).card := (Finset.card_image_of_injective A hinj).symm
    _ ≤ _ := (Finset.card_le_card hsub).trans_eq (MonomialCount.cardExponentsUpTo n B)

/-- The degree bound with a basis having distinct leading monomials and
at most the stated number of polynomials and coefficient slots. -/
theorem groebnerOutputDegreeBound :
    Specs.JointGeometry.Groebner.groebnerOutputDegreeBoundType.{u, v} := by
  classical
  intro n K _ m I S d hn hd hspan hdeg
  let B := degreeBound n d
  obtain ⟨G, hG, hGdeg⟩ := existsDegreeBoundedBasis m I S d hn hd hspan hdeg
  let A := G.toFinset.image m.degree
  have hex (a : Fin n →₀ ℕ) (ha : a ∈ A) : ∃ g ∈ G, m.degree g = a := by
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp ha
    exact ⟨g, List.mem_toFinset.mp hg, he⟩
  let pick (a : Fin n →₀ ℕ) : MvPolynomial (Fin n) K := if h : a ∈ A then (hex a h).choose else 0
  have hpick (a : Fin n →₀ ℕ) (ha : a ∈ A) :
      pick a ∈ G ∧ m.degree (pick a) = a := by
    have hp : pick a = (hex a ha).choose := dite_eq_left ha
    rw [hp]
    exact (hex a ha).choose_spec
  let H := A.toList.map pick
  have hback (p : MvPolynomial (Fin n) K) (hp : p ∈ H) : p ∈ G := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact (hpick a (Finset.mem_toList.mp ha)).1
  have hforward (g : MvPolynomial (Fin n) K) (hg : g ∈ G) : ∃ p ∈ H, m.degree p = m.degree g := by
    have ha : m.degree g ∈ A := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hg)
    exact ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr ha), (hpick _ ha).2⟩
  have hbasis : isGroebnerBasis m I H := by
    refine ⟨fun p hp => hG.1 p (hback p hp), ?_⟩
    rw [← hG.2]
    change Ideal.span (Set.range fun i : Fin H.length => leadingMonomial m (H.get i)) =
      Ideal.span (Set.range fun i : Fin G.length => leadingMonomial m (G.get i))
    congr 1
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hback _ (H.get_mem i))
      exact ⟨j, congrArg (leadingMonomial m) hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨p, hp, he⟩ := hforward _ (G.get_mem i)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨j, congrArg (fun a => monomial a (1 : K)) he⟩
  have hheads : H.map m.degree = A.toList := by
    change (A.toList.map pick).map m.degree = A.toList
    rw [List.map_map]
    calc
      _ = A.toList.map id :=
        List.map_congr_left fun a ha => (hpick a (Finset.mem_toList.mp ha)).2
      _ = _ := List.map_id _
  refine ⟨H, hbasis, hheads.symm ▸ A.nodup_toList, ?_, ?_⟩
  · change (A.toList.map pick).length ≤ Nat.choose (n + B) n
    rw [List.length_map, Finset.length_toList]
    apply card_of_degree_le
    intro a ha
    obtain ⟨g, hg, rfl⟩ := hex a ha
    exact (le_totalDegree (m.degree_mem_support (hG.1 g hg).1)).trans (hGdeg g hg)
  · intro g hg
    have hb : g.totalDegree ≤ B := hGdeg g (hback g hg)
    exact ⟨hb, card_of_degree_le B g.support fun a ha => (le_totalDegree ha).trans hb⟩

/-- In `n + 1` variables the quadratic chain has a lex reduced basis
of maximum total degree `2 ^ n`. -/
theorem exponentialLexBasisFamily :
    Specs.JointGeometry.Groebner.quadraticChainFamilyType.{u} :=
  fun hn => quadraticChainFamily hn

end JointGeometry.Groebner
