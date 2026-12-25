import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Triangulation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CoverComplex
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C04_05
import MathGenome.Internal.D07.Appendix.RealOddExtensions
import Mathlib.Analysis.Real.Sqrt

namespace JointGeometry.GEO13_C04_05

open JointGeometry.GEO13 hiding intrinsicDimension
open Set Geometry
open Specs.JointGeometry.GEO13_Dimension (intrinsicDimension)
open Specs.JointGeometry.CoverComplex (maxFaceDimension)
open Specs.JointGeometry.GEO13_Triangulation
open Specs.JointGeometry.GEO13_C04_05
open scoped BigOperators

universe u v w

theorem compatible_closed_triangulation : closedTriangulationStatement.{u,v,w} :=
  closed_triangulation

theorem compatible_definable_triangulation : definableTriangulationStatement.{u,v,w} :=
  definable_triangulation

open private ScalarDefinable scalar_const scalar_coord scalar_sub scalar_mul scalar_lt
  definable_restrict_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private scalar_sum' from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Shear
open private dAnd dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dOpenSimplex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing

section BarycentricCoordinates

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

private def weightDomain (F : Type u) [Field F] [LT F] (d : ℕ) : Set (Fin d → F) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < 1}

private theorem weightDomain_definable (d : ℕ) : Definable E (weightDomain F d) :=
  dAnd (dFiniteAll (fun i : Fin d => scalar_lt (scalar_const 0) (scalar_coord i)))
    (scalar_lt (scalar_sum' Finset.univ (fun i _ => scalar_coord i)) (scalar_const 1))

omit [IsRealClosed F] in
private theorem weightDomain_open (d : ℕ) : IsOpen (weightDomain F d) := by
  have hp : IsOpen {x : Fin d → F | ∀ i, 0 < x i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact hp.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

omit [IsRealClosed F] in
private theorem weightDomain_nonempty (d : ℕ) : (weightDomain F d).Nonempty := by
  have hd : (0 : F) < (d : F) + 1 := by positivity
  refine ⟨fun _ => 1 / ((d : F) + 1), fun _ => one_div_pos.mpr hd, ?_⟩
  change (∑ _i : Fin d, 1 / ((d : F) + 1)) < 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
    div_lt_one hd]
  exact lt_add_of_pos_right _ zero_lt_one

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem mem_openSimplex_weights {n d : ℕ} {s : Finset (Fin n → F)}
    (e : Fin (d + 1) ≃ s) (x : Fin n → F) :
    x ∈ openSimplex s ↔ ∃ a : Fin (d + 1) → F, (∀ i, 0 < a i) ∧
      (∑ i, a i) = 1 ∧ (∑ i, a i • (e i).val) = x := by
  classical
  have hsum {M : Type u} [AddCommMonoid M] (a : (Fin n → F) → M) :
      (∑ i, a (e i).val) = ∑ y ∈ s, a y :=
    (e.sum_comp (fun j : s => a j.val)).trans (Finset.sum_coe_sort s a)
  constructor
  · rintro ⟨a, hpos, htotal, hx⟩
    refine ⟨fun i => a (e i).val, fun i => hpos _ (e i).property, (hsum a).trans htotal, ?_⟩
    rw [hsum (fun y => a y • y)]
    exact hx
  · rintro ⟨a, hpos, htotal, hx⟩
    let b (y : Fin n → F) := if hy : y ∈ s then a (e.symm ⟨y, hy⟩) else 0
    have hb (i) : b (e i).val = a i := by simp [b, (e i).property]
    refine ⟨b, fun y hy => by simpa [b, hy] using hpos (e.symm ⟨y, hy⟩), ?_, ?_⟩
    · rw [← hsum b]
      simpa only [hb] using htotal
    · rw [← hsum (fun y => b y • y)]
      simpa only [hb] using hx

private theorem intrinsicDimension_openSimplex (ho : IsOMinimal E)
    {n : ℕ} {s : Finset (Fin n → F)} (hs : s.Nonempty)
    (hi : AffineIndependent F ((↑) : s → (Fin n → F))) :
    intrinsicDimension E (openSimplex s) = (s.card - 1 : ℕ) := by
  classical
  let d := s.card - 1
  have hc : s.card = d + 1 := by
    have := hs.card_pos
    dsimp [d]
    omega
  let e : Fin (d + 1) ≃ s := (Finset.equivFinOfCardEq hc).symm
  let a (x : Fin d → F) : Fin (d + 1) → F := Fin.cons (1 - ∑ i, x i) x
  let vertex (i : Fin (d + 1)) : Fin n → F := (e i).val
  let f (x : Fin d → F) := ∑ i, a x i • vertex i
  have hsum (x) : (∑ i, a x i) = 1 := by simp [a, Fin.sum_univ_succ]
  have ha (i : Fin (d + 1)) : ScalarDefinable E (fun x => a x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact scalar_sub (scalar_const 1) (scalar_sum' Finset.univ (fun j _ => scalar_coord j))
    · exact scalar_coord j
  have hf : DefinableMap E (fun x : weightDomain F d => f x.val) := by
    apply definable_restrict_map (weightDomain_definable d)
    intro j
    simpa only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (scalar_sum' Finset.univ (fun i _ => scalar_mul (ha i) (scalar_const (vertex i j))))
  have hmem (x : weightDomain F d) : f x.val ∈ openSimplex s := by
    refine (mem_openSimplex_weights e _).mpr ⟨a x.val, ?_, hsum _, rfl⟩
    refine Fin.cases ?_ (fun j => x.property.1 j)
    exact sub_pos.mpr x.property.2
  let g (x : weightDomain F d) : openSimplex s := ⟨f x.val, hmem x⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      have hv : AffineIndependent F vertex := hi.comp_embedding e.toEmbedding
      have heq : Finset.univ.affineCombination F vertex (a x.val) =
          Finset.univ.affineCombination F vertex (a y.val) := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ (hsum _),
          Finset.affineCombination_eq_linear_combination _ _ _ (hsum _)]
        exact congrArg Subtype.val hxy
      exact Subtype.ext (funext fun j =>
        (hv.affineCombination_eq_iff_eq (hsum _) (hsum _)).mp heq j.succ (Finset.mem_univ _))
    · intro y
      obtain ⟨b, hb, htotal, hy⟩ := (mem_openSimplex_weights e y.val).mp y.property
      let x : Fin d → F := fun i => b i.succ
      have hfirst : 1 - (∑ i, x i) = b 0 := by
        rw [Fin.sum_univ_succ] at htotal
        change b 0 + (∑ i, x i) = 1 at htotal
        exact (sub_eq_iff_eq_add).2 htotal.symm
      have hx : x ∈ weightDomain F d := ⟨fun i => hb i.succ, sub_pos.mp (by
        rw [hfirst]
        exact hb 0)⟩
      have hax : a x = b := funext (Fin.cases hfirst (fun _ => rfl))
      exact ⟨⟨x, hx⟩, Subtype.ext (by change f x = y.val; simpa only [f, hax] using hy)⟩
  have hdim : intrinsicDimension E (weightDomain F d) = (d : WithBot ℕ) :=
    (intrinsic_dimension_full_iff_interior E ho (weightDomain_definable d)).2
      (by simpa only [(weightDomain_open d).interior_eq] using weightDomain_nonempty (F := F) d)
  rw [← intrinsic_dimension_bijection E (Equiv.ofBijective g hg) hf]
  exact hdim

end BarycentricCoordinates

private theorem intrinsicDimension_realization [IsRealClosed ℝ]
    {E : Expansion.{0,v,w} ℝ} (ho : IsOMinimal E)
    {n : ℕ} (K : FiniteSimplicialComplex ℝ n) (hne : K.realization.Nonempty) :
    intrinsicDimension E K.realization = (maxFaceDimension K : WithBot ℕ) := by
  classical
  let S := openSimplex '' K.faces
  have hU : ⋃₀ S = K.realization := by
    rw [← K.openFaceUnion_faces]
    ext x
    simp [S, openFaceUnion, Specs.JointGeometry.GEO13_Complexes.openFaceUnion]
  have hfinite : S.Finite := K.finite_faces.image _
  have hdef : ∀ X ∈ S, Definable E X := by
    rintro _ ⟨s, _, rfl⟩
    exact dOpenSimplex s
  have hdim {s} (hs : s ∈ K.faces) :
      intrinsicDimension E (openSimplex s) = ((s.card - 1 : ℕ) : WithBot ℕ) :=
    intrinsicDimension_openSimplex ho (K.toSimplicialComplex.nonempty_of_mem_faces hs)
      (K.toSimplicialComplex.indep hs)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t, ht, hmax⟩ := K.finite_faces.toFinset.exists_max_image (fun t => t.card - 1)
    ⟨s, K.finite_faces.mem_toFinset.mpr hs⟩
  have hmaxEq : maxFaceDimension K = t.card - 1 :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun s => s.card - 1) ht)
  rw [← hU, intrinsic_dimension_finite_union E ho S hfinite hdef]
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rw [hdim hr, hmaxEq]
    exact WithBot.coe_le_coe.mpr (hmax _ (K.finite_faces.mem_toFinset.mpr hr))
  · rw [hmaxEq, ← hdim (K.finite_faces.mem_toFinset.mp ht)]
    exact le_csSup (hfinite.image _).bddAbove
      ⟨openSimplex t, ⟨t, K.finite_faces.mem_toFinset.mp ht, rfl⟩, rfl⟩

private theorem realCoordinateTopology (n : ℕ) :
    Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n =
      (inferInstance : TopologicalSpace (Fin n → ℝ)) := by
  change @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => Preorder.topology ℝ) =
    @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => inferInstance)
  rw [← OrderTopology.topology_eq_generate_intervals (α := ℝ)]

private def realHomeomorph {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (e : CoordinateHomeomorph A B) : A ≃ₜ B := by
  change @Homeomorph A B
    (TopologicalSpace.induced Subtype.val (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n))
    (TopologicalSpace.induced Subtype.val (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ m))
    at e
  rw [realCoordinateTopology n, realCoordinateTopology m] at e
  exact e

/-- The intrinsic semialgebraic dimension agrees with Lebesgue covering dimension. -/
theorem compact_semialgebraic_dimension : realDimensionStatement := by
  have hℝ : IsRealClosed ℝ := by
    apply IsRealClosed.of_linearOrderedField
    · intro x hx
      use Real.sqrt x
      rw [Real.mul_self_sqrt hx]
    · exact fun {p} hp => D07.Appendix.RealOddExtensions.odd_polynomial_has_real_zero p hp
  refine ⟨hℝ, ?_⟩
  let _ : IsRealClosed ℝ := hℝ
  intro n A hA hcompact hne
  let E := pureExpansion ℝ
  have ho : IsOMinimal E := JointGeometry.GEO13_Pure.pureIsOMinimal ℝ
  have hd : Definable E A := (JointGeometry.GEO13_Pure.definableIffSemialgebraic A).mpr hA
  have hc : @IsClosed _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n) A := by
    rw [realCoordinateTopology]
    exact hcompact.isClosed
  obtain ⟨b, hb⟩ := hcompact.isBounded.exists_norm_le
  have hb' : ∃ b : ℝ, ∀ x ∈ A, ∀ j, |x j| ≤ b :=
    ⟨b, fun x hx j => (norm_le_pi_norm x j).trans (hb x hx)⟩
  obtain ⟨K, _, e, he, _⟩ := compatible_closed_triangulation E ho A
    (fun i : Fin 0 => Fin.elim0 i) hd hc hb' (fun i => Fin.elim0 i)
  let h := realHomeomorph e
  have hK : K.realization.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(h.symm ⟨x, hx⟩).val, (h.symm ⟨x, hx⟩).property⟩
  let _ : Nonempty K.realization := hK.to_subtype
  let _ : CompactSpace K.realization := isCompact_iff_compactSpace.mp
    (Specs.JointGeometry.CoverComplex.realization_isCompact K)
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hcompact
  let _ : Nonempty A := hne.to_subtype
  refine ⟨maxFaceDimension K, ?_, ?_⟩
  · have hdim : intrinsicDimension E K.realization = intrinsicDimension E A := by
      let _ : TopologicalSpace (Fin n → ℝ) :=
        Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n
      exact intrinsic_dimension_bijection E e.toEquiv he
    exact hdim.symm.trans (intrinsicDimension_realization ho K hK)
  · change JointGeometry.coveringDimension A = _
    rw [← coveringDimension_homeomorph h]
    exact coveringDimension_realization K

end JointGeometry.GEO13_C04_05
