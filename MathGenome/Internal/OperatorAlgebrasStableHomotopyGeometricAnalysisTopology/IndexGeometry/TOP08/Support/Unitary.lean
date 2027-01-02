import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Unitary

noncomputable section
namespace IndexGeometry.TOP08
universe u
namespace Surgery
abbrev finiteSU : Unitary.Expected.finiteSUType.{u} := @Unitary.finiteSU.{u}
abbrev planeOrder : Unitary.Expected.planeOrderType := @Unitary.planeOrder
abbrev stabilize : Unitary.Expected.stabilizeType.{u} := @Unitary.stabilize.{u}
abbrev SU : Unitary.Expected.SUType.{u} := @Unitary.SU.{u}
abbrev toSU : Unitary.Expected.toSUType.{u} := @Unitary.toSU.{u}
abbrev formation : Unitary.Expected.formationType.{u} := @Unitary.formation.{u}
abbrev simpleStabilizer : Unitary.Expected.simpleStabilizerType.{u} := @Unitary.simpleStabilizer.{u}
abbrev interchange : Unitary.Expected.interchangeType.{u} := @Unitary.interchange.{u}
abbrev RU : Unitary.Expected.RUType.{u} := @Unitary.RU.{u}
end Surgery

namespace Unitary
open Quadratic KTheoryFoundations
open scoped Matrix
variable {G : Type u} [Group G] {k n : ℕ}

private theorem bar_one : bar (1 : Lambda G) = 1 := by
  change bar (MonoidAlgebra.single (1 : G) (1 : ℤ)) = MonoidAlgebra.single 1 1
  rw [bar_single, inv_one]

private theorem cross_left (i : Fin n) (x : Columns G (n+n)) :
    crossTerm (meridian G n i) x = x (Fin.natAdd n i) := by
  simp [crossTerm, meridian, unitColumn, Pi.single_apply, apply_ite bar, bar_one]

private theorem cross_right (i : Fin n) (x : Columns G (n+n)) :
    crossTerm x (meridian G n i) = 0 := by
  have h (j : Fin n) : Fin.natAdd n j ≠ Fin.castAdd n i := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  simp only [crossTerm, meridian, unitColumn, Pi.single_apply, ite_eq_right (h _), mul_zero, Finset.sum_const_zero]

theorem image_based (A : finiteSU G k n) :
    BasedLagrangian (hyperbolic G k n) (formation A).2 := by
  obtain ⟨hs,hp,hq⟩ : SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val :=
    A.property
  refine ⟨fun i j => ?_, fun i => ?_, A.val, hs, fun i r => ?_, fun i j => ?_⟩
  · simp only [formation, hp]
    simp [hyperbolic, cross_right]
  · simp only [formation, hq]
    simp [hyperbolic, cross_right]
  · simp [formation, meridian, unitColumn]
  · have h := hp (meridian G n i) (unitColumn G (Fin.natAdd n j))
    rw [show A.val.val *ᵥ unitColumn G (Fin.natAdd n j) =
        fun r => A.val.val r (Fin.natAdd n j) from Matrix.mulVec_single_one _ _] at h
    change (hyperbolic G k n).pairing (A.val.val *ᵥ meridian G n i) _ = _
    rw [h]
    simp [hyperbolic, cross_right, cross_left, unitColumn, Pi.single_apply]

theorem formation_based (A : finiteSU G k n) :
    BasedLagrangian (hyperbolic G k n) (formation A).1 ∧
    BasedLagrangian (hyperbolic G k n) (formation A).2 := by
  refine ⟨?_, image_based A⟩
  simpa [formation] using image_based (1 : finiteSU G k n)

private def rotation (G : Type u) [Group G] : FiniteGL (Lambda G) 2 :=
  finiteTransvection 0 1 (by decide) 1 * finiteTransvection 1 0 (by decide) (-1) *
    finiteTransvection 0 1 (by decide) 1

private theorem rotation_simple : Simple (rotation G) := by
  have h : StableGL.ofFinite 2 (rotation G) ∈ ElementarySubgroup (Lambda G) := by
    rw [elementarySubgroup_eq_iSup]
    apply le_iSup (fun n => (FiniteElementarySubgroup (Lambda G) n).map (StableGL.ofFinite n)) 2
    exact Subgroup.mem_map.mpr ⟨rotation G, mul_mem
      (mul_mem (finiteTransvection_mem _ _ _ _) (finiteTransvection_mem _ _ _ _))
      (finiteTransvection_mem _ _ _ _), rfl⟩
  have e : KOne.of (StableGL.ofFinite 2 (rotation G)) = 1 := by
    apply (KOne.equivElementaryQuotient (Lambda G)).injective
    rw [KOne.equivElementaryQuotient_of, map_one, QuotientGroup.eq_one_iff]
    exact h
  unfold Simple Wh.ofStable
  rw [e, map_one]
  rfl

private theorem rotation_val : (rotation G).val = !![0, 1; -1, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]

private theorem swap_simple (G : Type u) [Group G] (k : ℕ) :
    ∃ A : FiniteGL (Lambda G) 2, Simple A ∧ A.val = interchange G k := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · have he : epsilon G k = 1 := by
      simpa [epsilon] using congrArg (Int.castRingHom (Lambda G)) h
    refine ⟨rotation G * WhiteheadGroup.signedBasisChange G 0 (-1,1), ?_, ?_⟩
    · unfold Simple Wh.ofStable
      rw [WhiteheadGroup.mk_mul_signedBasisChange]
      exact rotation_simple
    · have hneg : MonoidAlgebra.single (1 : G) (-1 : ℤ) = -(1 : Lambda G) := by
        rw [MonoidAlgebra.single_neg]
        rfl
      apply Matrix.ext
      intro i j
      rw [WhiteheadGroup.mul_signedBasisChange_apply, rotation_val]
      fin_cases i <;> fin_cases j <;> simp [interchange, he, hneg]
  · have he : epsilon G k = -1 := by
      simpa [epsilon] using congrArg (Int.castRingHom (Lambda G)) h
    exact ⟨rotation G, rotation_simple, by rw [rotation_val, interchange, he]⟩

private theorem swap_cross (x y : Columns G (1+1)) :
    crossTerm (n := 1) (interchange G k *ᵥ x) (interchange G k *ᵥ y) =
      epsilon G k * bar (crossTerm y x) := by
  have h0 : Fin.castAdd 1 (0 : Fin 1) = 0 := rfl
  have h1 : Fin.natAdd 1 (0 : Fin 1) = 1 := rfl
  simp only [crossTerm, Fin.sum_univ_one, h0, h1, bar_mul, bar_bar]
  change bar ((interchange G k *ᵥ x) 0) * ((interchange G k *ᵥ y) 1) =
    epsilon G k * (bar (x 1) * y 0)
  rcases neg_one_pow_eq_or (Lambda G) k with h | h <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, interchange, epsilon, h]

theorem interchange_mem (G : Type u) [Group G] (k : ℕ) :
    ∃ A : finiteSU G k 1, A.val.val = interchange G k ∧ toSU A ∈ RU G k := by
  obtain ⟨A, hs, ha⟩ := swap_simple G k
  have hu : A ∈ finiteSU G k 1 := by
    refine ⟨hs, fun x y => ?_, fun x => ?_⟩
    · simp only [hyperbolic, ha]
      rw [swap_cross (k := k) x y, swap_cross (k := k) y x]
      rcases neg_one_pow_eq_or (Lambda G) k with h | h <;>
        simp [epsilon, h, add_comm]
    · simp only [hyperbolic, ha]
      rw [swap_cross (k := k) x x]
      symm
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure ⟨crossTerm x x, rfl⟩)
  exact ⟨⟨A, hu⟩, ha, Subgroup.subset_closure (Or.inr ⟨⟨A, hu⟩, ha, rfl⟩)⟩

theorem planeOrder_meridian (i : Fin n) :
    (planeOrder n (Fin.castAdd n i)).val = 2 * i.val := by
  simp only [planeOrder, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  change 0 + 2 * i.val = _
  exact Nat.zero_add _

theorem planeOrder_longitude (i : Fin n) :
    (planeOrder n (Fin.natAdd n i)).val = 1 + 2 * i.val := by
  simp only [planeOrder, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

def byPlanes (A : finiteSU G k n) : FiniteGL (Lambda G) (n+n) :=
  Units.map (Matrix.reindexRingEquiv (Lambda G) (planeOrder n)).toMonoidHom A.val

theorem toSU_eq_iff {m : ℕ} (A : finiteSU G k n) (B : finiteSU G k m) :
    toSU A = toSU B ↔
      ∃ (r : ℕ) (hn : n+n ≤ r+r) (hm : m+m ≤ r+r),
        blockGL hn (byPlanes A) = blockGL hm (byPlanes B) := by
  rw [Subtype.ext_iff]
  change StableGL.ofFinite _ (byPlanes A) = StableGL.ofFinite _ (byPlanes B) ↔ _
  constructor
  · intro h
    refine ⟨n+m, by omega, by omega, StableGL.ofFinite_injective _ ?_⟩
    rwa [StableGL.ofFinite_blockGL, StableGL.ofFinite_blockGL]
  · rintro ⟨r, hn, hm, h⟩
    exact (StableGL.ofFinite_eq_iff _ _).mpr ⟨r+r, hn, hm, h⟩

end Unitary
end IndexGeometry.TOP08
