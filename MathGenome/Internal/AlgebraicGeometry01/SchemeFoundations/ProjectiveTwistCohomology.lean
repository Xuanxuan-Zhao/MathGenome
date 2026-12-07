import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.ChartModules

noncomputable section

universe u

namespace SchemeFoundations.ProjectiveTwistCohomology

open private complexCoordinatesEquiv complexCoordinates complexCoordinates_on_tuple
  complexCoordinates_differential_at_tuple tupleAt tupleIndices_tupleAt twistCoefficients
  faceSign position from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

variable {A : CommRingCat.{u}} {n : ℕ} {d : ℤ}

private abbrev K (A : CommRingCat.{u}) (n : ℕ) (d : ℤ) := LaurentComplex A n d

private abbrev coord (q : ℕ) :
    (K A n d).X q ≃ₗ[A] laurentCochains A (Index n) d (q + 1) :=
  complexCoordinatesEquiv d q

private theorem coord_at_tuple (q : ℕ) (x : (K A n d).X q) (t : Fin (q + 1) ↪o J.{u} n)
    (a : Exponent n d) :
    (coord q x).val (tupleIndices t) a = laurentCoefficient A n d q x t a := by
  exact congrArg (fun f : Exponent n d →₀ A => f a) (complexCoordinates_on_tuple d q x t)

private theorem coord_differential (q : ℕ) (x : (K A n d).X q) (s : Finset (Index n))
    (a : Exponent n d) :
    (coord (q + 1) ((K A n d).d q (q + 1) x)).val s a =
      monomialDifferential (fun t => (coord q x).val t a) s := by
  classical
  by_cases hs : s.card = q + 2
  · have h := complexCoordinates_differential_at_tuple d q x (tupleAt s hs) a
    rw [tupleIndices_tupleAt] at h
    exact h
  · rw [(coord (q + 1) ((K A n d).d q (q + 1) x)).property s a (Or.inl hs)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have h : (s.erase i).card ≠ q + 1 := by have := Finset.card_erase_add_one hi; omega
    dsimp only
    rw [(coord q x).property _ _ (Or.inl h), mul_zero]

private theorem coord_closed (q : ℕ) (x : (K A n d).X q)
    (h : (K A n d).d q (q + 1) x = 0) (a : Exponent n d) :
    monomialDifferential (fun s => (coord q x).val s a) = 0 := by
  funext s
  rw [← coord_differential, h, map_zero]
  rfl

private theorem cochain_closed (q : ℕ) (x : (K A n d).X q)
    (h : ∀ (s : Finset (Index n)) (a : Exponent n d),
      monomialDifferential (fun t => (coord q x).val t a) s = 0) :
    (K A n d).d q (q + 1) x = 0 := by
  apply (coord (q + 1)).injective
  apply Subtype.ext
  funext s
  ext a
  rw [coord_differential, h, map_zero]
  rfl

private theorem negative_univ (a : Exponent n d) :
    negativeSupport a = Finset.univ ↔ ∀ i, a.val i < 0 := by
  simp only [negativeSupport, Finset.filter_eq_self, Finset.mem_univ, true_implies]

private theorem negative_empty (a : Exponent n d) :
    negativeSupport a = ∅ ↔ ∀ i, 0 ≤ a.val i := by
  simp only [negativeSupport, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_lt]

private theorem card_index : (Finset.univ : Finset (Index n)).card = n + 1 := by
  simp [Index]

/-- A cocycle of positive degree with no full-negative coefficients is a boundary.
The primitive is supported on the union of the finitely many input supports. -/
private theorem positive_boundary (q : ℕ) (x : (K A n d).X (q + 1))
    (hx : (K A n d).d (q + 1) (q + 2) x = 0)
    (hfull : ∀ s (a : Exponent n d), negativeSupport a = Finset.univ →
      (coord (q + 1) x).val s a = 0) :
    ∃ y : (K A n d).X q, (K A n d).d q (q + 1) y = x := by
  classical
  let f := (coord (q + 1) x).val
  have hasPivot (a : Exponent n d) (ha : negativeSupport a ≠ Finset.univ) :
      ∃ i, i ∉ negativeSupport a := by
    by_contra! h
    exact ha (Finset.eq_univ_of_forall h)
  choose pivot hp using hasPivot
  let S : Finset (Exponent n d) := Finset.univ.biUnion fun s => (f s).support
  have hz (a : Exponent n d) (ha : a ∉ S) (s : Finset (Index n)) : f s a = 0 :=
    Finsupp.notMem_support_iff.mp fun hs => ha (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hs⟩)
  let g (s : Finset (Index n)) (a : Exponent n d) : A :=
    if ha : negativeSupport a ≠ Finset.univ then
      monomialCone (pivot a ha) (fun t => f t a) s
    else 0
  let b (s : Finset (Index n)) : Exponent n d →₀ A :=
    Finsupp.onFinset S (g s) (fun a ha => by
      by_contra hn
      exact ha (by simp [g, monomialCone, hz a hn]))
  have hb (s : Finset (Index n)) (a : Exponent n d) :
      b s a = g s a := rfl
  have hbmem : b ∈ laurentCochains A (Index n) d (q + 1) := by
    intro s a hs
    rw [hb]
    by_cases ha : negativeSupport a ≠ Finset.univ
    · simp only [g, dite_eq_left ha]
      rcases hs with hcard | hsub
      · by_cases hi : pivot a ha ∈ s
        · simp [monomialCone, hi]
        · have hn : (insert (pivot a ha) s).card ≠ q + 2 := by
            rw [Finset.card_insert_of_notMem hi]
            omega
          have hzero : f (insert (pivot a ha) s) a = 0 := (coord (q + 1) x).property _ a (Or.inl hn)
          simp [monomialCone, hi, hzero]
      · exact monomialCone_eq_zero_of_not_subset _ (hp a ha) _
          (fun w hw => (coord (q + 1) x).property w a (Or.inr hw)) s hsub
    · simp [g, ha]
  refine ⟨(coord q).symm ⟨b, hbmem⟩, ?_⟩
  apply (coord (q + 1)).injective
  apply Subtype.ext
  funext s
  ext a
  rw [coord_differential, LinearEquiv.apply_symm_apply]
  change monomialDifferential (fun t => b t a) s = f s a
  simp only [hb]
  by_cases ha : negativeSupport a ≠ Finset.univ
  · simp only [g, dite_eq_left ha]
    have h := monomialDifferential_cone (pivot a ha) (fun t => f t a) s
    rw [coord_closed (q + 1) x hx a] at h
    have hz : monomialCone (pivot a ha) (0 : Finset (Index n) → A) s = 0 := by simp [monomialCone]
    rwa [hz, add_zero] at h
  · have he : negativeSupport a = Finset.univ := not_not.mp ha
    have hz : f s a = 0 := hfull s a he
    simp [g, ha, monomialDifferential, hz]

private theorem singleton_constant (x : (K A n d).X 0)
    (hx : (K A n d).d 0 1 x = 0) (a : Exponent n d) (i j : Index n) :
    (coord 0 x).val {i} a = (coord 0 x).val {j} a := by
  classical
  let f := fun s => (coord 0 x).val s a
  have h := monomialDifferential_cone j f {i}
  rw [coord_closed 0 x hx a] at h
  simpa [monomialDifferential, monomialCone, faceSign, position, Finset.filter_singleton, f] using h.symm

private theorem singleton_forbidden (hn : n ≠ 0) (x : (K A n d).X 0)
    (hx : (K A n d).d 0 1 x = 0) (a : Exponent n d) (ha : ¬ ∀ i, 0 ≤ a.val i)
    (i : Index n) : (coord 0 x).val {i} a = 0 := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp ha
  have hneg : j ∈ negativeSupport a := by simp [negativeSupport, lt_of_not_ge hj]
  let k : Index n := if j = 0 then ⟨1, by omega⟩ else 0
  have hk : k ≠ j := by
    by_cases hj : j = 0
    · subst j
      simp [k, Index]
    · simp [k, hj, Ne.symm hj]
  rw [singleton_constant x hx a i k]
  exact (coord 0 x).property {k} a (Or.inr fun h => hk ((Finset.mem_singleton.mp (h hneg)).symm))

private abbrev PredLower (n : ℕ) (d : ℤ) : Set (Exponent n d) :=
  {a | n = 0 ∨ ∀ i, 0 ≤ a.val i}

private abbrev PredUpper (n : ℕ) (d : ℤ) : Set (Exponent n d) :=
  {a | n = 0 ∨ ∀ i, a.val i < 0}

private theorem embed_coeff {ι : Type*} {P : Set ι} (f : P →₀ A) (a : ι) [Decidable (a ∈ P)] :
    Finsupp.embDomain (Function.Embedding.subtype (· ∈ P)) f a =
      if h : a ∈ P then f ⟨a, h⟩ else 0 := by
  by_cases ha : a ∈ P
  · exact (Finsupp.embDomain_apply_self _ f ⟨a, ha⟩).trans (by rw [dite_eq_left ha])
  · rw [dite_eq_right ha]
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨b, rfl⟩
    exact ha b.property

private theorem arity_full {s : Finset (Index n)} : s.card = n + 1 ↔ s = Finset.univ := by
  simpa only [Index, Fintype.card_fin] using (Finset.card_eq_iff_eq_univ (s := s))

private theorem dim_zero_subset (a : Exponent 0 d) (s : Finset (Index 0))
    (hs : s.card = 1) : negativeSupport a ⊆ s := by
  have hs' : s = Finset.univ := arity_full.mp hs
  rw [hs']
  exact Finset.subset_univ _

private theorem cycle_closed (q : ℕ) (z : (K A n d).cycles q) :
    (K A n d).d q (q + 1) ((K A n d).iCycles q z) = 0 := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((K A n d).iCycles_d q (q + 1))) z
  exact h

private def cycleOf (q : ℕ) (x : (K A n d).X q) (hx : (K A n d).d q (q + 1) x = 0) :
    (K A n d).cycles q :=
  ((K A n d).sc q).moduleCatCyclesIso.inv
    ⟨x, by
      change ((K A n d).dFrom q).hom x = 0
      rw [(K A n d).dFrom_eq (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl)]
      change ((K A n d).xNextIso _).inv ((K A n d).d q (q + 1) x) = 0
      rw [hx, map_zero]⟩

private theorem iCycles_cycleOf (q : ℕ) (x : (K A n d).X q)
    (hx : (K A n d).d q (q + 1) x = 0) :
    (K A n d).iCycles q (cycleOf q x hx) = x := by
  have h := ((K A n d).sc q).moduleCatCyclesIso_inv_iCycles
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) _

private theorem iCycles_injective (q : ℕ) : Function.Injective ((K A n d).iCycles q) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem homologyπ_surjective (q : ℕ) : Function.Surjective ((K A n d).homologyπ q) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem toCycles_coeff (i j : ℕ) (y : (K A n d).X i) :
    (K A n d).iCycles j ((K A n d).toCycles i j y) = (K A n d).d i j y :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((K A n d).toCycles_i i j)) y

private theorem toCycles_class (i j : ℕ) (y : (K A n d).X i) :
    (K A n d).homologyπ j ((K A n d).toCycles i j y) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((K A n d).toCycles_comp_homologyπ i j)) y

private def descendedBasis {M : Type u} [AddCommGroup M] [Module A M] (q i : ℕ)
    (hi : (ComplexShape.up ℕ).prev q = i) (P : (K A n d).cycles q →ₗ[A] M)
    (Psurj : Function.Surjective P)
    (Pzero : ∀ y, P ((K A n d).toCycles i q y) = 0)
    (Pker : ∀ z, P z = 0 → ∃ y, (K A n d).toCycles i q y = z) :
    (K A n d).homology q ≃ₗ[A] M := by
  let Q := CokernelCofork.ofπ (ModuleCat.ofHom P)
    (show (K A n d).toCycles i q ≫ ModuleCat.ofHom P = 0 from ModuleCat.hom_ext (LinearMap.ext Pzero))
  let h := (K A n d).homologyIsCokernel i q hi
  let E : (K A n d).homology q ⟶ ModuleCat.of A M := h.desc Q
  have hE (z : (K A n d).cycles q) : E ((K A n d).homologyπ q z) = P z := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h.fac Q WalkingParallelPair.one)) z
  refine LinearEquiv.ofBijective E.hom ⟨(LinearMap.ker_eq_bot.mp ?_), ?_⟩
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := homologyπ_surjective q x
    have hz : P z = 0 := (hE z).symm.trans hx
    obtain ⟨y, rfl⟩ := Pker z hz
    exact toCycles_class i q y
  · intro m
    obtain ⟨z, rfl⟩ := Psurj m
    exact ⟨(K A n d).homologyπ q z, hE z⟩

private theorem descendedBasis_coeff {M : Type u} [AddCommGroup M] [Module A M] (q i : ℕ)
    (hi : (ComplexShape.up ℕ).prev q = i) (P : (K A n d).cycles q →ₗ[A] M)
    (Psurj Pzero Pker) (z : (K A n d).cycles q) :
    descendedBasis q i hi P Psurj Pzero Pker ((K A n d).homologyπ q z) = P z := by
  let Q := CokernelCofork.ofπ (ModuleCat.ofHom P)
    (show (K A n d).toCycles i q ≫ ModuleCat.ofHom P = 0 from ModuleCat.hom_ext (LinearMap.ext Pzero))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (((K A n d).homologyIsCokernel i q hi).fac Q WalkingParallelPair.one)) z

private def readCoeffs (q : ℕ) (s : Finset (Index n)) (P : Set (Exponent n d)) :
    (K A n d).cycles q →ₗ[A] P →₀ A :=
  (Finsupp.lsubtypeDomain P).comp ((LinearMap.proj s).comp
    ((laurentCochains A (Index n) d (q + 1)).subtype.comp
      ((coord q).toLinearMap.comp ((K A n d).iCycles q).hom)))

private theorem readCoeffs_apply (q : ℕ) (s : Finset (Index n)) (P : Set (Exponent n d))
    (z : (K A n d).cycles q) (a : P) :
    readCoeffs q s P z a = (coord q ((K A n d).iCycles q z)).val s a.val := rfl

private def lowerRepresentative (f : Lower n d →₀ A) :
    laurentCochains A (Index n) d 1 := by
  classical
  refine ⟨fun s => if s.card = 1 then Finsupp.embDomain (Function.Embedding.subtype (· ∈ PredLower n d)) f else 0, ?_⟩
  intro s a hs
  by_cases h : s.card = 1
  · simp only [ite_eq_left h]
    have hnot : a ∉ PredLower n d := by
      intro ha
      apply (hs.resolve_left (fun h' => h' h))
      obtain rfl | hp := ha
      · exact dim_zero_subset a s h
      · rw [(negative_empty a).mpr hp]
        exact Finset.empty_subset _
    erw [embed_coeff (P := PredLower n d), dite_eq_right hnot]
  · simp [h]

private theorem lowerRep_closed (f : Lower n d →₀ A) :
    (K A n d).d 0 1 ((coord 0).symm (lowerRepresentative f)) = 0 := by
  classical
  apply cochain_closed
  intro s a
  rw [LinearEquiv.apply_symm_apply]
  by_cases hs : s.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
    wlog hlt : i < j generalizing i j
    · have h := this j i hij.symm (by rw [Finset.pair_comm]; exact hs)
        (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
      rwa [Finset.pair_comm] at h
    simp [monomialDifferential, lowerRepresentative, faceSign, position, hij,
      hlt, hlt.not_gt, Finset.erase_insert_of_ne, Finset.erase_eq_of_notMem,
      Finset.filter_insert, Finset.filter_singleton]
  · apply Finset.sum_eq_zero
    intro i hi
    have hn : (s.erase i).card ≠ 1 := by have := Finset.card_erase_add_one hi; omega
    simp [lowerRepresentative, hn]

private theorem lowerRead_surj :
    Function.Surjective (readCoeffs (A := A) 0 {0} (PredLower n d)) := by
  classical
  intro f
  refine ⟨cycleOf 0 ((coord 0).symm (lowerRepresentative f)) (lowerRep_closed f), ?_⟩
  ext a
  rw [readCoeffs_apply, iCycles_cycleOf, LinearEquiv.apply_symm_apply]
  change (if ({0} : Finset (Index n)).card = 1 then
    Finsupp.embDomain (Function.Embedding.subtype (· ∈ PredLower n d)) f else 0) a.val = f a
  rw [ite_eq_left (Finset.card_singleton _)]
  exact Finsupp.embDomain_apply_self _ f a

private theorem lowerRead_kernel (z : (K A n d).cycles 0)
    (hz : readCoeffs 0 {0} (PredLower n d) z = 0) : z = 0 := by
  classical
  apply iCycles_injective 0
  apply (coord 0).injective
  apply Subtype.ext
  funext s
  ext a
  rw [map_zero, map_zero]
  by_cases hs : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    by_cases ha : a ∈ PredLower n d
    · rw [singleton_constant _ (cycle_closed 0 z) a i 0]
      exact DFunLike.congr_fun hz ⟨a, ha⟩
    · exact singleton_forbidden (fun h => ha (Or.inl h)) _ (cycle_closed 0 z) a
        (fun h => ha (Or.inr h)) i
  · exact (coord 0 ((K A n d).iCycles 0 z)).property s a (Or.inl hs)

private theorem zero_d : (K A n d).d 0 0 = 0 :=
  (K A n d).shape _ _ (by decide)

private theorem lowerRead_boundary (x : (K A n d).X 0) :
    readCoeffs 0 {0} (PredLower n d) ((K A n d).toCycles 0 0 x) = 0 := by
  ext a
  rw [readCoeffs_apply, toCycles_coeff, zero_d]
  simp

private def lowerBasis : (K A n d).homology 0 ≃ₗ[A] (Lower n d →₀ A) :=
  descendedBasis 0 0 CochainComplex.prev_nat_zero (readCoeffs 0 {0} (PredLower n d))
    lowerRead_surj lowerRead_boundary (fun z hz => ⟨0, by rw [lowerRead_kernel z hz, map_zero]⟩)

private theorem lowerBasis_coeff (z : (K A n d).cycles 0) (t : Fin 1 ↪o J.{u} n)
    (a : Lower n d) :
    lowerBasis ((K A n d).homologyπ 0 z) a =
      laurentCoefficient A n d 0 ((K A n d).iCycles 0 z) t a.val := by
  erw [lowerBasis, descendedBasis_coeff, readCoeffs_apply, ← coord_at_tuple]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (card_tupleIndices t)
  rw [hi]
  exact singleton_constant _ (cycle_closed 0 z) _ 0 i

private def upperRepresentative (f : Upper n d →₀ A) :
    laurentCochains A (Index n) d (n + 1) := by
  classical
  refine ⟨fun s => if s = Finset.univ then
    Finsupp.embDomain (Function.Embedding.subtype (· ∈ PredUpper n d)) f else 0, ?_⟩
  intro s a hs
  have hn : s ≠ Finset.univ := by
    rintro rfl
    exact hs.elim (fun h => h card_index) (fun h => h (Finset.subset_univ _))
  simp [hn]

private theorem upperRep_coeff (f : Upper n d →₀ A) (s : Finset (Index n)) (a : Exponent n d)
    (hs : s = Finset.univ) :
    (upperRepresentative f).val s a = if h : n = 0 ∨ ∀ i, a.val i < 0 then f ⟨a, h⟩ else 0 := by
  classical
  subst s
  change (if (Finset.univ : Finset (Index n)) = Finset.univ then
    Finsupp.embDomain (Function.Embedding.subtype (· ∈ PredUpper n d)) f else 0) a = _
  rw [ite_eq_left rfl]
  exact embed_coeff (P := PredUpper n d) f a

private theorem above_cochain_zero {q : ℕ} (hq : n < q) :
    ∀ x : (K A n d).X q, x = 0 := by
  intro x
  apply (coord q).injective
  rw [map_zero]
  apply Subtype.ext
  funext s
  ext a
  have hc := s.card_le_univ
  simp only [Index, Fintype.card_fin] at hc
  exact (coord q x).property s a (Or.inl (by omega))

private def upperCycle (f : Upper n d →₀ A) : (K A n d).cycles n :=
  cycleOf n ((coord n).symm (upperRepresentative f)) (above_cochain_zero (Nat.lt_succ_self n) _)

private theorem upperCycle_coeff (f : Upper n d →₀ A)
    (s : Finset (Index n)) (a : Exponent n d) (hs : s = Finset.univ) :
    (coord n ((K A n d).iCycles n (upperCycle f))).val s a =
      if h : n = 0 ∨ ∀ i, a.val i < 0 then f ⟨a, h⟩ else 0 := by
  classical
  rw [upperCycle, iCycles_cycleOf, LinearEquiv.apply_symm_apply]
  exact upperRep_coeff f s a hs

private theorem upperRead_surj :
    Function.Surjective (readCoeffs (A := A) n Finset.univ (PredUpper n d)) := by
  classical
  intro f
  refine ⟨upperCycle f, ?_⟩
  ext a
  erw [readCoeffs_apply, upperCycle_coeff f _ _ rfl]
  exact dite_eq_left a.property

private theorem upperRead_boundary_succ (q : ℕ) (y : (K A (q + 1) d).X q) :
    readCoeffs (q + 1) Finset.univ (PredUpper (q + 1) d) ((K A (q + 1) d).toCycles q (q + 1) y) = 0 := by
  classical
  ext a
  rw [readCoeffs_apply, toCycles_coeff, coord_differential, Finsupp.zero_apply]
  have ha : negativeSupport a.val = Finset.univ :=
    (negative_univ a.val).mpr (a.property.resolve_left (Nat.succ_ne_zero _))
  apply Finset.sum_eq_zero
  intro i hi
  change faceSign A Finset.univ i * (coord q y).val (Finset.univ.erase i) a.val = 0
  have hn : ¬ negativeSupport a.val ⊆ Finset.univ.erase i := by
    rw [ha]
    exact fun h => Finset.notMem_erase _ _ (h hi)
  rw [(coord q y).property _ _ (Or.inr hn), mul_zero]

private theorem upperRead_boundary (y : (K A n d).X (n - 1)) :
    readCoeffs n Finset.univ (PredUpper n d) ((K A n d).toCycles (n - 1) n y) = 0 := by
  cases n with
  | zero =>
    ext a
    rw [readCoeffs_apply, toCycles_coeff, zero_d]
    simp
  | succ q => exact upperRead_boundary_succ q y

private theorem upperRead_kernel (z : (K A n d).cycles n)
    (hz : readCoeffs n Finset.univ (PredUpper n d) z = 0) :
    ∃ y, (K A n d).toCycles (n - 1) n y = z := by
  classical
  have hread (a : PredUpper n d) :
      (coord n ((K A n d).iCycles n z)).val Finset.univ a.val = 0 :=
    DFunLike.congr_fun hz a
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    apply iCycles_injective 0
    apply (coord 0).injective
    rw [map_zero, map_zero, map_zero]
    apply Subtype.ext
    funext s
    ext a
    by_cases hs : s.card = 1
    · rw [arity_full.mp hs]
      exact (hread ⟨a, Or.inl rfl⟩).symm
    · exact ((coord 0 ((K A 0 d).iCycles 0 z)).property s a (Or.inl hs)).symm
  | succ q =>
    obtain ⟨y, hy⟩ := positive_boundary q _ (cycle_closed (q + 1) z) (fun s a ha => by
      by_cases hs : s.card = q + 2
      · rw [arity_full.mp hs]
        exact hread ⟨a, Or.inr ((negative_univ a).mp ha)⟩
      · exact (coord (q + 1) ((K A (q + 1) d).iCycles (q + 1) z)).property s a (Or.inl hs))
    exact ⟨y, iCycles_injective (q + 1) ((toCycles_coeff q (q + 1) y).trans hy)⟩

private def upperBasis : (K A n d).homology n ≃ₗ[A] (Upper n d →₀ A) :=
  descendedBasis n (n - 1) (by cases n <;> simp) (readCoeffs n Finset.univ (PredUpper n d))
    upperRead_surj upperRead_boundary upperRead_kernel

private theorem upperBasis_coeff (z : (K A n d).cycles n) (t : Fin (n + 1) ↪o J.{u} n)
    (a : Upper n d) :
    upperBasis ((K A n d).homologyπ n z) a =
      laurentCoefficient A n d n ((K A n d).iCycles n z) t a.val := by
  erw [upperBasis, descendedBasis_coeff, readCoeffs_apply, ← coord_at_tuple,
    arity_full.mp (card_tupleIndices t)]

private theorem between_vanishes (q : ℕ) (h0 : q ≠ 0) (hn : q ≠ n) :
    IsZero ((K A n d).homology q) := by
  classical
  cases q with
  | zero => exact (h0 rfl).elim
  | succ q =>
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply subsingleton_of_forall_eq 0
    intro h
    obtain ⟨z, rfl⟩ := homologyπ_surjective (q + 1) h
    obtain ⟨y, hy⟩ := positive_boundary q _ (cycle_closed (q + 1) z) (fun s a ha => by
      apply (coord (q + 1) ((K A n d).iCycles (q + 1) z)).property
      by_cases hcard : s.card = q + 2
      · right
        rw [ha]
        intro hsub
        have he := Finset.Subset.antisymm hsub (Finset.subset_univ _)
        rw [← he, card_index] at hcard
        exact hn (by omega)
      · exact Or.inl hcard)
    have hz := iCycles_injective (q + 1) ((toCycles_coeff q (q + 1) y).trans hy)
    rw [← hz, toCycles_class]

theorem laurentCalculation : LaurentStatement.{u} := by
  classical
  intro A n d
  refine ⟨⟨lowerBasis, upperBasis, lowerBasis_coeff, upperBasis_coeff, ?_, between_vanishes⟩⟩
  intro f
  refine ⟨upperCycle f, ?_, ?_⟩
  · exact descendedBasis_coeff n (n - 1) _ _ _ _ _ _ |>.trans (by
      ext a
      erw [readCoeffs_apply, upperCycle_coeff f _ _ rfl]
      exact dite_eq_left a.property)
  · intro t a
    rw [← coord_at_tuple]
    exact upperCycle_coeff f _ a (arity_full.mp (card_tupleIndices t))

section CoefficientPairing

private def complementEquiv (n : ℕ) (d e : ℤ) (h : d + e = traceDegree n) :
    Lower n d ≃ Upper n e where
  toFun a := ⟨⟨fun i => -1 - a.val.val i, by
    rw [Finset.sum_sub_distrib, a.val.property]
    have hsum : (∑ _ : Index n, (-1 : ℤ)) = traceDegree n := by simp [Index, traceDegree]
    omega⟩, a.property.imp_right (fun ha i => by change -1 - a.val.val i < 0; have := ha i; omega)⟩
  invFun b := ⟨⟨fun i => -1 - b.val.val i, by
    rw [Finset.sum_sub_distrib, b.val.property]
    have hsum : (∑ _ : Index n, (-1 : ℤ)) = traceDegree n := by simp [Index, traceDegree]
    omega⟩, b.property.imp_right (fun hb i => by change 0 ≤ -1 - b.val.val i; have := hb i; omega)⟩
  left_inv a := Subtype.ext (Subtype.ext (funext fun i => by change -1 - (-1 - a.val.val i) = _; omega))
  right_inv b := Subtype.ext (Subtype.ext (funext fun i => by change -1 - (-1 - b.val.val i) = _; omega))

private theorem lower_finite : Finite (Lower n d) := by
  classical
  by_cases hn : n = 0
  · subst n
    have : Subsingleton (Exponent 0 d) := ⟨fun a b => by
      apply Subtype.ext
      funext i
      have ha : a.val 0 = d := by simpa [Index] using a.property
      have hb : b.val 0 = d := by simpa [Index] using b.property
      have : i = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
      rw [this, ha, hb]⟩
    exact Finite.of_injective Subtype.val Subtype.val_injective
  · let := finite_exceptionalExponents (I := Index n) d
    exact Finite.of_injective
      (fun a : Lower n d => (⟨a.val, Or.inl (a.property.resolve_left hn)⟩ :
        {a : Exponent n d // isExceptionalExponent a}))
      (fun x y h => Subtype.ext (congrArg (fun a : {a : Exponent n d // isExceptionalExponent a} => a.val) h))

private def laurentOfCoeffs {ι : Type} (e : ι → Index n → ℤ) :
    (ι →₀ A) →ₗ[A] LaurentPolynomial A (Index n) :=
  Finsupp.lsum A fun i => (LinearMap.ringLmapEquivSelf A A _).symm (AddMonoidAlgebra.single (e i) 1)

private theorem laurentOfCoeffs_single {ι : Type} (e : ι → Index n → ℤ) (i : ι) (a : A) :
    laurentOfCoeffs e (Finsupp.single i a) = AddMonoidAlgebra.single (e i) a := by
  simp [laurentOfCoeffs, LinearMap.ringLmapEquivSelf_symm_apply, AddMonoidAlgebra.smul_single]

private def lowerLaurent : (Lower n d →₀ A) →ₗ[A] LaurentPolynomial A (Index n) :=
  laurentOfCoeffs (fun a : Lower n d => a.val.val)

private def upperLaurent : (Upper n d →₀ A) →ₗ[A] LaurentPolynomial A (Index n) :=
  laurentOfCoeffs (fun a : Upper n d => a.val.val)

private theorem laurentOfCoeffs_coeff {ι : Type} (e : ι → Index n → ℤ) (f : ι →₀ A)
    (a : Index n → ℤ) :
    (laurentOfCoeffs e f).coeff a = Finsupp.mapDomain e f a := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finsupp.mapDomain_add, hx, hy]
  | single i r => simp [laurentOfCoeffs_single]

private theorem lowerLaurent_coeff (f : Lower n d →₀ A) (a : Exponent n d) :
    (lowerLaurent f).coeff a.val = if h : n = 0 ∨ ∀ i, 0 ≤ a.val i then f ⟨a, h⟩ else 0 := by
  classical
  rw [lowerLaurent, laurentOfCoeffs_coeff]
  let E : Exponent n d ↪ (Index n → ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
  let L : Lower n d ↪ Exponent n d := ⟨Subtype.val, Subtype.val_injective⟩
  change (Finsupp.mapDomain (L.trans E) f) (E a) = _
  rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_trans_apply, Finsupp.embDomain_apply_self]
  exact embed_coeff (P := PredLower n d) f a

private theorem upperLaurent_coeff (f : Upper n d →₀ A) (a : Exponent n d) :
    (upperLaurent f).coeff a.val = if h : n = 0 ∨ ∀ i, a.val i < 0 then f ⟨a, h⟩ else 0 := by
  classical
  rw [upperLaurent, laurentOfCoeffs_coeff]
  let E : Exponent n d ↪ (Index n → ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
  let L : Upper n d ↪ Exponent n d := ⟨Subtype.val, Subtype.val_injective⟩
  change (Finsupp.mapDomain (L.trans E) f) (E a) = _
  rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_trans_apply, Finsupp.embDomain_apply_self]
  exact embed_coeff (P := PredUpper n d) f a

private def coeffPair (n : ℕ) (d e : ℤ) :
    (Lower n d →₀ A) →ₗ[A] (Upper n e →₀ A) →ₗ[A] A :=
  let c : LaurentPolynomial A (Index n) →ₗ[A] A :=
    (Finsupp.lapply (fun _ : Index n => (-1 : ℤ))).comp (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap
  ((LinearMap.compRight _ c).comp (LinearMap.mul A (LaurentPolynomial A (Index n)))).compl₁₂
    lowerLaurent upperLaurent

private theorem coeffPair_apply {e : ℤ} (f : Lower n d →₀ A) (g : Upper n e →₀ A) :
    coeffPair n d e f g = (lowerLaurent f * upperLaurent g).coeff (fun _ => -1) := rfl

private theorem coeffPair_single_right {e : ℤ} (h : d + e = traceDegree n)
    (f : Lower n d →₀ A) (b : Upper n e) (r : A) :
    coeffPair n d e f (Finsupp.single b r) = f ((complementEquiv n d e h).symm b) * r := by
  classical
  rw [coeffPair_apply, upperLaurent, laurentOfCoeffs_single, AddMonoidAlgebra.coeff_mul_single_apply]
  let a := (complementEquiv n d e h).symm b
  change (lowerLaurent f).coeff a.val.val * r = f a * r
  have hv := lowerLaurent_coeff f a.val
  rw [dite_eq_left a.property] at hv
  exact congrArg (· * r) hv

private theorem coeffPair_perfect {e : ℤ} (h : d + e = traceDegree n) :
    (coeffPair (A := A) n d e).IsPerfPair := by
  classical
  let E := complementEquiv n d e h
  let : Finite (Lower n d) := lower_finite
  let : Finite (Upper n e) := Finite.of_equiv _ E
  let L : (Lower n d →₀ A) ≃ₗ[A] (Upper n e →₀ A) →ₗ[A] A :=
    Finsupp.linearEquivFunOnFinite A A _ ≪≫ₗ
      LinearEquiv.funCongrLeft A A E.symm ≪≫ₗ
      (LinearEquiv.piCongrRight fun _ => (LinearMap.ringLmapEquivSelf A A A).symm) ≪≫ₗ
      Finsupp.lsum A
  apply LinearMap.IsPerfPair.of_bijective
  have he : coeffPair (A := A) n d e = L.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply Finsupp.lhom_ext
    intro b r
    change coeffPair n d e f (Finsupp.single b r) = L f (Finsupp.single b r)
    rw [coeffPair_single_right h]
    simp [L, E, Finsupp.lsum_single, mul_comm]
  rw [he]
  exact L.bijective

end CoefficientPairing
section Geometry

open AlgebraicGeometry Opposite
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

open private tupleIndices_face_subset uliftDownOrderEmbedding from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

variable {p : Pieces A n} {G : Gluing p} (C : ChartCoordinates G)

include C

set_option backward.isDefEq.respectTransparency false in
private theorem chart_eq_intersection (q : ℕ) (t : Fin (q + 1) ↪o J.{u} n) :
    tupleOpen (Cover G) t = chart G (tupleIndices t) := by
  have hinj : Function.Injective (fun V : (P p).Opens => C.compare.hom ⁻¹ᵁ V) := by
    intro V W h
    have e := congrArg (fun Z => C.compare.inv ⁻¹ᵁ Z) h
    simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using e
  apply hinj
  change C.compare.hom ⁻¹ᵁ (tupleOpen (Cover G) t) = C.compare.hom ⁻¹ᵁ (chart G (tupleIndices t))
  rw [C.preimage]
  ext x
  erw [mem_standardOpen]
  change C.compare.hom x ∈ ((tupleOpen (D := (P p).Opens) (Cover G) t : (P p).Opens) : Set (P p)) ↔ _
  simp only [tupleOpen, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter, tupleIndices, mem_tupleFinset]
  have h (i : Fin (q + 1)) : C.compare.hom x ∈ chart G {(t i).down} ↔
      x ∈ coordinateOpen A n (t i).down := by
    change x ∈ C.compare.hom ⁻¹ᵁ (chart G {(t i).down}) ↔ _
    rw [C.preimage]
    erw [mem_standardOpen]
    simp only [Finset.mem_singleton, forall_eq]
  exact ⟨fun hh i ⟨j, hj⟩ => hj ▸ (h j).mp (hh j), fun hh j => (h j).mpr (hh _ ⟨j, rfl⟩)⟩

private theorem chart_affine {s : Finset (Index n)} (hs : s.Nonempty) :
    IsAffineOpen (chart G s) := by
  have h := standardOpen_isAffine A n hs
  rw [← C.preimage] at h
  have h' := h.preimage_of_isIso C.compare.inv
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using h'

private theorem chart_covers : (⨆ i, Cover G (i : J.{u} n)) = ⊤ := by
  apply top_unique
  rw [← C.cover]
  exact iSup_le (fun i => le_iSup (fun j : J.{u} n => Cover G j) (ULift.up i))

private theorem chart_scalar {s : Finset (Index n)} (hs : s.Nonempty) (a : A) :
    C.ringEquiv hs (groundRingHomOpen (Model p) (chart G s) a) =
      algebraMap A (RingOn A s) a := by
  rw [C.ringEquiv_apply]
  have h :=
    C.compare.hom.appLE_comp_appLE (Model p).hom ⊤ (chart G s) (standardOpen A n s)
      le_top (C.preimage s).ge
  have h' : (Model p).hom.appLE ⊤ (chart G s) le_top ≫
      C.compare.hom.appLE (chart G s) (standardOpen A n s) (C.preimage s).ge =
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).hom.appLE
        ⊤ (standardOpen A n s) le_top := h.trans (by rw [C.over_base])
  have hA := congrArg (fun f : Γ(Spec A, ⊤) ⟶ Γ(_, standardOpen A n s) =>
    f ((Scheme.ΓSpecIso A).inv a)) h'
  change C.compare.hom.appLE (chart G s) (standardOpen A n s) (C.preimage s).ge
    (((Model p).hom.appLE ⊤ (chart G s) le_top) ((Scheme.ΓSpecIso A).inv a)) =
      _ at hA
  change projectiveChartRingEquiv A n hs
      (C.compare.hom.appLE (chart G s) (standardOpen A n s) (C.preimage s).ge
        (((Model p).hom.appLE ⊤ (chart G s) le_top) ((Scheme.ΓSpecIso A).inv a))) = _
  rw [hA]
  change projectiveChartRingEquiv A n hs (
    LinearAlgebraicGroups.Specs.FlagCohomology.groundRingHomOpen
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n)
      (standardOpen A n s) a) = _
  rw [← projectiveChartScalar_const]
  exact (projectiveChartRingEquiv A n hs).apply_symm_apply _

variable {D : Specs.SchemeFoundations.ProjTwistingLine.TwistingData G
  (Specs.SchemeFoundations.ProjTwistingLine.twisting (Spec A) (polynomialAlgebra p))}
variable (T : TwistCoordinates C D)

private abbrev coefficient (d : ℤ) := coefficientPresheaf (X := Model p) (modelTwist p d)

set_option backward.isDefEq.respectTransparency false in
private def chartLinear (d : ℤ) {s : Finset (Index n)} (hs : s.Nonempty) :
    (coefficient d).obj (op (chart G s)) ≃ₗ[A] (ChartModules.twist (A := A) d).obj s := by
  let f : (coefficient d).obj (op (chart G s)) →ₗ[A] (ChartModules.twist (A := A) d).obj s :=
    { toFun := fun x => (T.sections d hs).toLinearMap (show Γ(modelTwist p d, chart G s) from x)
      map_add' := fun x y => (T.sections d hs).toLinearMap.map_add x y
      map_smul' := fun a x => by
        change ((T.sections d hs).toLinearMap
          (groundRingHomOpen (Model p) (chart G s) a • (show Γ(modelTwist p d, chart G s) from x))) =
          (algebraMap A (RingOn A s) a) • ((T.sections d hs).toLinearMap x)
        rw [(T.sections d hs).toLinearMap.map_smulₛₗ]
        erw [chart_scalar C hs] }
  exact LinearEquiv.ofBijective f (T.sections d hs).bijective

omit C in
private theorem tuple_nonempty (q : ℕ) (t : Fin (q + 1) ↪o J.{u} n) :
    (tupleIndices t).Nonempty :=
  Finset.card_pos.mp (by rw [card_tupleIndices]; omega)

private def tupleSections (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t))
    (q : ℕ) (t : Fin (q + 1) ↪o J.{u} n) :
    (coefficient d).obj (op (tupleOpen (Cover G) t)) ≃ₗ[A] (ChartModules.twist (A := A) d).obj (tupleIndices t) :=
  (((coefficient d).mapIso (eqToIso (congrArg op (w q t)))).toLinearEquiv).trans
    (chartLinear C T d (tuple_nonempty q t))

private theorem tupleSections_apply (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t))
    (q : ℕ) (t : Fin (q + 1) ↪o J.{u} n)
    (x : (coefficient d).obj (op (tupleOpen (Cover G) t))) :
    tupleSections C T d w q t x =
      (T.sections d (tuple_nonempty q t)).toLinearMap
        (Specs.SchemeFoundations.ProjTwistingLine.restrictModule (w q t).ge x) := by
  rfl

private def tupleCechComponent (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t))
    (q : ℕ) : (GeometricComplex G d).X q ≃ₗ[A] (K A n d).X q :=
  LinearEquiv.piCongrRight fun t =>
    (tupleSections C T d w q t).trans ((ChartModules.twist (A := A) d).sectionEquiv q t).symm

private theorem tupleCechComponent_apply (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t))
    (q : ℕ) (t : Fin (q + 1) ↪o J.{u} n) (x : (GeometricComplex G d).X q) :
    (ChartModules.twist (A := A) d).sectionEquiv q t (tupleCechComponent C T d w q x t) =
      tupleSections C T d w q t (x t) :=
  LinearEquiv.apply_symm_apply _ _

open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)

open private restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

set_option backward.isDefEq.respectTransparency false in
private theorem tupleSections_face (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t))
    (q : ℕ) (t : Fin (q + 2) ↪o J.{u} n) (j : Fin (q + 2))
    (x : (coefficient d).obj (op (tupleOpen (Cover G) (j.succAboveOrderEmb.trans t)))) :
    (ChartModules.twist (A := A) d).res (tupleIndices_face_subset t j)
      (tupleSections C T d w q (j.succAboveOrderEmb.trans t) x) =
      tupleSections C T d w (q + 1) t
        ((coefficient d).map (homOfLE (tupleOpen_le (Cover G) t j.succAboveOrderEmb)).op x) := by
  let v := j.succAboveOrderEmb.trans t
  let k := tupleIndices_face_subset t j
  have hx := tupleSections_apply C T d w q v x
  have hy := tupleSections_apply C T d w (q + 1) t
    ((coefficient d).map (homOfLE (tupleOpen_le (Cover G) t j.succAboveOrderEmb)).op x)
  refine (congrArg ((ChartModules.twist (A := A) d).res k) hx).trans ?_
  refine (T.restrict d k (tuple_nonempty q v) _).symm.trans ?_
  refine (congrArg ((T.sections d (tuple_nonempty (q + 1) t)).toLinearMap) ?_).trans hy.symm
  exact (restrictModule_comp _ _ _).trans (restrictModule_comp _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
private theorem chartComponent_comm (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t))
    (q : ℕ) (x : (GeometricComplex G d).X q) (t : Fin (q + 2) ↪o J.{u} n) :
    (K A n d).d q (q + 1) (tupleCechComponent C T d w q x) t =
      tupleCechComponent C T d w (q + 1) ((GeometricComplex G d).d q (q + 1) x) t := by
  let W := ChartModules.twist (A := A) (I := Index n) d
  apply (W.sectionEquiv (q + 1) t).injective
  refine (complex_d_apply W q (tupleCechComponent C T d w q x) t).trans ?_
  refine Eq.trans ?_ (tupleCechComponent_apply C T d w (q + 1) t _).symm
  have hd := cechDifferential_apply (Cover G) (coefficient d) q
    (show (cechComplex (Cover G) (coefficient d)).X q from x) t
  let F := tupleSections C T d w (q + 1) t
  refine Eq.trans ?_ (congrArg F hd).symm
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
  have h := tupleCechComponent_apply C T d w q (j.succAboveOrderEmb.trans t) x
  exact (congrArg (W.res (tupleIndices_face_subset t j)) h).trans
    (tupleSections_face C T d w q t j (x (j.succAboveOrderEmb.trans t)))

private def chartComplexIso (d : ℤ)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t)) :
    GeometricComplex G d ≅ K A n d :=
  HomologicalComplex.Hom.isoOfComponents (C₁ := GeometricComplex G d) (C₂ := K A n d)
    (fun q => (tupleCechComponent C T d w q).toModuleIso)
    (fun q r h => by
      change q + 1 = r at h
      subst r
      exact ModuleCat.hom_ext (LinearMap.ext (fun x => funext (chartComponent_comm C T d w q x))))

private theorem chart_complex_spec
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (tupleIndices t)) :
    ChartComparison T w (fun d => chartComplexIso C T d w) := by
  intro d q x t
  exact (tupleCechComponent_apply C T d w q t x).trans (tupleSections_apply C T d w q t (x t))

open private quasicoherent_of_locally_unit from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces

omit C in
private theorem line_quasicoherent {Y : Scheme.{u}} (F : Y.Modules) (hF : IsLineBundle F) :
    F.IsQuasicoherent := by
  apply quasicoherent_of_locally_unit F
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hF x
  exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm ≪≫ e⟩⟩

omit C in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveComparison : ProjectiveComparisonStatement.{u} := by
  classical
  intro A n
  let p := SchemeFoundations.RelativeProjectiveSpace.polynomialPieces (Spec A) n
  obtain ⟨hL, G, _, D, C, ⟨T⟩⟩ := SchemeFoundations.ProjectiveTwistSheaves.twistCoordinates A n p
  let w := chart_eq_intersection C
  let E := fun d => chartComplexIso C T d w
  have ha : AffineIntersections (Cover G) := fun q t => by
    rw [w q t]
    exact chart_affine C (tuple_nonempty q t)
  obtain ⟨δ, hδ, hres⟩ := SchemeFoundations.AffineCoverCohomology.affineCoverComparison
    (Model p).hom (Cover G) (chart_covers C) ha
  let qc := fun d => line_quasicoherent (modelTwist p d) (hL d)
  let L := fun d => Classical.choice (laurentCalculation A n d)
  refine ⟨⟨p, G, D, C, T, ?_, w, E, chart_complex_spec C T w, δ, qc, L, hδ, hres, ?_⟩⟩
  · intro d
    exact dite_eq_left p
  · intro q d h0 hn
    exact (L d).vanishes q h0 hn |>.of_iso
      ((δ _ (qc d) q) ≪≫ (homologyFunctor _ _ q).mapIso (E d))

end Geometry

section DegreeZero

open AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.DerivedSchemeSections

open private cechZeroCycleAugmentation from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

@[reassoc]
private theorem cechZeroCycle_i {X : Scheme.{u}} (p : X ⟶ Spec A) {I : Type u} [LinearOrder I]
    (U : I → X.Opens) (F : X.Modules) :
    cechZeroCycleAugmentation (Over.mk p) U F ≫
      ((orderedCechValue p U).obj F).iCycles 0 = sectionAugmentation (X := Over.mk p) U F :=
  liftCycles_i _ _ 1 (by simp) (LinearAlgebraicGroups.OrderedCechComparison.cechZeroAugmentation_closed _ _ _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 550000 in
private theorem descent_unit {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)
    (e : ∀ q : ℕ, (baseCohomologyValue p ⊤ q).obj F ≅ ((orderedCechValue p U).obj F).homology q)
    (I : InjectiveResolution F) (hh : IsResolutionComparison p U I e) :
    (sectionsFunctor (Over.mk p)).toRightDerivedZero.app F ≫
        (sectionCohomologyIso p 0).hom.app F ≫ (e 0).hom =
      cechZeroCycleAugmentation (Over.mk p) U F ≫ ((orderedCechValue p U).obj F).homologyπ 0 := by
  obtain ⟨a, b, ha, hb, hac, hbc, h, _⟩ := hh
  let C := ((orderedCechValue p U).obj F)
  let S := sectionsFunctor (Over.mk p)
  let : S.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  let G := ((S.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
  have h0 : intEmbedding.f (0 : ℕ) = (0 : ℤ) := rfl
  have hCycles :
      I.toRightDerivedZero' S ≫ (G.extendCyclesIso intEmbedding h0).inv ≫ cyclesMap a 0 =
        cechZeroCycleAugmentation (Over.mk p) U F ≫
          (C.extendCyclesIso intEmbedding h0).inv ≫ cyclesMap b 0 := by
    rw [← cancel_mono ((totalModel p U I).iCycles 0)]
    simp only [Category.assoc, cyclesMap_i]
    change I.toRightDerivedZero' S ≫ (G.extendCyclesIso intEmbedding h0).inv ≫
        (G.extend intEmbedding).iCycles 0 ≫ a.f (0 : ℕ) = _
    change _ = cechZeroCycleAugmentation (Over.mk p) U F ≫
      (C.extendCyclesIso intEmbedding h0).inv ≫ (C.extend intEmbedding).iCycles 0 ≫ b.f (0 : ℕ)
    rw [extendCyclesIso_inv_iCycles_assoc, extendCyclesIso_inv_iCycles_assoc, hac 0, hbc 0]
    change I.toRightDerivedZero' S ≫ G.iCycles 0 ≫ (G.extendXIso intEmbedding h0).inv ≫
        (G.extendXIso intEmbedding h0).hom ≫ _ = _
    change _ = cechZeroCycleAugmentation (Over.mk p) U F ≫ C.iCycles 0 ≫
      (C.extendXIso intEmbedding h0).inv ≫ (C.extendXIso intEmbedding h0).hom ≫ _
    simp only [Iso.inv_hom_id_assoc]
    let tail := (doubleComponentIso (resolutionDouble (X := Over.mk p) U I.cocomplex) 0 0).inv ≫
      (extendDouble (resolutionDouble (X := Over.mk p) U I.cocomplex)).ιTotal (.up ℤ) 0 0 0 (by simp)
    let f := ((orderedCechValue p U).map (I.ι.f 0)).f 0
    have h1 := congrArg (· ≫ sectionAugmentation (X := Over.mk p) U (I.cocomplex.X 0) ≫ tail)
      (I.toRightDerivedZero'_comp_iCycles S)
    have h2 := congrArg (· ≫ f ≫ tail) (cechZeroCycle_i p U F)
    have h3 := congrArg (· ≫ tail) (sectionAugmentation_naturality (X := Over.mk p) U (I.ι.f 0))
    simpa only [Category.assoc, tail, f, S, G, C, Int.natCast_zero] using h1.trans (h3.trans h2.symm)
  let _ : QuasiIso b := hb
  rw [← cancel_mono ((C.extendHomologyIso intEmbedding h0).inv ≫ homologyMap b 0)]
  simp only [Category.assoc]
  rw [show (e 0).hom ≫ (C.extendHomologyIso intEmbedding h0).inv ≫ homologyMap b 0 = _ from h 0]
  simp only [Iso.hom_inv_id_app_assoc]
  rw [I.toRightDerivedZero_eq (sectionsFunctor (Over.mk p))]
  change (I.toRightDerivedZero' S ≫ G.homologyπ 0 ≫ (I.isoRightDerivedObj S 0).inv) ≫
      (I.isoRightDerivedObj S 0).hom ≫ (G.extendHomologyIso intEmbedding h0).inv ≫ homologyMap a 0 =
    cechZeroCycleAugmentation (Over.mk p) U F ≫ C.homologyπ 0 ≫
      (C.extendHomologyIso intEmbedding h0).inv ≫ homologyMap b 0
  simp only [Category.assoc, Iso.inv_hom_id_assoc, homologyπ_extendHomologyIso_inv_assoc,
    homologyπ_naturality]
  simpa only [Category.assoc] using congrArg (· ≫ (totalModel p U I).homologyπ 0) hCycles

end DegreeZero

section Trace

open private cechZeroCycleAugmentation from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

open AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)

open private restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable (M : ProjectiveComparison A n)

private abbrev geometricCycles (d : ℤ) (q : ℕ) := (GeometricComplex M.G d).cycles q

private def geometricClass (d : ℤ) (q : ℕ) (z : geometricCycles M d q) : H M.p d q :=
  (M.descent _ (M.quasicoherent d) q).inv ((GeometricComplex M.G d).homologyπ q z)

private theorem geometry_class_iso (d : ℤ) (q : ℕ) (z : geometricCycles M d q) :
    (M.cohomologyIso d q).hom (geometricClass M d q z) =
      (K A n d).homologyπ q (cyclesMap (M.chartIso d).hom q z) := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homologyπ_naturality (M.chartIso d).hom q)) z
  change homologyMap (M.chartIso d).hom q
    ((M.descent _ (M.quasicoherent d) q).hom
      ((M.descent _ (M.quasicoherent d) q).inv ((GeometricComplex M.G d).homologyπ q z))) = _
  rw [Iso.inv_hom_id_apply]
  exact h

private theorem geometry_cycle_apply (d : ℤ) (q : ℕ) (z : geometricCycles M d q)
    (t : Fin (q + 1) ↪o J.{u} n) :
    (ChartModules.twist (A := A) d).sectionEquiv q t
      ((K A n d).iCycles q (cyclesMap (M.chartIso d).hom q z) t) =
      (M.T.sections d (Finset.card_pos.mp (by rw [card_tupleIndices]; omega))).toLinearMap
        (restrictModule (M.intersections q t).ge ((GeometricComplex M.G d).iCycles q z t)) := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i (M.chartIso d).hom q)) z
  rw [show (K A n d).iCycles q (cyclesMap (M.chartIso d).hom q z) =
    (M.chartIso d).hom.f q ((GeometricComplex M.G d).iCycles q z) from h]
  exact M.chartIso_spec d q _ t

private theorem sectionUnit_class (d : ℤ) (s : GlobalSections M.p d) :
    sectionUnit M.p d s = geometricClass M d 0
      (cechZeroCycleAugmentation (Over.mk (Model M.p).hom) (Cover M.G) (modelTwist M.p d) s) := by
  apply (ConcreteCategory.bijective_of_isIso (M.descent _ (M.quasicoherent d) 0).hom).injective
  have h := descent_unit (Model M.p).hom (Cover M.G) (modelTwist M.p d)
    (M.descent _ (M.quasicoherent d)) (injectiveResolution _) (M.descent_resolution _ _ _)
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) s).trans
    (Iso.inv_hom_id_apply _ _).symm

private def globalLaurent (d : ℤ) {s : Finset (Index n)} (hs : s.Nonempty) (f : GlobalSections M.p d) :
    LaurentPolynomial A (Index n) :=
  ((M.T.sections d hs).toLinearMap (restrictModule le_top f)).val

private theorem globalLaurent_degree (d : ℤ) {s : Finset (Index n)} (hs : s.Nonempty)
    (f : GlobalSections M.p d) (a : Index n → ℤ) (ha : ∑ i, a i ≠ d) :
    (globalLaurent M d hs f).coeff a = 0 := by
  by_contra h
  exact ha (((M.T.sections d hs).toLinearMap (restrictModule le_top f)).property a h).1

private theorem globalLaurent_restrict (d : ℤ) {s t : Finset (Index n)} (hst : s ⊆ t)
    (hs : s.Nonempty) (f : GlobalSections M.p d) :
    globalLaurent M d (hs.mono hst) f = globalLaurent M d hs f := by
  have h := M.T.restrict d hst hs (restrictModule le_top f)
  erw [restrictModule_comp] at h
  exact congrArg Subtype.val h

set_option backward.isDefEq.respectTransparency false in
private theorem globalLaurent_eq (d : ℤ) {s : Finset (Index n)} (hs : s.Nonempty)
    (f : GlobalSections M.p d) :
    globalLaurent M d hs f = lowerLaurent (M.lower d (sectionUnit M.p d f)) := by
  classical
  obtain ⟨i, hi⟩ := hs
  let t : Fin 1 ↪o J.{u} n := tupleAt {i} (Finset.card_singleton i)
  have ht : tupleIndices t = {i} := tupleIndices_tupleAt _ _
  have ht' : tupleIndices t ⊆ s := by rw [ht]; exact Finset.singleton_subset_iff.mpr hi
  refine (globalLaurent_restrict M d ht' (tuple_nonempty 0 t) f).trans ?_
  let z := cechZeroCycleAugmentation (Over.mk (Model M.p).hom) (Cover M.G) (modelTwist M.p d) f
  let w := cyclesMap (M.chartIso d).hom 0 z
  have hglobal : ((ChartModules.twist (A := A) d).sectionEquiv 0 t ((K A n d).iCycles 0 w t)).val =
      globalLaurent M d (tuple_nonempty 0 t) f := by
    rw [geometry_cycle_apply M d 0 z t]
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (cechZeroCycle_i (Model M.p).hom (Cover M.G) (modelTwist M.p d))) f
    change (GeometricComplex M.G d).iCycles 0 z = _ at h
    erw [h, sectionAugmentation_apply, restrictModule_comp]
    rfl
  have hclass : M.lower d (sectionUnit M.p d f) = (M.laurent d).lower ((K A n d).homologyπ 0 w) := by
    rw [sectionUnit_class M d f]
    exact congrArg (M.laurent d).lower (geometry_class_iso M d 0 z)
  apply AddMonoidAlgebra.ext
  ext a
  by_cases ha : ∑ i, a i = d
  · let b : Exponent n d := ⟨a, ha⟩
    change _ = (lowerLaurent (M.lower d (sectionUnit M.p d f))).coeff b.val
    rw [lowerLaurent_coeff, hclass, ← hglobal]
    by_cases hb : n = 0 ∨ ∀ j, 0 ≤ b.val j
    · rw [dite_eq_left hb]
      exact ((M.laurent d).lower_coeff w t ⟨b, hb⟩).symm
    · rw [dite_eq_right hb]
      change laurentCoefficient A n d 0 ((K A n d).iCycles 0 w) t b = 0
      rw [← coord_at_tuple, ht]
      exact singleton_forbidden (fun h => hb (Or.inl h)) _ (cycle_closed 0 w) b
        (fun h => hb (Or.inr h)) i
  · rw [globalLaurent_degree M d _ _ a ha, lowerLaurent, laurentOfCoeffs_coeff]
    symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨b, rfl⟩
    exact ha b.val.property

private theorem upper_class_coeff (d : ℤ) (z : geometricCycles M d n)
    (t : Fin (n + 1) ↪o J.{u} n) (a : Upper n d) :
    M.upper d (geometricClass M d n z) a =
      ((M.T.sections d (Finset.card_pos.mp (by rw [card_tupleIndices]; omega))).toLinearMap
        (restrictModule (M.intersections n t).ge ((GeometricComplex M.G d).iCycles n z t))).val.coeff a.val.val := by
  change (M.laurent d).upper ((M.cohomologyIso d n).hom (geometricClass M d n z)) a = _
  rw [geometry_class_iso]
  rw [(M.laurent d).upper_coeff _ t a]
  exact congrArg (fun x : (ChartModules.twist (A := A) d).obj (tupleIndices t) => x.val.coeff a.val.val)
    (geometry_cycle_apply M d n z t)

private theorem upper_class_rep (d : ℤ) (y : H M.p d n) (t : Fin (n + 1) ↪o J.{u} n) :
    ∃ z : geometricCycles M d n, geometricClass M d n z = y ∧
      ((M.T.sections d (Finset.card_pos.mp (by rw [card_tupleIndices]; omega))).toLinearMap
        (restrictModule (M.intersections n t).ge ((GeometricComplex M.G d).iCycles n z t))).val =
      upperLaurent (M.upper d y) := by
  classical
  obtain ⟨w, hw, hc⟩ := (M.laurent d).upper_representative (M.upper d y)
  let E := cyclesMapIso (M.chartIso d) n
  let z := E.inv w
  have hz : cyclesMap (M.chartIso d).hom n z = w := Iso.inv_hom_id_apply E w
  refine ⟨z, ?_, ?_⟩
  · apply (M.upper d).injective
    change (M.laurent d).upper ((M.cohomologyIso d n).hom (geometricClass M d n z)) = _
    rw [geometry_class_iso, hz]
    exact hw
  · apply AddMonoidAlgebra.ext
    ext a
    by_cases ha : ∑ i, a i = d
    · let b : Exponent n d := ⟨a, ha⟩
      have h := congrArg (fun x : (ChartModules.twist (A := A) d).obj (tupleIndices t) => x.val.coeff b.val)
        (geometry_cycle_apply M d n z t)
      rw [hz] at h
      exact h.symm.trans ((hc t b).trans (upperLaurent_coeff _ b).symm)
    · have hp := ((M.T.sections d (Finset.card_pos.mp (by rw [card_tupleIndices]; omega))).toLinearMap
        (restrictModule (M.intersections n t).ge ((GeometricComplex M.G d).iCycles n z t))).property
      have hzero : (((M.T.sections d (Finset.card_pos.mp (by rw [card_tupleIndices]; omega))).toLinearMap
        (restrictModule (M.intersections n t).ge ((GeometricComplex M.G d).iCycles n z t))).val).coeff a = 0 := by
        by_contra h
        exact ha (hp a h).1
      rw [hzero, upperLaurent, laurentOfCoeffs_coeff]
      symm
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨b, rfl⟩
      exact ha b.val.property

set_option backward.isDefEq.respectTransparency false in
private theorem geometricClass_natural {d e : ℤ} (f : modelTwist M.p d ⟶ modelTwist M.p e)
    (q : ℕ) (z : geometricCycles M d q) :
    (baseCohomologyValue (Model M.p).hom ⊤ q).map f (geometricClass M d q z) =
      geometricClass M e q (cyclesMap ((orderedCechValue (Model M.p).hom (Cover M.G)).map f) q z) := by
  apply (ConcreteCategory.bijective_of_isIso (M.descent _ (M.quasicoherent e) q).hom).injective
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (M.descent_natural (M.quasicoherent d) (M.quasicoherent e) f q)) (geometricClass M d q z)
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homologyπ_naturality ((orderedCechValue (Model M.p).hom (Cover M.G)).map f) q)) z
  refine h.trans ?_
  change homologyMap ((orderedCechValue (Model M.p).hom (Cover M.G)).map f) q
      ((M.descent _ (M.quasicoherent d) q).hom ((M.descent _ (M.quasicoherent d) q).inv _)) =
    (M.descent _ (M.quasicoherent e) q).hom ((M.descent _ (M.quasicoherent e) q).inv _)
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact hc

set_option backward.isDefEq.respectTransparency false in
private theorem multiplyBySection_apply {d e : ℤ} (s : GlobalSections M.p d) (U : (P M.p).Opens)
    (y : Γ(modelTwist M.p e, U)) :
    (multiplyBySection M.T s).app U y =
      (M.T.mulIso d e).hom.app U (tensorSection _ _ U (restrictModule le_top s) y) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem product_coeff (d e : ℤ) (s : GlobalSections M.p d) (y : H M.p e n)
    (a : Upper n (d + e)) :
    M.upper (d + e) ((baseCohomologyValue (Model M.p).hom ⊤ n).map
      (multiplyBySection M.T s) y) a =
      (lowerLaurent (M.lower d (sectionUnit M.p d s)) * upperLaurent (M.upper e y)).coeff a.val.val := by
  let t : Fin (n + 1) ↪o J.{u} n := tupleAt Finset.univ card_index
  let u := tupleOpen (Cover M.G) t
  let h := (M.intersections n t).ge
  let v := tupleIndices t
  let hv : v.Nonempty := Finset.card_pos.mp (by rw [show v = _ from rfl, card_tupleIndices]; omega)
  obtain ⟨z, hz, hcoeff⟩ := upper_class_rep M e y t
  let μ : modelTwist M.p e ⟶ modelTwist M.p (d + e) := multiplyBySection M.T s
  let φ := (orderedCechValue (Model M.p).hom (Cover M.G)).map μ
  have hcycle : (GeometricComplex M.G (d + e)).iCycles n (cyclesMap φ n z) t =
      μ.app u ((GeometricComplex M.G e).iCycles n z t) :=
    congrFun (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i φ n)) z) t
  conv_lhs => rw [← hz, geometricClass_natural, upper_class_coeff M (d + e) _ t a, hcycle]
  have hn := PresheafOfModules.naturality_apply μ.val (homOfLE h).op
    ((GeometricComplex M.G e).iCycles n z t)
  change ((M.T.sections (d + e) hv).toLinearMap
      (restrictModule h (μ.app u ((GeometricComplex M.G e).iCycles n z t)))).val.coeff a.val.val = _
  have hnr : restrictModule h (μ.app u ((GeometricComplex M.G e).iCycles n z t)) =
      μ.app (chart M.G v) (restrictModule h ((GeometricComplex M.G e).iCycles n z t)) := hn.symm
  have hμ := multiplyBySection_apply M s (chart M.G v)
      (restrictModule h ((GeometricComplex M.G e).iCycles n z t))
  refine (congrArg (fun m : Γ(modelTwist M.p (d + e), chart M.G v) =>
    ((M.T.sections (d + e) hv).toLinearMap m).val.coeff a.val.val) (hnr.trans hμ)).trans ?_
  have hmul := M.T.mul d e hv (restrictModule le_top s)
    (restrictModule h ((GeometricComplex M.G e).iCycles n z t))
  exact (congrArg (fun b : LaurentPolynomial A (Index n) => b.coeff a.val.val) hmul).trans (by
    rw [← globalLaurent_eq M d hv s, hcoeff]
    rfl)

private theorem traceAction_coeff (d e k : ℤ) (h : d + e = k) (s : GlobalSections M.p d)
    (y : H M.p e n) (a : Upper n k) :
    M.upper k ((baseCohomologyValue (Model M.p).hom ⊤ n).map
      (multiplyBySection M.T s ≫ eqToHom (congrArg (modelTwist M.p) h)) y) a =
      (lowerLaurent (M.lower d (sectionUnit M.p d s)) * upperLaurent (M.upper e y)).coeff a.val.val := by
  subst k
  simpa using product_coeff M d e s y a

end Trace

section Pairing

open AlgebraicGeometry
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open _root_.SchemeFoundations.DerivedSchemeSections
open scoped AlgebraicGeometry

private def endpointPair (M : ProjectiveComparison A n) (d e : ℤ) :
    H M.p d 0 →ₗ[A] H M.p e n →ₗ[A] A :=
  (coeffPair n d e).compl₁₂ (M.lower d).toLinearMap (M.upper e).toLinearMap

private theorem endpoint_perfect (M : ProjectiveComparison A n) (d e : ℤ)
    (h : d + e = traceDegree n) : (endpointPair M d e).IsPerfPair := by
  let : (coeffPair (A := A) n d e).IsPerfPair := coeffPair_perfect h
  exact LinearMap.IsPerfPair.compl₁₂ (coeffPair n d e) (M.lower d) (M.upper e)

private def pairFamily (M : ProjectiveComparison A n) (d : ℤ) (q r : ℕ) (h : q + r = n) :
    H M.p d q →ₗ[A] H M.p (traceDegree n - d) r →ₗ[A] A :=
  if hq : q = 0 then by
    subst q
    have hr : r = n := (Nat.zero_add r).symm.trans h
    subst r
    exact endpointPair M d (traceDegree n - d)
  else if hr : r = 0 then by
    subst r
    have hn : q = n := (Nat.add_zero q).symm.trans h
    subst q
    exact (endpointPair M (traceDegree n - d) d).flip
  else 0

private theorem pairFamily_perfect (M : ProjectiveComparison A n) (d : ℤ)
    (q r : ℕ) (h : q + r = n) : (pairFamily M d q r h).IsPerfPair := by
  unfold pairFamily
  split
  · rename_i hq
    subst q
    obtain rfl : r = n := (Nat.zero_add r).symm.trans h
    exact endpoint_perfect M _ _ (by omega)
  · rename_i hq
    split
    · rename_i hr
      subst r
      obtain rfl : q = n := (Nat.add_zero q).symm.trans h
      exact (endpoint_perfect M _ _ (by omega)).flip
    · rename_i hr
      have := ModuleCat.isZero_iff_subsingleton.mp (M.vanishes q d hq (by omega))
      have := ModuleCat.isZero_iff_subsingleton.mp (M.vanishes r (traceDegree n - d) hr (by omega))
      exact ⟨Function.bijective_of_subsingleton' _, Function.bijective_of_subsingleton' _⟩

private theorem dimensionZero_laurent (M : ProjectiveComparison A 0) (d : ℤ) (x : H M.p d 0) :
    lowerLaurent (M.lower d x) = upperLaurent (M.upper d x) := by
  classical
  obtain ⟨z, hz⟩ := homologyπ_surjective 0 ((M.cohomologyIso d 0).hom x)
  let t : Fin 1 ↪o J.{u} 0 := tupleAt Finset.univ card_index
  apply AddMonoidAlgebra.ext
  ext a
  by_cases ha : ∑ i, a i = d
  · let b : Exponent 0 d := ⟨a, ha⟩
    change (lowerLaurent (M.lower d x)).coeff b.val = (upperLaurent (M.upper d x)).coeff b.val
    rw [lowerLaurent_coeff, upperLaurent_coeff, dite_eq_left (Or.inl rfl), dite_eq_left (Or.inl rfl)]
    change (M.laurent d).lower ((M.cohomologyIso d 0).hom x) _ =
      (M.laurent d).upper ((M.cohomologyIso d 0).hom x) _
    rw [← hz, (M.laurent d).lower_coeff z t, (M.laurent d).upper_coeff z t]
  · rw [lowerLaurent, upperLaurent, laurentOfCoeffs_coeff, laurentOfCoeffs_coeff]
    have hl : a ∉ Set.range (fun b : Lower 0 d => b.val.val) := by rintro ⟨b, rfl⟩; exact ha b.val.property
    have hu : a ∉ Set.range (fun b : Upper 0 d => b.val.val) := by rintro ⟨b, rfl⟩; exact ha b.val.property
    rw [Finsupp.mapDomain_of_notMem_range _ _ hl, Finsupp.mapDomain_of_notMem_range _ _ hu]

private theorem pairFamily_right_endpoint (M : ProjectiveComparison A n) (d : ℤ)
    (x : H M.p d n) (y : H M.p (traceDegree n - d) 0) :
    pairFamily M d n 0 (Nat.add_zero n) x y =
      endpointPair M (traceDegree n - d) d y x := by
  cases n with
  | zero =>
    change endpointPair M d (traceDegree 0 - d) x y = _
    simp only [endpointPair, LinearMap.compl₁₂_apply, coeffPair_apply]
    exact congrArg (fun b : LaurentPolynomial A (Index 0) => b.coeff (fun _ => -1)) (calc
      lowerLaurent (M.lower d x) * upperLaurent (M.upper (traceDegree 0 - d) y) =
        upperLaurent (M.upper d x) * lowerLaurent (M.lower (traceDegree 0 - d) y) :=
          congrArg₂ (· * ·) (dimensionZero_laurent M d x) (dimensionZero_laurent M _ y).symm
      _ = _ := mul_comm _ _)
  | succ n =>
    simp [pairFamily, LinearMap.flip_apply]

private theorem trace_pairing (M : ProjectiveComparison A n) :
    TracePairing M.T M.lower M.upper := by
  classical
  refine ⟨pairFamily M, pairFamily_perfect M, ?_, ?_, ?_⟩
  · intro d s y
    change endpointPair M d (traceDegree n - d) (sectionUnit M.p d s) y =
      M.upper (traceDegree n) (traceAction M.T s _ y) (traceExponent n)
    exact (traceAction_coeff M _ _ _ (by omega) s y (traceExponent n)).symm
  · intro d x s
    rw [pairFamily_right_endpoint]
    change endpointPair M (traceDegree n - d) d (sectionUnit M.p _ s) x =
      M.upper (traceDegree n) (traceAction M.T s _ x) (traceExponent n)
    exact (traceAction_coeff M _ _ _ (by omega) s x (traceExponent n)).symm
  · intro d a b
    let e := traceDegree n - d
    let h : d + e = traceDegree n := by omega
    change coeffPair n d e (M.lower d ((M.lower d).symm (Finsupp.single a 1)))
      (M.upper e ((M.upper e).symm (Finsupp.single b 1))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, coeffPair_single_right h, mul_one]
    have he : complementEquiv n d e h a = complementaryExponent a := rfl
    rw [Finsupp.single_apply, ← he]
    simp only [Equiv.eq_symm_apply, eq_comm]

theorem projectiveTwistCohomology : ProjectiveStatement.{u} := by
  intro A n
  obtain ⟨M⟩ := projectiveComparison A n
  exact ⟨M, trace_pairing M⟩

end Pairing

section DimensionZero

open AlgebraicGeometry Opposite
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open _root_.SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

private theorem dimensionZero_exponent_unique (d : ℤ) (a : Exponent 0 d) :
    a = zeroExponent d := by
  apply Subtype.ext
  funext i
  have h : a.val 0 = d := by simpa [Index] using a.property
  have hi : i = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
  exact hi ▸ h

/-- In dimension zero the single Laurent monomial of degree `d` is the rank-one basis. -/
private def dimensionZeroSections (M : ProjectiveComparison A 0) (d : ℤ) : H M.p d 0 ≃ₗ[A] A := by
  have : Subsingleton (Lower 0 d) := ⟨fun a b => Subtype.ext
    ((dimensionZero_exponent_unique d a.val).trans (dimensionZero_exponent_unique d b.val).symm)⟩
  exact (M.lower d).trans (Finsupp.uniqueLinearEquiv A A ⟨zeroExponent d, Or.inl rfl⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem dimensionZeroTrivial (M : ProjectiveComparison A 0) (d : ℤ) :
    Nonempty (modelTwist M.p d ≅ unit (P M.p)) := by
  have hU := (SchemeFoundations.ProjectiveTwistSheaves.dimensionZero A M.p M.G).1
  let U := chart M.G {0}
  let f := U.ι
  have : IsIso f := by
    change IsIso (chart M.G {0}).ι
    rw [hU]
    exact inferInstanceAs (IsIso (Scheme.topIso (P M.p)).hom)
  let g := inv f
  let R := Scheme.Modules.restrictFunctor g
  let cancel (F : (P M.p).Modules) : R.obj (F.restrict f) ≅ F :=
    ((Scheme.Modules.restrictFunctorComp g f).symm.app F) ≪≫
      (Scheme.Modules.restrictFunctorCongr (IsIso.inv_hom_id f)).app F ≪≫
      Scheme.Modules.restrictFunctorId.app F
  let s := signedFrame (frameOne M.D 0)
    ((homToSheaf _ _).app (op U) (M.T.dualMap 0)) d
  have : IsIso (sectionMap s) := M.T.isFrame 0 d
  let e := asIso (sectionMap s)
  exact ⟨(cancel (modelTwist M.p d)).symm ≪≫
    R.mapIso (e.symm ≪≫ (Scheme.Modules.restrictUnitIso f).symm) ≪≫ cancel (unit (P M.p))⟩


theorem dimensionZero : Specs.SchemeFoundations.ProjectiveTwistCohomology.DimensionZeroStatement.{u} := by
  classical
  intro A M d
  refine ⟨dimensionZeroTrivial M d, dimensionZeroSections M d, ?_⟩
  simp [dimensionZeroSections]

end DimensionZero

end SchemeFoundations.ProjectiveTwistCohomology
