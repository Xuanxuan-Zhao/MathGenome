import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ClosureExists
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCF
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OddOrder
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.KummerPolynomial

namespace JointGeometry.GEO13

open Polynomial

universe u v

private structure ConeOn {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    (D : IntermediateField F K) (P : Set K) : Prop where
  subset : P ⊆ (D : Set K)
  sq_mem : ∀ x ∈ D, x ^ 2 ∈ P
  add_mem : ∀ {x y}, x ∈ P → y ∈ P → x + y ∈ P
  mul_mem : ∀ {x y}, x ∈ P → y ∈ P → x * y ∈ P
  neg_one_notMem : -1 ∉ P

private theorem ConeOn.image {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] (i : E →ₐ[F] K) {P : Set E}
    (hP : IsProperPreordering P) : ConeOn i.fieldRange (i '' P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact ⟨y ^ 2, hP.1.1 y, map_pow i y 2⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, hP.1.2.1 hx hy, map_add i x y⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, hP.1.2.2 hx hy, map_mul i x y⟩
  · rintro ⟨x, hx, h⟩
    exact hP.2 (i.injective (h.trans (by simp : i (-1) = -1).symm) ▸ hx)

private theorem ConeOn.preimage {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D : IntermediateField F K} {P : Set K} (h : ConeOn D P) :
    IsProperPreordering (D.val ⁻¹' P) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    simpa using h.sq_mem (x : K) x.property
  · intro x y hx hy
    exact h.add_mem hx hy
  · intro x y hx hy
    exact h.mul_mem hx hy
  · exact h.neg_one_notMem

private theorem nonnegative_isProperPreordering (E : Type*) [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] : IsProperPreordering (Set.Ici (0 : E)) :=
  ⟨⟨sq_nonneg, fun {_ _} ha hb => add_nonneg ha hb,
    fun {_ _} ha hb => mul_nonneg ha hb⟩,
    not_le.mpr (neg_neg_of_pos zero_lt_one)⟩

private theorem exists_maximal_cone (F K : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Field K] [Algebra F K] :
    ∃ D : IntermediateField F K, ∃ P : Set K,
      algebraMap F K '' Set.Ici 0 ⊆ P ∧
      Maximal (fun s : IntermediateField F K × Set K => ConeOn s.1 s.2) (D, P) := by
  let i := Algebra.ofId F K
  let S := {s : IntermediateField F K × Set K | ConeOn s.1 s.2}
  have upperBound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ a ∈ c,
      ∃ b ∈ S, ∀ d ∈ c, d ≤ b := by
    intro c hc hchain a ha
    let : Nonempty c := ⟨⟨a, ha⟩⟩
    let D' : IntermediateField F K := ⨆ s : c, s.val.1
    let P' : Set K := ⋃ s : c, s.val.2
    have hdirected : Directed (· ≤ ·) (fun s : c => s.val.1) := by
      intro x y
      rcases hchain.total x.property y.property with h | h
      · exact ⟨y, h.1, le_rfl⟩
      · exact ⟨x, le_rfl, h.1⟩
    have hmem (x : K) : x ∈ D' ↔ ∃ s : c, x ∈ s.val.1 := by
      change x ∈ (D' : Set K) ↔ _
      rw [IntermediateField.coe_iSup_of_directed hdirected, Set.mem_iUnion]
      rfl
    have combine (x y : K) (hx : x ∈ P') (hy : y ∈ P') :
        ∃ s : c, x ∈ s.val.2 ∧ y ∈ s.val.2 := by
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
      rcases hchain.total b.property d.property with h | h
      · exact ⟨d, h.2 hb, hd⟩
      · exact ⟨b, hb, h.2 hd⟩
    refine ⟨(D', P'), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
        exact (hmem x).mpr ⟨b, (hc b.property).subset hb⟩
      · intro x hx
        obtain ⟨b, hb⟩ := (hmem x).mp hx
        exact Set.mem_iUnion.mpr ⟨b, (hc b.property).sq_mem x hb⟩
      · intro x y hx hy
        obtain ⟨b, hxb, hyb⟩ := combine x y hx hy
        exact Set.mem_iUnion.mpr ⟨b, (hc b.property).add_mem hxb hyb⟩
      · intro x y hx hy
        obtain ⟨b, hxb, hyb⟩ := combine x y hx hy
        exact Set.mem_iUnion.mpr ⟨b, (hc b.property).mul_mem hxb hyb⟩
      · intro hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
        exact (hc b.property).neg_one_notMem hb
    · intro b hb
      exact ⟨le_iSup (fun s : c => s.val.1) ⟨b, hb⟩, Set.subset_iUnion (fun s : c => s.val.2) ⟨b, hb⟩⟩

  obtain ⟨⟨D, P⟩, hbase, hmax⟩ :=
    zorn_le_nonempty₀ S upperBound (i.fieldRange, i '' Set.Ici 0)
      (ConeOn.image i (nonnegative_isProperPreordering F))
  exact ⟨D, P, hbase.2, hmax⟩

/-- At a maximal pair, the preordering on the intermediate field is maximal. -/
private theorem maximal_preimage {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D : IntermediateField F K} {P : Set K}
    (hmax : Maximal (fun s : IntermediateField F K × Set K => ConeOn s.1 s.2) (D, P)) :
    Maximal IsProperPreordering (D.val ⁻¹' P) := by
  refine ⟨hmax.prop.preimage, ?_⟩
  intro Q hQ hsub
  have hle : (D, P) ≤ (D.val.fieldRange, D.val '' Q) := by
    refine ⟨by rw [IntermediateField.fieldRange_val], ?_⟩
    intro x hx
    exact ⟨⟨x, hmax.prop.subset hx⟩, hsub hx, rfl⟩
  have heq : P = D.val '' Q :=
    congrArg Prod.snd (hmax.eq_of_le (ConeOn.image D.val hQ) hle)
  intro x hx
  change D.val x ∈ P
  rw [heq]
  exact ⟨x, hx, rfl⟩

/-- A compatible simple extension in the ambient algebraic closure supplies
a root in the maximal intermediate field. -/
private theorem root_of_proper_adjoinRoot {F K : Type*} [Field F] [Field K] [IsAlgClosed K]
    [Algebra F K] {D : IntermediateField F K} {P : Set K} [LinearOrder D]
    [IsStrictOrderedRing D]
    (hmax : Maximal (fun s : IntermediateField F K × Set K => ConeOn s.1 s.2) (D, P))
    (hcone : ∀ x : D, 0 ≤ x ↔ (x : K) ∈ P)
    (p : D[X]) (hirr : Irreducible p)
    (hproper : IsProperPreordering (weightedSquares D (AdjoinRoot p))) :
    ∃ x : D, p.IsRoot x := by
  let : Fact (Irreducible p) := ⟨hirr⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eval₂_eq_zero D.val.toRingHom p
    (degree_pos_of_irreducible hirr).ne'
  let i : AdjoinRoot p →ₐ[D] K := AdjoinRoot.liftAlgHom p (Algebra.ofId D K) z hz
  let j : AdjoinRoot p →ₐ[F] K :=
    { toRingHom := i.toRingHom
      commutes' := fun a => by
        change i (algebraMap D (AdjoinRoot p) (algebraMap F D a)) = _
        rw [i.commutes]
        rfl }
  have halg (x : D) : j (algebraMap D (AdjoinRoot p) x) = (x : K) := i.commutes x
  let Q := weightedSquares D (AdjoinRoot p)
  have hle : (D, P) ≤ (j.fieldRange, j '' Q) := by
    constructor
    · intro x hx
      exact AlgHom.mem_fieldRange.mpr ⟨algebraMap D (AdjoinRoot p) ⟨x, hx⟩, halg _⟩
    · intro x hx
      let y : D := ⟨x, hmax.prop.subset hx⟩
      have hy : 0 ≤ y := (hcone y).2 hx
      exact ⟨algebraMap D (AdjoinRoot p) y,
        (weightedSquares_isLeast D (AdjoinRoot p)).1.2 ⟨y, hy, rfl⟩, halg y⟩
  have heq : D = j.fieldRange :=
    congrArg Prod.fst (hmax.eq_of_le (ConeOn.image j hproper) hle)
  have hzmem : z ∈ D := by
    rw [heq]
    exact AlgHom.mem_fieldRange.mpr
      ⟨AdjoinRoot.root p, AdjoinRoot.liftAlgHom_root p (Algebra.ofId D K) z hz⟩
  refine ⟨⟨z, hzmem⟩, ?_⟩
  apply D.val.injective
  change D.val.toRingHom (p.eval ⟨z, hzmem⟩) = D.val.toRingHom 0
  rw [← eval₂_hom, map_zero]
  exact hz

/-- The order on an ordered field extends to an algebraic real closed field. -/
theorem exists_realClosure (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ (R : Type u) (field : Field R) (order : LinearOrder R),
      letI : Field R := field
      letI : LinearOrder R := order
      ∃ (_ : IsStrictOrderedRing R) (_ : Algebra F R), IsRealClosure F R := by
  let K := AlgebraicClosure F
  obtain ⟨D, P, hbase, hmax⟩ := exists_maximal_cone F K
  obtain ⟨order, hord, hcone⟩ := maximal_properPreordering_fieldOrder (maximal_preimage hmax)
  let : LinearOrder D := order
  let : IsStrictOrderedRing D := hord
  have hnonneg (x : D) : 0 ≤ x ↔ (x : K) ∈ P := hcone x
  have hclosed : IsRealClosed D := by
    apply IsRealClosed.of_linearOrderedField
    · intro a ha
      by_cases hs : ∃ b : D, b ^ 2 = a
      · obtain ⟨b, hb⟩ := hs
        exact ⟨b, by simpa only [pow_two] using hb.symm⟩
      · have hn (b : D) : b ^ 2 ≠ a := fun hb => hs ⟨b, hb⟩
        have hpos : 0 < a := lt_of_le_of_ne ha (fun h => hn 0 (by simp [← h]))
        have hirr := X_pow_sub_C_irreducible_of_prime Nat.prime_two hn
        obtain ⟨b, hb⟩ := root_of_proper_adjoinRoot hmax hnonneg (X ^ 2 - C a) hirr
          (weightedSquares_proper_adjoinSqrt a hpos hn)
        have hb' : b ^ 2 = a := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hb)
        exact ⟨b, by simpa only [pow_two] using hb'.symm⟩
    · intro p hp
      obtain ⟨g, hgm, hgi, hgo, hgp⟩ := exists_monic_irreducible_dvd_of_odd_natDegree p hp
      obtain ⟨x, hx⟩ := root_of_proper_adjoinRoot hmax hnonneg g hgi
        (weightedSquares_proper_adjoinRoot_of_odd g hgm hgi hgo)
      exact ⟨x, hx.dvd hgp⟩
  have hmono : Monotone (algebraMap F D) := by
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    exact (hnonneg _).2 (hbase ⟨b - a, sub_nonneg.mpr hab, rfl⟩)
  exact ⟨D, inferInstance, order, hord, inferInstance, hclosed,
    hmono.strictMono_of_injective (algebraMap F D).injective, inferInstance⟩

end JointGeometry.GEO13

