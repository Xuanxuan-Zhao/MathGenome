import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_06_FiniteTest
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Torsion
import Mathlib.FieldTheory.PrimitiveElement

open scoped WeierstrassCurve.Affine

namespace JointGeometry.ShortWeierstrass.FiniteTest

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.FiniteTest

universe u
noncomputable section

set_option linter.style.haveILetI false

local instance (k : Type u) [Field k] : DecidableEq (AlgebraicClosure k) := Classical.decEq _

private def transportTables {K : Type u} [Field K] {n : ℕ} (e : Code n ≃ K) : Tables n where
  zero := e.symm 0
  one := e.symm 1
  neg x := e.symm (-e x)
  inv x := e.symm (e x)⁻¹
  add x y := e.symm (e x + e y)
  mul x y := e.symm (e x * e y)

private theorem transport_valid {K : Type u} [Field K] {n : ℕ} (e : Code n ≃ K) :
    (transportTables e).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    simp [transportTables, add_assoc]
  · intro a
    simp [transportTables]
  · intro a
    simp [transportTables]
  · intro a b c
    simp [transportTables, mul_assoc]
  · intro a b
    simp [transportTables, mul_comm]
  · intro a
    simp [transportTables]
  · intro a h
    have ha : e a ≠ 0 := by simpa [transportTables, e.eq_symm_apply] using h
    simp [transportTables, ha]
  · simp [transportTables]
  · intro a b c
    simp [transportTables, mul_add]
  · simp [transportTables]

private def transportEquiv {K : Type u} [Field K] {n : ℕ} (e : Code n ≃ K) :
    letI := (transportTables e).field (transport_valid e)
    Code n ≃+* K :=
  letI := (transportTables e).field (transport_valid e)
  { e with
    map_add' := fun x y => e.apply_symm_apply (e x + e y)
    map_mul' := fun x y => e.apply_symm_apply (e x * e y) }

theorem labelingExists : LabelingExists.{u} := by
  intro k _ _ E
  letI := Fintype.ofFinite k
  let e : Code (Fintype.card k) ≃ k := (codeEquiv _).symm.trans (Fintype.equivFin k).symm
  exact ⟨_, ⟨⟨transportTables e, transport_valid e, transportEquiv e, e.symm E.A, e.symm E.B,
    e.apply_symm_apply E.A, e.apply_symm_apply E.B⟩⟩⟩

theorem commonFiniteExtension : CommonFiniteExtension.{u} := by
  intro k _ _ hp E ℓ hℓ _ hpℓ
  obtain ⟨_, hfinite, _, _⟩ :=
    PrimeTorsion.primeToCharacteristicTorsion hp E ℓ hℓ hpℓ
  letI := hfinite
  let S : Set (AlgebraicClosure k) := Set.range fun p : torsion E ℓ × Fin 3 =>
    coordinates p.1.val p.2
  let L := IntermediateField.adjoin k S
  haveI : Finite S := (Set.finite_range _).to_subtype
  haveI : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : Finite L := Module.finite_of_finite k
  exact ⟨L, inferInstance, fun P i => IntermediateField.subset_adjoin k S ⟨(P, i), rfl⟩⟩

private theorem mem_codes {n : ℕ} (x : Code n) : x ∈ codes n := by
  obtain ⟨i⟩ := x
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private theorem codes_nodup (n : ℕ) : (codes n).Nodup :=
  List.Nodup.map (codeEquiv n).injective (List.nodup_finRange n)

private theorem mem_functions {α : Type} {xs : List α} (hx : ∀ a, a ∈ xs) :
    ∀ {n : ℕ} (f : Fin n → α), f ∈ functions xs n := by
  intro n
  induction n with
  | zero =>
    intro f
    simpa [functions] using (funext fun i => Fin.elim0 i : f = Fin.elim0)
  | succ n ih =>
    intro f
    apply List.mem_flatMap.mpr
    refine ⟨f 0, hx _, List.mem_map.mpr ⟨Fin.tail f, ih _, ?_⟩⟩
    exact Fin.cons_self_tail f

private theorem mem_codeFunctions {α : Type} {xs : List α} (hx : ∀ a, a ∈ xs) {n : ℕ}
    (f : Code n → α) : f ∈ codeFunctions xs n := by
  exact List.mem_map.mpr ⟨f ∘ Code.mk, mem_functions hx _, funext (fun ⟨_⟩ => rfl)⟩

private theorem mem_extensions {q n : ℕ} (t : Extension q n) : t ∈ extensions q n := by
  obtain ⟨⟨z, o, neg, inv, add, mul⟩, base⟩ := t
  simp only [extensions, List.bind_eq_flatMap, List.pure_def]
  exact List.mem_flatMap.mpr ⟨z, mem_codes z,
    List.mem_flatMap.mpr ⟨o, mem_codes o,
    List.mem_flatMap.mpr ⟨neg, mem_codeFunctions mem_codes neg,
    List.mem_flatMap.mpr ⟨inv, mem_codeFunctions mem_codes inv,
    List.mem_flatMap.mpr ⟨add, mem_codeFunctions (mem_codeFunctions mem_codes) add,
    List.mem_flatMap.mpr ⟨mul, mem_codeFunctions (mem_codeFunctions mem_codes) mul,
    List.mem_flatMap.mpr ⟨base, mem_codeFunctions mem_codes base,
      List.mem_singleton_self _⟩⟩⟩⟩⟩⟩⟩

private theorem stage_some_of_good {q n : ℕ} {s : Tables q} {a b : Code q} {ℓ : ℕ}
    {t : Extension q n} (ht : Good s a b ℓ t) : (stage s a b ℓ n).isSome := by
  simpa [stage, List.isSome_find?] using
    (List.any_eq_true.mpr ⟨t, mem_extensions t, decide_eq_true ht⟩ :
      (extensions q n).any (fun t => decide (Good s a b ℓ t)) = true)

theorem good_of_stage {q n : ℕ} {s : Tables q} {a b : Code q} {ℓ : ℕ}
    {t : Extension q n} (ht : stage s a b ℓ n = some t) : Good s a b ℓ t := by
  unfold stage at ht
  have h := List.find?_some ht
  exact of_decide_eq_true h


private def baseHom {k : Type u} [Field k] {E : Data k} {q n : ℕ} (C : Labeling E q)
    (t : Extension q n) (h : t.Valid C.tables) :
    letI := t.tables.field h.1
    k →+* Code n :=
  letI := C.tables.field C.valid
  letI := t.tables.field h.1
  let f : Code q →+* Code n :=
    { toFun := t.base
      map_zero' := h.2.1
      map_one' := h.2.2.1
      map_add' := h.2.2.2.1
      map_mul' := h.2.2.2.2 }
  f.comp C.decode.symm.toRingHom

private theorem baseHom_a {k : Type u} [Field k] {E : Data k} {q n : ℕ}
    (C : Labeling E q) (t : Extension q n) (h : t.Valid C.tables) :
    baseHom C t h E.A = t.base C.a := by
  letI := C.tables.field C.valid
  have he := C.decode.symm_apply_apply C.a
  rw [C.decode_a] at he
  exact congrArg t.base he

private theorem baseHom_b {k : Type u} [Field k] {E : Data k} {q n : ℕ}
    (C : Labeling E q) (t : Extension q n) (h : t.Valid C.tables) :
    baseHom C t h E.B = t.base C.b := by
  letI := C.tables.field C.valid
  have he := C.decode.symm_apply_apply C.b
  rw [C.decode_b] at he
  exact congrArg t.base he

private theorem curve_eq {k : Type u} [Field k] {E : Data k} {q n : ℕ}
    (C : Labeling E q) (t : Extension q n) (h : t.Valid C.tables) :
    letI := t.tables.field h.1
    letI := (baseHom C t h).toAlgebra
    curve t h C.a C.b = (weierstrass E.A E.B).toAffine⁄(Code n) := by
  letI := t.tables.field h.1
  letI := (baseHom C t h).toAlgebra
  ext <;> simp [curve, Specs.JointGeometry.ShortWeierstrass.weierstrass,
    WeierstrassCurve.Affine.baseChange,
    RingHom.algebraMap_toAlgebra, baseHom_a, baseHom_b]

private def pointCongr {K : Type u} [Field K] [DecidableEq K]
    {W W' : WeierstrassCurve.Affine K} (h : W = W') : W.Point ≃+ W'.Point := by
  subst W'
  exact AddEquiv.refl _

private theorem pointCongr_zero {K : Type u} [Field K] [DecidableEq K]
    {W W' : WeierstrassCurve.Affine K} (h : W = W') :
    pointCongr h 0 = 0 := map_zero _

private theorem pointCongr_some {K : Type u} [Field K] [DecidableEq K]
    {W W' : WeierstrassCurve.Affine K} (h : W = W') {x y : K} (hxy : W.Nonsingular x y) :
    pointCongr h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst W'
  rfl

theorem mem_torsionList {q n : ℕ} {s : Tables q} (t : Extension q n)
    (h : t.Valid s) (a b : Code q) (ℓ : ℕ) :
    letI := t.tables.field h.1
    ∀ P : (curve t h a b).Point, P ∈ torsionList t h a b ℓ ↔ ℓ • P = 0 := by
  letI := t.tables.field h.1
  intro P
  simp only [torsionList, List.mem_filter, decide_eq_true_eq]
  apply and_iff_right_of_imp
  intro _
  apply List.mem_filterMap.mpr
  cases P with
  | zero => exact ⟨none, List.mem_cons_self, rfl⟩
  | some x y hxy =>
    refine ⟨some (x, y), List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨(x, y), List.mem_product.mpr ⟨mem_codes x, mem_codes y⟩, rfl⟩), ?_⟩
    simp [pointOfCode, hxy]

private theorem torsionList_nodup {q n : ℕ} {s : Tables q} (t : Extension q n)
    (h : t.Valid s) (a b : Code q) (ℓ : ℕ) :
    (torsionList t h a b ℓ).Nodup := by
  letI := t.tables.field h.1
  unfold torsionList
  apply List.Nodup.filter
  apply List.Nodup.filterMap
  · let encode : (curve t h a b).Point → Option (Code n × Code n) :=
      fun | .zero => none | .some x y _ => some (x, y)
    have inverse (x) (P) (hx : P ∈ pointOfCode t h a b x) : x = encode P := by
      cases x with
      | none =>
        simp only [pointOfCode, Option.mem_some] at hx
        subst P
        rfl
      | some x =>
        obtain ⟨x₁, x₂⟩ := x
        simp only [pointOfCode] at hx
        split at hx
        · rw [Option.mem_some] at hx
          subst P
          rfl
        · exact False.elim (Option.not_mem_none P hx)
    exact fun x y P hx hy => (inverse x P hx).trans (inverse y P hy).symm
  · apply List.nodup_cons.mpr
    refine ⟨?_, ((codes_nodup n).product (codes_nodup n)).map (Option.some_injective _)⟩
    simp

section Comparison

variable {k : Type u} [Field k] {E : Data k} {q n : ℕ}
variable (C : Labeling E q) (t : Extension q n) (h : t.Valid C.tables)

def comparisonHom :
    letI := t.tables.field h.1
    ∀ (j : Code n →+* AlgebraicClosure k),
      (∀ x, j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x)) →
        (curve t h C.a C.b).Point →+ Point E (AlgebraicClosure k) := by
  classical
  letI := t.tables.field h.1
  letI := (baseHom C t h).toAlgebra
  intro j hj
  let f : Code n →ₐ[k] AlgebraicClosure k :=
    { j with
      commutes' := fun x => by
        letI := C.tables.field C.valid
        change j (t.base (C.decode.symm x)) = algebraMap k _ x
        rw [hj, RingEquiv.apply_symm_apply] }
  exact (WeierstrassCurve.Affine.Point.map (W' := (weierstrass E.A E.B).toAffine) f).comp
    (pointCongr (curve_eq C t h)).toAddMonoidHom

theorem comparison_injective :
    letI := t.tables.field h.1
    ∀ j hj, Function.Injective (comparisonHom C t h j hj) := by
  classical
  letI := t.tables.field h.1
  letI := (baseHom C t h).toAlgebra
  intro j hj
  exact (WeierstrassCurve.Affine.Point.map_injective _).comp (pointCongr _).injective

theorem comparison_coords :
    letI := t.tables.field h.1
    ∀ j hj (P : (curve t h C.a C.b).Point) (i : Fin 3),
      coordinates (comparisonHom C t h j hj P) i = j (pointCoordinates P i) := by
  classical
  letI := t.tables.field h.1
  intro j hj P i
  cases P with
  | zero =>
    change Specs.JointGeometry.ShortWeierstrass.coordinates (comparisonHom C t h j hj 0) i = _
    rw [map_zero, WeierstrassCurve.Affine.Point.zero_def]
    fin_cases i <;> simp [Specs.JointGeometry.ShortWeierstrass.coordinates, pointCoordinates]
  | some x y hxy =>
    simp only [comparisonHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      pointCongr_some, WeierstrassCurve.Affine.Point.map_some]
    fin_cases i <;> simp [Specs.JointGeometry.ShortWeierstrass.coordinates, pointCoordinates]

private theorem comparison_lift :
    letI := t.tables.field h.1
    ∀ (j : Code n →+* AlgebraicClosure k)
      (hj : ∀ x, j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x))
      (Q : Point E (AlgebraicClosure k)),
      (∀ i : Fin 3, coordinates Q i ∈ Set.range j) →
      ∃ P, comparisonHom C t h j hj P = Q := by
  classical
  letI := t.tables.field h.1
  letI := (baseHom C t h).toAlgebra
  intro j hj Q hQ
  cases Q with
  | zero =>
    exact ⟨0, map_zero _⟩
  | some x y hxy =>
    obtain ⟨x', hx'⟩ : x ∈ Set.range j := hQ 0
    obtain ⟨y', hy'⟩ : y ∈ Set.range j := hQ 1
    let W := (weierstrass E.A E.B).toAffine
    let f : Code n →ₐ[k] AlgebraicClosure k :=
      { j with
        commutes' := fun z => by
          letI := C.tables.field C.valid
          change j (t.base (C.decode.symm z)) = algebraMap k _ z
          rw [hj, RingEquiv.apply_symm_apply] }
    have hxy' : (W⁄(Code n)).Nonsingular x' y' :=
      (W.baseChange_nonsingular f.injective x' y').mp <| by
        change (W⁄(AlgebraicClosure k)).Nonsingular (j x') (j y')
        rwa [hx', hy']
    refine ⟨(pointCongr (curve_eq C t h)).symm (.some x' y' hxy'), ?_⟩
    simp only [comparisonHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx', hy'⟩


private def indexMap (ℓ : ℕ) :
    letI := t.tables.field h.1
    ∀ (j : Code n →+* AlgebraicClosure k)
      (_hj : ∀ x, j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x)),
      Fin (torsionList t h C.a C.b ℓ).length → torsion E ℓ := by
  classical
  letI := t.tables.field h.1
  intro j hj i
  let xs := torsionList t h C.a C.b ℓ
  let f := comparisonHom C t h j hj
  refine ⟨f (xs.get i), ?_⟩
  change ℓ • f (xs.get i) = 0
  rw [← map_nsmul, (mem_torsionList t h C.a C.b ℓ _).mp (List.get_mem _ _), map_zero]

private theorem indexMap_injective (ℓ : ℕ) :
    letI := t.tables.field h.1
    ∀ j hj, Function.Injective (indexMap C t h ℓ j hj) := by
  classical
  letI := t.tables.field h.1
  intro j hj
  exact fun _ _ e => (torsionList_nodup t h C.a C.b ℓ).injective_get
    (comparison_injective C t h j hj (congrArg Subtype.val e))

private theorem indexMap_surjective_of_contains (ℓ : ℕ) :
    letI := t.tables.field h.1
    ∀ (j : Code n →+* AlgebraicClosure k)
      (hj : ∀ x, j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x)),
      (∀ Q : torsion E ℓ, ∀ i, coordinates Q.val i ∈ Set.range j) →
      Function.Surjective (indexMap C t h ℓ j hj) := by
  classical
  letI := t.tables.field h.1
  intro j hj hcontains Q
  obtain ⟨P, hP⟩ := comparison_lift C t h j hj Q.val (hcontains Q)
  have hker : ℓ • P = 0 := by
    apply comparison_injective C t h j hj
    rw [map_nsmul, map_zero, hP]
    exact Q.property
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_torsionList t h C.a C.b ℓ P).mpr hker)
  exact ⟨i, Subtype.ext (by change comparisonHom C t h j hj _ = Q.val; rw [hi, hP])⟩

end Comparison

private theorem coordinates_injective {k : Type u} [Field k] {E : Data k} :
    Function.Injective (coordinates (E := E) (L := AlgebraicClosure k)) := by
  intro P Q h
  cases P <;> cases Q
  · rfl
  · have h₂ := congrFun h 2
    simp [Specs.JointGeometry.ShortWeierstrass.coordinates] at h₂
  · have h₂ := congrFun h 2
    simp [Specs.JointGeometry.ShortWeierstrass.coordinates] at h₂
  · rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨congrFun h 0, congrFun h 1⟩

theorem finiteSearchTerminates : FiniteSearchTerminates.{u} := by
  classical
  intro k _ _ hp E ℓ hℓ hodd hpℓ q C
  obtain ⟨_, _, hcard, _⟩ := PrimeTorsion.primeToCharacteristicTorsion hp E ℓ hℓ hpℓ
  obtain ⟨L, hfin, hcontains⟩ := commonFiniteExtension hp E ℓ hℓ hodd hpℓ
  letI := hfin
  letI := Fintype.ofFinite L
  let n := Fintype.card L
  let e : Code n ≃ L := (codeEquiv _).symm.trans (Fintype.equivFin L).symm
  let t : Extension q n :=
    ⟨transportTables e, fun x => e.symm (algebraMap k L (C.decode x))⟩
  have ht : t.Valid C.tables := by
    letI := C.tables.field C.valid
    refine ⟨transport_valid e, ?_, ?_, ?_, ?_⟩
    · exact congrArg (fun x : k => e.symm (algebraMap k L x)) C.decode.map_zero |>.trans
        (congrArg e.symm (map_zero (algebraMap k L)))
    · exact congrArg (fun x : k => e.symm (algebraMap k L x)) C.decode.map_one |>.trans
        (congrArg e.symm (map_one (algebraMap k L)))
    · intro x y
      change e.symm (algebraMap k L (C.decode (x + y))) =
        e.symm (e (e.symm (algebraMap k L (C.decode x))) + e (e.symm (algebraMap k L (C.decode y))))
      simp
    · intro x y
      change e.symm (algebraMap k L (C.decode (x * y))) =
        e.symm (e (e.symm (algebraMap k L (C.decode x))) * e (e.symm (algebraMap k L (C.decode y))))
      simp
  letI := t.tables.field ht.1
  let j : Code n →+* AlgebraicClosure k := L.val.toRingHom.comp (transportEquiv e).toRingHom
  have hj (x : Code q) : j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x) := by
    change (e (e.symm (algebraMap k L (C.decode x))) : AlgebraicClosure k) = _
    simp
  have hcover (Q : torsion E ℓ) (i : Fin 3) : coordinates Q.val i ∈ Set.range j := by
    refine ⟨e.symm ⟨coordinates Q.val i, hcontains Q i⟩, ?_⟩
    change (e (e.symm ⟨coordinates Q.val i, hcontains Q i⟩) : AlgebraicClosure k) = _
    simp
  have hb : Function.Bijective (indexMap C t ht ℓ j hj) :=
    ⟨indexMap_injective C t ht ℓ j hj, indexMap_surjective_of_contains C t ht ℓ j hj hcover⟩
  have hlength : (torsionList t ht C.a C.b ℓ).length = ℓ ^ 2 :=
    (Nat.card_fin _).symm.trans ((Nat.card_eq_of_bijective _ hb).trans hcard)
  exact ⟨n, stage_some_of_good ⟨ht, hlength⟩⟩

theorem successfulStageExact : SuccessfulStageExact.{u} := by
  classical
  intro k _ _ hp E ℓ hℓ _ hpℓ q n C t ⟨ht, hlength⟩
  obtain ⟨_, hfinite, hcard, _⟩ := PrimeTorsion.primeToCharacteristicTorsion hp E ℓ hℓ hpℓ
  letI := hfinite
  letI := t.tables.field ht.1
  letI := (baseHom C t ht).toAlgebra
  haveI : Algebra.IsAlgebraic k (Code n) := Algebra.IsAlgebraic.of_finite k (Code n)
  let f : Code n →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let j := f.toRingHom
  have hj (x : Code q) : j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x) := by
    simpa [RingHom.algebraMap_toAlgebra, baseHom, j] using f.commutes (C.decode x)
  have hsurj : Function.Surjective (indexMap C t ht ℓ j hj) :=
    (indexMap_injective C t ht ℓ j hj).bijective_of_nat_card_le
      (by rw [Nat.card_fin, hlength, hcard]) |>.2
  refine ⟨ht, j, hj, torsionList_nodup t ht C.a C.b ℓ, ?_⟩
  intro Q
  constructor
  · intro hQ
    obtain ⟨i, hi⟩ := hsurj ⟨Q, hQ⟩
    let P := (torsionList t ht C.a C.b ℓ).get i
    refine ⟨P, List.get_mem _ _, fun ix => ?_⟩
    have he : comparisonHom C t ht j hj P = Q := congrArg Subtype.val hi
    have hc := (comparison_coords C t ht j hj P ix).symm
    rw [he] at hc
    exact hc
  · rintro ⟨P, hP, he⟩
    have heq : Q = comparisonHom C t ht j hj P :=
      coordinates_injective (funext (fun i => (he i).symm.trans
        (comparison_coords C t ht j hj P i).symm))
    change ℓ • Q = 0
    rw [heq, ← map_nsmul, (mem_torsionList t ht C.a C.b ℓ _).mp hP, map_zero]

theorem quotientPresentation : QuotientPresentation.{u} := by
  intro k _ E q n C t ht
  letI := C.tables.field C.valid
  letI := t.tables.field ht.1
  letI := (baseHom C t ht).toAlgebra
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top k (Code n)
  have hi : IsIntegral k x := IsIntegral.of_finite k x
  let e := (IntermediateField.adjoinRootEquivAdjoin k hi).trans
    ((IntermediateField.equivOfEq hx).trans IntermediateField.topEquiv)
  refine ⟨minpoly k x, minpoly.monic hi, minpoly.irreducible hi, e.toRingEquiv, ?_⟩
  intro r
  exact e.commutes r

end

/-- Run the exhaustive finite test and return a verified presentation of the full kernel. -/
def findTorsionExtension {k : Type u} [Field k] [Finite k] (hp : 3 < ringChar k)
    (E : Data k) (ℓ : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (hne : ℓ ≠ ringChar k)
    {q : ℕ} (C : Labeling E q) :
    Σ n, {t : Extension q n // Good C.tables C.a C.b ℓ t ∧ Exact C ℓ t} :=
  let found := search C.tables C.a C.b ℓ (finiteSearchTerminates hp E ℓ hℓ hodd hne C)
  let good := good_of_stage found.2.property
  ⟨found.1, ⟨found.2.val, good, successfulStageExact hp E ℓ hℓ hodd hne C found.2.val good⟩⟩

end JointGeometry.ShortWeierstrass.FiniteTest
