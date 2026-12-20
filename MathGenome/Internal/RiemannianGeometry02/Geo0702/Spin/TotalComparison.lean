import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TotalComparison
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open scoped Classical

namespace Geo0702.TotalComparison
open Spec
set_option allowUnsafeReducibility true in
attribute [local reducible] CoverComplex.Spec.total HomologicalComplex₂.flip HomologicalComplex.single

universe u w
variable {R : Type u} [CommRing R]

abbrev CC := CochainComplex (ModuleCat.{w} R) ℕ

open ShortComplex in
private theorem shortQuasiIso_iff {S T : ShortComplex (ModuleCat.{w} R)} (f : S ⟶ T) :
    ShortComplex.QuasiIso f ↔
      (∀ x : S.X₂, S.g x = 0 → (∃ b, T.f b = f.τ₂ x) → ∃ a, S.f a = x) ∧
      (∀ y : T.X₂, T.g y = 0 → ∃ x : S.X₂, S.g x = 0 ∧ ∃ b, f.τ₂ x - y = T.f b) := by
  let cycle (U : ShortComplex (ModuleCat.{w} R)) (x : U.X₂) (hx : U.g x = 0) :
      U.cycles := U.moduleCatCyclesIso.inv ⟨x, hx⟩
  have ci (U : ShortComplex (ModuleCat.{w} R)) (x : U.X₂) (hx : U.g x = 0) :
      U.iCycles (cycle U x hx) = x := by
    exact U.moduleCatCyclesIso_inv_iCycles_apply ⟨x, hx⟩
  have inj (U : ShortComplex (ModuleCat.{w} R)) :
      Function.Injective U.iCycles := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hz (U : ShortComplex (ModuleCat.{w} R)) (z : U.cycles) :
      U.g (U.iCycles z) = 0 := by
    have h := congrArg (fun g : U.cycles ⟶ U.X₃ => g z) U.iCycles_g
    exact h
  have hc (z : S.cycles) : T.iCycles (cyclesMap f z) = f.τ₂ (S.iCycles z) := by
    exact congrArg (fun g : S.cycles ⟶ T.X₂ => g z) (cyclesMap_i f)
  have hm (z : S.cycles) :
      homologyMap f (S.homologyπ z) = T.homologyπ (cyclesMap f z) := by
    exact congrArg (fun g : S.cycles ⟶ T.homology => g z) (homologyπ_naturality f)
  have hs (U : ShortComplex (ModuleCat.{w} R)) :
      Function.Surjective U.homologyπ := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hb (U : ShortComplex (ModuleCat.{w} R)) (z : U.cycles) :
      U.homologyπ z = 0 ↔ ∃ a, U.f a = U.iCycles z := by
    have e : Function.Exact U.toCycles U.homologyπ :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
        (ShortComplex.mk U.toCycles U.homologyπ U.toCycles_comp_homologyπ)).mp
        (ShortComplex.exact_of_g_is_cokernel _ U.homologyIsCokernel)
    rw [e]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (congrArg (fun g : U.X₁ ⟶ U.X₂ => g a) U.toCycles_i).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, inj U ((congrArg (fun g : U.X₁ ⟶ U.X₂ => g a) U.toCycles_i).trans ha)⟩
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hi, hj⟩
    constructor
    · intro x hx hb'
      let z := cycle S x hx
      have hzero : T.homologyπ (cyclesMap f z) = 0 :=
        (hb T _).2 (by rwa [hc, ci])
      have : S.homologyπ z = 0 := hi (by rw [hm, hzero, map_zero])
      simpa only [z, ci] using (hb S z).1 this
    · intro y hy
      obtain ⟨t, ht⟩ := hj (T.homologyπ (cycle T y hy))
      obtain ⟨z, rfl⟩ := hs S t
      rw [hm, ← sub_eq_zero, ← map_sub] at ht
      obtain ⟨b, hb'⟩ := (hb T _).1 ht
      exact ⟨S.iCycles z, hz S z, b, by simpa only [map_sub, hc, ci] using hb'.symm⟩
  · rintro ⟨hi, hj⟩
    constructor
    · apply (injective_iff_map_eq_zero (homologyMap f).hom).2
      intro t ht
      obtain ⟨z, rfl⟩ := hs S t
      rw [hm] at ht
      apply (hb S z).2
      apply hi _ (hz S z)
      simpa only [hc] using (hb T _).1 ht
    · intro t
      obtain ⟨z, rfl⟩ := hs T t
      obtain ⟨x, hx, b, hb'⟩ := hj _ (hz T z)
      refine ⟨S.homologyπ (cycle S x hx), ?_⟩
      rw [hm, ← sub_eq_zero, ← map_sub]
      apply (hb T _).2
      exact ⟨b, by simpa only [map_sub, hc, ci] using hb'.symm⟩

private def CycleComparison {K L : CC.{u,w} (R := R)} (f : K ⟶ L) (q : ℕ) : Prop :=
  (∀ x : K.X q, K.d q (q+1) x = 0 →
    (∃ b, L.d (q-1) q b = f.f q x) → ∃ a, K.d (q-1) q a = x) ∧
  (∀ y : L.X q, L.d q (q+1) y = 0 →
    ∃ x : K.X q, K.d q (q+1) x = 0 ∧ ∃ b, f.f q x - y = L.d (q-1) q b)

private theorem cycleComparison_iff {K L : CC.{u,w} (R := R)} (f : K ⟶ L) (q : ℕ) :
    QuasiIsoAt f q ↔ CycleComparison f q := by
  rw [quasiIsoAt_iff' f (q-1) q (q+1) (by cases q <;> simp) (by simp)]
  exact shortQuasiIso_iff _


private theorem finiteDiagonal (n : ℕ) :
    Finite {pq : ℕ × ℕ // pq.1 + pq.2 = n} := by
  apply Finite.of_injective (f := fun pq => (⟨pq.1.1, by have := pq.2; omega⟩ : Fin (n+1)))
  intro a b h
  apply Subtype.ext
  have h' := congrArg Fin.val h
  exact Prod.ext h' (by have := a.2; have := b.2; dsimp at h'; omega)

private abbrev inclusion (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n) :
    (K.X p).X q ⟶ (Total K).X n := K.ιTotal (up ℕ) p q n h

private def projection (K : Grid.{u,w} R) (p q n : ℕ) :
    (Total K).X n ⟶ (K.X p).X q :=
  K.totalDesc (fun i j _ =>
    if h : i = p ∧ j = q then eqToHom (by rw [h.1, h.2]) else 0)

private theorem inclusion_projection (K : Grid.{u,w} R) (i j p q n : ℕ) (h : i+j=n) :
    inclusion K i j n h ≫ projection K p q n =
      if e : i = p ∧ j = q then eqToHom (by rw [e.1, e.2]) else 0 :=
  K.ι_totalDesc _ i j h

private theorem coordinates_ext (K : Grid.{u,w} R) (n : ℕ) {x y : (Total K).X n}
    (h : ∀ p q, p+q=n → projection K p q n x = projection K p q n y) : x = y := by
  have := finiteDiagonal n
  let := Fintype.ofFinite {pq : ℕ × ℕ // pq.1 + pq.2 = n}
  let xform : (Total K).X n ⟶ (Total K).X n :=
    ∑ a : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
      projection K a.1.1 a.1.2 n ≫ inclusion K a.1.1 a.1.2 n a.2
  have hid : xform = 𝟙 _ := by
    apply HomologicalComplex₂.total.hom_ext (K := K) (up ℕ)
    intro i j hij
    change i+j=n at hij
    change inclusion K i j n hij ≫ xform = inclusion K i j n hij ≫ 𝟙 _
    classical
    simp only [xform, Preadditive.comp_sum, ← Category.assoc, inclusion_projection, Category.comp_id]
    rw [Finset.sum_eq_single (⟨(i,j),hij⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = n})]
    · simp
    · rintro ⟨⟨p,q⟩,hpq⟩ _ hne
      have h' : ¬ (i = p ∧ j = q) := by
        rintro ⟨rfl,rfl⟩
        exact hne rfl
      simp [h']
    · simp
  have use (z : (Total K).X n) :
      (∑ a : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        inclusion K a.1.1 a.1.2 n a.2 (projection K a.1.1 a.1.2 n z)) = z := by
    simpa only [xform, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.comp_apply, ModuleCat.id_apply] using
      congrArg (fun f : (Total K).X n ⟶ (Total K).X n => f z) hid
  rw [← use x, ← use y]
  exact Finset.sum_congr rfl (fun a _ => congrArg _ (h _ _ a.2))

private theorem map_projection {K L : Grid.{u,w} R} (f : K ⟶ L) (p q n : ℕ) :
    (totalMap f).f n ≫ projection L p q n = projection K p q n ≫ (f.f p).f q := by
  apply HomologicalComplex₂.total.hom_ext (K := K) (up ℕ)
  intro i j hij
  simp only [totalMap, HomologicalComplex₂.ιTotal_map_assoc]
  change (f.f i).f j ≫ (inclusion L i j n hij ≫ projection L p q n) =
    inclusion K i j n hij ≫ (projection K p q n ≫ (f.f p).f q)
  rw [← Category.assoc (inclusion K _ _ _ _), inclusion_projection, inclusion_projection]
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · simp [h]


private theorem projection_inclusion_same (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n)
    (a : (K.X p).X q) : projection K p q n (inclusion K p q n h a) = a := by
  have e : inclusion K p q n h ≫ projection K p q n = 𝟙 _ := by
    rw [inclusion_projection]
    simp
  exact congrArg (fun f : (K.X p).X q ⟶ (K.X p).X q => f a) e

private theorem projection_inclusion_ne (K : Grid.{u,w} R) (i j p q n : ℕ) (h : i+j=n)
    (h' : i ≠ p ∨ j ≠ q) (a : (K.X i).X j) :
    projection K p q n (inclusion K i j n h a) = 0 := by
  have e : inclusion K i j n h ≫ projection K p q n = 0 := by
    rw [inclusion_projection, dite_eq_right (by tauto)]
  exact congrArg (fun f : (K.X i).X j ⟶ (K.X p).X q => f a) e

private theorem map_projection_apply {K L : Grid.{u,w} R} (f : K ⟶ L) (p q n : ℕ)
    (x : (Total K).X n) :
    projection L p q n ((totalMap f).f n x) = (f.f p).f q (projection K p q n x) :=
  congrArg (fun g : (Total K).X n ⟶ (L.X p).X q => g x) (map_projection f p q n)

private theorem differential_inclusion (K : Grid.{u,w} R) (i j n : ℕ) (h : i+j=n)
    (a : (K.X i).X j) :
    (Total K).d n (n+1) (inclusion K i j n h a) =
      inclusion K (i+1) j (n+1) (by omega) ((K.d i (i+1)).f j a) +
      (-1 : ℤˣ)^i • inclusion K i (j+1) (n+1) (by omega) ((K.X i).d j (j+1) a) := by
  simpa [ModuleCat.comp_apply, LinearMap.add_apply,
    Units.smul_def, ModuleCat.hom_zsmul] using
    congrArg (fun g : (K.X i).X j ⟶ (Total K).X (n+1) => g a)
      (CoverComplex.total_d_on_summand (K := K) i j n h)

private theorem linear_differential (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n+1) :
    (Total K).d n (n+1) ≫ projection K p q (n+1) =
      (if p = 0 then 0 else
        projection K (p-1) q n ≫ (K.d (p-1) p).f q) +
      (if q = 0 then 0 else
        (-1 : ℤˣ)^p • (projection K p (q-1) n ≫ (K.X p).d (q-1) q)) := by
  apply HomologicalComplex₂.total.hom_ext (K := K) (up ℕ)
  intro i j hij
  change i+j=n at hij
  change inclusion K i j n hij ≫ _ = _
  rw [← Category.assoc, CoverComplex.total_d_on_summand (K := K) i j n hij]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp, Category.assoc]
  congr 1
  · by_cases he : i+1=p ∧ j=q
    · obtain ⟨rfl,rfl⟩ := he
      simp [inclusion_projection, ← Category.assoc]
    · rw [inclusion_projection, dite_eq_right he, comp_zero]
      split_ifs with hp
      · simp
      · rw [← Category.assoc, inclusion_projection, dite_eq_right (by omega), zero_comp]
  · rw [show K.ιTotal (up ℕ) i (j+1) (n+1) _ = inclusion K i (j+1) (n+1) (by omega) from rfl,
      inclusion_projection]
    by_cases he : i=p ∧ j+1=q
    · obtain ⟨rfl,rfl⟩ := he
      simp [Linear.comp_units_smul, inclusion_projection, ← Category.assoc]
    · rw [dite_eq_right he, comp_zero, smul_zero]
      split_ifs with hq
      · simp
      · rw [Linear.comp_units_smul, ← Category.assoc, inclusion_projection,
          dite_eq_right (by omega), zero_comp, smul_zero]


private local instance : TotalComplexShapeSymmetry (up ℕ) (up ℕ) (up ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1) ^ (p*q)
  σ_ε₁ := by
    intro p p' hp q
    change p+1 = p' at hp
    subst p'
    change (-1 : ℤˣ)^(p*q) * 1 = (-1 : ℤˣ)^q * (-1 : ℤˣ)^((p+1)*q)
    rw [mul_one, Nat.add_mul, Nat.one_mul, pow_add, mul_left_comm, ← pow_add, ← Nat.mul_two,
      pow_mul]
    simp
  σ_ε₂ := by
    intro p q q' hq
    change q+1=q' at hq
    subst q'
    change (-1 : ℤˣ)^(p*q) * (-1 : ℤˣ)^p = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [Nat.mul_add, Nat.mul_one, pow_add, one_mul]

open HomologicalComplex₂ in
private theorem rowComparison_of_column (compare : columnComparison_type.{u,w}) :
    rowComparison_type.{u,w} := by
  intro R _ K L f hf
  let g : K.flip ⟶ L.flip := (HomologicalComplex₂.flipFunctor (ModuleCat.{w} R) (up ℕ) (up ℕ)).map f
  have hg : QuasiIso (totalMap g) := compare g hf
  let eK := K.totalFlipIso (up ℕ)
  let eL := L.totalFlipIso (up ℕ)
  have eq : totalMap g ≫ eL.hom = eK.hom ≫ totalMap f := by
    ext n : 1
    apply HomologicalComplex₂.total.hom_ext (K := K.flip) (up ℕ)
    intro q p h
    change _ ≫ (total.map g (up ℕ)).f n ≫ (L.totalFlipIso (up ℕ)).hom.f n =
      _ ≫ (K.totalFlipIso (up ℕ)).hom.f n ≫ (total.map f (up ℕ)).f n
    rw [ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, ιTotal_totalFlipIso_f_hom_assoc]
    change (f.f p).f q ≫ (_ • L.ιTotal (up ℕ) p q n _) =
      (_ • K.ιTotal (up ℕ) p q n _) ≫ (total.map f (up ℕ)).f n
    rw [Linear.comp_units_smul, Linear.units_smul_comp, ιTotal_map]
  have hcomp : QuasiIso (eK.hom ≫ totalMap f) := by
    rw [← eq]
    exact (quasiIso_iff_comp_right (totalMap g) eL.hom).2 hg
  exact (quasiIso_iff_comp_left eK.hom _).mp hcomp

private theorem shiftedColumnComparison_of_column (compare : columnComparison_type.{u,w}) :
    shiftedColumnComparison_type.{u,w} := by
  intro R _ K L f r B s e h
  apply compare f
  intro p
  exact (quasiIso_iff_comp_left (e p).inv (f.f p)).mp (h p)


private def VanishesBefore (K : Grid.{u,w} R) (n p : ℕ) (x : (Total K).X n) : Prop :=
  ∀ i j, i+j=n → i<p → projection K i j n x = 0

private theorem differential_at_head (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n)
    (x : (Total K).X n) (hx : VanishesBefore K n p x) :
    projection K p (q+1) (n+1) ((Total K).d n (n+1) x) =
      (-1 : ℤˣ)^p • ((K.X p).d q (q+1) (projection K p q n x)) := by
  have e := congrArg (fun f : (Total K).X n ⟶ (K.X p).X (q+1) => f x)
    (linear_differential K p (q+1) n (by omega))
  by_cases hp : p=0
  · simpa [ModuleCat.comp_apply, Units.smul_def, hp] using e
  · have he := hx (p-1) (q+1) (by omega) (by omega)
    simpa [ModuleCat.comp_apply, Units.smul_def, hp, he] using e

private theorem d_square_apply (K : CC.{u,w} (R := R)) (i j k : ℕ) (a : K.X i) :
    K.d j k (K.d i j a) = 0 :=
  congrArg (fun f : K.X i ⟶ K.X k => f a) (K.d_comp_d i j k)

private theorem comm_apply {K L : CC.{u,w} (R := R)} (f : K ⟶ L) (i j : ℕ) (a : K.X i) :
    L.d i j (f.f i a) = f.f j (K.d i j a) :=
  congrArg (fun g : K.X i ⟶ L.X j => g a) (f.comm i j)

private theorem map_unit_smul {A B : ModuleCat.{w} R} (f : A ⟶ B) (s : ℤˣ) (a : A) :
    f (s • a) = s • f a := by
  simpa only [Units.smul_def] using map_zsmul f.hom (s : ℤ) a

/-- Solve the two equations for a boundary in the cone of a column map. -/
private theorem lift_pair_in_column {K L : CC.{u,w} (R := R)} (f : K ⟶ L) (hf : QuasiIso f)
    (q : ℕ) (s : ℤˣ) (x : K.X (q+1)) (y : L.X q)
    (hx : K.d (q+1) (q+2) x = 0) (hy : f.f (q+1) x = s • L.d q (q+1) y) :
    ∃ a : K.X q, ∃ b : L.X (q-1),
      s • K.d q (q+1) a = x ∧ f.f q a - y = s • L.d (q-1) q b := by
  have cq (j : ℕ) := (cycleComparison_iff f j).mp (hf.quasiIsoAt j)
  have hboundary : ∃ c : K.X q, K.d q (q+1) c = x := by
    exact (cq (q+1)).1 x hx
      ⟨s • y, by
        rw [map_unit_smul]
        exact hy.symm⟩
  obtain ⟨c, hc⟩ := hboundary
  let a₀ := s⁻¹ • c
  have ha₀ : s • K.d q (q+1) a₀ = x := by dsimp only [a₀]; rw [map_unit_smul, smul_inv_smul, hc]
  have hclosed : L.d q (q+1) (f.f q a₀ - y) = 0 := by
    rw [map_sub, sub_eq_zero, comm_apply]
    apply (MulAction.injective s)
    dsimp only
    rw [← map_unit_smul, ha₀, hy]
  obtain ⟨z, hz, b, hb⟩ := (cq q).2 _ hclosed
  refine ⟨a₀-z, -(s⁻¹ • b), ?_, ?_⟩
  · simp [map_sub, hz, ha₀]
  · rw [map_neg, smul_neg, map_unit_smul, smul_inv_smul, ← hb, map_sub]
    abel


private theorem inclusion_vanishes (K : Grid.{u,w} R) {p q n : ℕ} (h : p+q=n)
    (a : (K.X p).X q) : VanishesBefore K n p (inclusion K p q n h a) :=
  fun i j _ hi => projection_inclusion_ne K p q i j n h (Or.inl (by omega)) a

private theorem differential_inclusion_vanishes (K : Grid.{u,w} R) {p q n : ℕ} (h : p+q=n)
    (a : (K.X p).X q) :
    VanishesBefore K (n+1) p ((Total K).d n (n+1) (inclusion K p q n h a)) := by
  intro i j _ hi
  rw [differential_inclusion, map_add, map_unit_smul,
    projection_inclusion_ne K (p+1) q i j _ _ (Or.inl (by omega)),
    projection_inclusion_ne K p (q+1) i j _ _ (Or.inl (by omega))]
  simp

private def liftPrevious (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n)
    (b : (K.X p).X (q-1)) : (Total K).X (n-1) :=
  if hq : 0<q then inclusion K p (q-1) (n-1) (by omega) b else 0

private theorem previous_vanishes (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n)
    (b : (K.X p).X (q-1)) :
    VanishesBefore K n p ((Total K).d (n-1) n (liftPrevious K p q n h b)) := by
  by_cases hq : q=0
  · intro i j _ _
    simp [liftPrevious, hq]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simpa only [liftPrevious, dite_eq_left (show 0<q by omega), Nat.succ_sub_one, Nat.add_sub_cancel] using
      differential_inclusion_vanishes K (show p+(q-1)=n by omega) b

private theorem previous_at_head (K : Grid.{u,w} R) (p q n : ℕ) (h : p+q=n)
    (b : (K.X p).X (q-1)) :
    projection K p q n ((Total K).d (n-1) n (liftPrevious K p q n h b)) =
      (-1 : ℤˣ)^p • ((K.X p).d (q-1) q b) := by
  cases q with
  | zero =>
    simp [liftPrevious]
  | succ q =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have he : p+q=n := by omega
    simpa only [liftPrevious, dite_eq_left (Nat.zero_lt_succ q), Nat.succ_sub_one, Nat.add_sub_cancel,
      projection_inclusion_same] using
      differential_at_head K p q n he _ (inclusion_vanishes K he (show (K.X p).X q from b))

/-- Subtract a cone boundary supported in column `p`, killing that column
while preserving vanishing in every earlier column. -/
private theorem peel_pair {K L : Grid.{u,w} R} (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p))
    (p q n : ℕ) (h : p+q=n) (x : (Total K).X (n+1)) (y : (Total L).X n)
    (hx : (Total K).d (n+1) (n+2) x = 0)
    (hy : (totalMap f).f (n+1) x = (Total L).d n (n+1) y)
    (vx : VanishesBefore K (n+1) p x) (vy : VanishesBefore L n p y) :
    ∃ a : (Total K).X n, ∃ b : (Total L).X (n-1),
      VanishesBefore K (n+1) (p+1) (x-(Total K).d n (n+1) a) ∧
      VanishesBefore L n (p+1) (y-((totalMap f).f n a-(Total L).d (n-1) n b)) := by
  let x₀ := projection K p (q+1) (n+1) x
  let y₀ := projection L p q n y
  have h₁ := differential_at_head K p (q+1) (n+1) (by omega) x vx
  rw [hx, map_zero] at h₁
  have h₂ := congrArg (fun z => projection L p (q+1) (n+1) z) hy
  rw [map_projection_apply, differential_at_head L p q n h y vy] at h₂
  obtain ⟨a₀,b₀,ha,hb⟩ := lift_pair_in_column (f.f p) (hf p) q ((-1 : ℤˣ)^p) x₀ y₀
    (MulAction.injective ((-1 : ℤˣ)^p) (by simpa only [smul_zero] using h₁.symm))
    h₂
  let a := inclusion K p q n h a₀
  let b := liftPrevious L p q n h b₀
  refine ⟨a,b,?_,?_⟩
  · intro i j hij hi
    rw [map_sub]
    by_cases he : i=p
    · subst i
      have he' : j=q+1 := by omega
      subst j
      rw [differential_at_head K p q n h a (inclusion_vanishes K h a₀)]
      rw [projection_inclusion_same, ha, sub_self]
    · rw [vx i j hij (by omega), differential_inclusion_vanishes K h a₀ i j hij (by omega), sub_zero]
  · intro i j hij hi
    rw [map_sub, map_sub, map_projection_apply]
    by_cases he : i=p
    · subst i
      have he' : j=q := by omega
      subst j
      rw [projection_inclusion_same, previous_at_head]
      change y₀ - ((f.f p).f q a₀ - (-1 : ℤˣ)^p • ((L.X p).d (q-1) q b₀)) = 0
      rw [sub_eq_iff_eq_add.mp hb]
      abel
    · rw [vy i j hij (by omega), inclusion_vanishes K h a₀ i j hij (by omega),
        previous_vanishes L p q n h b₀ i j hij (by omega), map_zero, sub_zero, sub_zero]


/-- Eliminate columns through `n`. The leftover component of `x` lives in
column `n+1` and vertical degree zero, where injectivity in cohomology kills it. -/
private theorem lift_total_pair {K L : Grid.{u,w} R} (f : K ⟶ L)
    (hf : ∀ p, QuasiIso (f.f p)) (n : ℕ)
    (x : (Total K).X (n+1)) (y : (Total L).X n)
    (hx : (Total K).d (n+1) (n+2) x = 0)
    (hy : (totalMap f).f (n+1) x = (Total L).d n (n+1) y) :
    ∃ a : (Total K).X n, ∃ b : (Total L).X (n-1),
      (Total K).d n (n+1) a = x ∧ (totalMap f).f n a - y = (Total L).d (n-1) n b := by
  let F := totalMap f
  let e := (Total L).d (n-1) n
  let d := (Total K).d n (n+1)
  have step (p : ℕ) (hp : p≤n+1) : ∃ a : (Total K).X n, ∃ b : (Total L).X (n-1),
      VanishesBefore K (n+1) p (x-d a) ∧
      VanishesBefore L n p (y-(F.f n a-e b)) := by
    induction p with
    | zero => exact ⟨0, 0, fun _ _ _ hi => by omega, fun _ _ _ hi => by omega⟩
    | succ p ih =>
      have hp' : p≤n := by omega
      obtain ⟨a,b,hxa,hyb⟩ := ih (by omega)
      have hxr : (Total K).d (n+1) (n+2) (x-d a) = 0 := by
        rw [map_sub, hx, show (Total K).d (n+1) (n+2) (d a) = 0 from d_square_apply _ _ _ _ _, sub_zero]
      have hyr : F.f (n+1) (x-d a) = (Total L).d n (n+1) (y-(F.f n a-e b)) := by
        rw [map_sub, map_sub, map_sub, hy, comm_apply F n (n+1),
          show (Total L).d n (n+1) (e b) = 0 from d_square_apply _ _ _ _ _, sub_zero]
      obtain ⟨a',b',ha',hb'⟩ := peel_pair f hf p (n-p) n (by omega)
        (x-d a) (y-(F.f n a-e b)) hxr hyr hxa hyb
      have ex : x - d (a+a') = (x-d a)-d a' := by rw [map_add]; abel
      have ey : y - (F.f n (a+a')-e (b+b')) =
          (y-(F.f n a-e b))-(F.f n a'-e b') := by rw [map_add, map_add]; abel
      exact ⟨a+a', b+b', ex ▸ ha', ey ▸ hb'⟩
  obtain ⟨a,b,hxa,hyb⟩ := step (n+1) (le_refl _)
  have hy' : y-(F.f n a-e b) = 0 := by
    apply coordinates_ext L n
    intro i j hij
    rw [hyb i j hij (by omega), map_zero]
  have hxr : (Total K).d (n+1) (n+2) (x-d a) = 0 := by
    rw [map_sub, hx, show (Total K).d (n+1) (n+2) (d a) = 0 from d_square_apply _ _ _ _ _, sub_zero]
  have hfx : F.f (n+1) (x-d a) = 0 := by
    have h := congrArg (fun z => (Total L).d n (n+1) z) hy'
    rw [map_sub, map_sub, map_zero, comm_apply F n (n+1), ← hy,
      show (Total L).d n (n+1) (e b) = 0 from d_square_apply _ _ _ _ _, sub_zero, ← map_sub] at h
    exact h
  have hlast : projection K (n+1) 0 (n+1) (x-d a) = 0 := by
    let z := projection K (n+1) 0 (n+1) (x-d a)
    have hc := differential_at_head K (n+1) 0 (n+1) (Nat.add_zero _) _ hxa
    rw [hxr, map_zero] at hc
    have hcz : (K.X (n+1)).d 0 1 z = 0 :=
      MulAction.injective ((-1 : ℤˣ)^(n+1)) (by simpa only [smul_zero] using hc.symm)
    have hm := map_projection_apply f (n+1) 0 (n+1) (x-d a)
    rw [hfx, map_zero] at hm
    obtain ⟨c,hc'⟩ := ((cycleComparison_iff (f.f (n+1)) 0).mp
      ((hf (n+1)).quasiIsoAt 0)).1 z hcz ⟨0, by simpa only [map_zero] using hm⟩
    have hz : (K.X (n+1)).d 0 0 = 0 := (K.X (n+1)).shape _ _ (by simp)
    change z = 0
    simpa only [Nat.zero_sub, hz, ModuleCat.hom_zero, LinearMap.zero_apply] using hc'.symm
  have hx' : x-d a = 0 := by
    apply coordinates_ext K (n+1)
    intro i j hij
    rw [map_zero]
    by_cases hi : i<n+1
    · exact hxa i j hij hi
    · obtain rfl : i=n+1 := by omega
      obtain rfl : j=0 := by omega
      exact hlast
  refine ⟨a,b,(sub_eq_zero.mp hx').symm,?_⟩
  change F.f n a - y = e b
  have hh := sub_eq_zero.mp hy'
  rw [hh]
  abel

theorem columnComparison : columnComparison_type.{u,w} := by
  intro R _ K L f hf
  let F := totalMap f
  refine ⟨fun n => (cycleComparison_iff F n).mpr ⟨?_,?_⟩⟩
  · intro x hx ⟨y,hy⟩
    cases n with
    | zero =>
      have hL : (Total L).d 0 0 = 0 := (Total L).shape _ _ (by simp)
      have hK : (K.X 0).d 0 0 = 0 := (K.X 0).shape _ _ (by simp)
      have hm := map_projection_apply f 0 0 0 x
      have hx' := differential_at_head K 0 0 0 rfl x (fun _ _ _ hi => by omega)
      rw [hx, map_zero, pow_zero, one_smul] at hx'
      have hf0 : F.f 0 x = 0 := by simpa [hL] using hy.symm
      rw [hf0, map_zero] at hm
      obtain ⟨a,ha⟩ := ((cycleComparison_iff (f.f 0) 0).mp ((hf 0).quasiIsoAt 0)).1
        _ hx'.symm ⟨0, by simpa only [map_zero] using hm⟩
      have hcoord : projection K 0 0 0 x = 0 := by simpa [hK] using ha.symm
      have he : x = 0 := by
        apply coordinates_ext K 0
        intro i j hij
        obtain rfl : i=0 := by omega
        obtain rfl : j=0 := by omega
        simpa only [map_zero] using hcoord
      exact ⟨0, by simp [he]⟩
    | succ n =>
      have hy' : F.f (n+1) x = (Total L).d n (n+1) y := hy.symm
      obtain ⟨a,_,ha,_⟩ := lift_total_pair f hf n x y hx hy'
      exact ⟨a,ha⟩
  · intro y hy
    obtain ⟨a,b,ha,hb⟩ := lift_total_pair f hf n 0 y (map_zero _)
      (by rw [map_zero, hy])
    exact ⟨a,ha,b,hb⟩

theorem rowComparison : rowComparison_type.{u,w} :=
  rowComparison_of_column columnComparison

theorem shiftedColumnComparison : shiftedColumnComparison_type.{u,w} :=
  shiftedColumnComparison_of_column columnComparison


private theorem zero_column_projection (A : CC.{u,w} (R := R)) (p q n : ℕ) (hp : p ≠ 0) :
    projection ((CochainComplex.single₀ (CC.{u,w} (R := R))).obj A) p q n = 0 := by
  have hz : IsZero (((CochainComplex.single₀ (CC.{u,w} (R := R))).obj A).X p) :=
    isZero_single_obj_X (up ℕ) 0 A p hp
  exact ((HomologicalComplex.eval (ModuleCat.{w} R) (up ℕ) q).map_isZero hz).eq_of_tgt _ _

private theorem singleColumn_inclusion_isIso (A : CC.{u,w} (R := R)) (n : ℕ) :
    IsIso (inclusion ((CochainComplex.single₀ (CC.{u,w} (R := R))).obj A) 0 n n (Nat.zero_add n)) := by
  let S : Grid.{u,w} R := (CochainComplex.single₀ (CC.{u,w} (R := R))).obj A
  let ι := inclusion S 0 n n (Nat.zero_add n)
  let π := projection S 0 n n
  refine ⟨⟨π, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    ext x : 1
    exact projection_inclusion_same S 0 n n (Nat.zero_add n) x
  · apply ModuleCat.hom_ext
    ext x : 1
    change ι (π x) = x
    apply coordinates_ext S n
    intro p q h
    by_cases hp : p=0
    · subst p
      obtain rfl : q=n := by omega
      exact projection_inclusion_same S 0 _ _ (Nat.zero_add _) (π x)
    · rw [show projection S p q n = 0 from zero_column_projection A p q n hp]
      rfl

private theorem rowAugmentationQuasiIso {K : Grid.{u,w} R} {A : CC.{u,w} (R := R)}
    (a : ∀ q, A.X q ⟶ (K.X 0).X q) (f : A ⟶ Total K)
    (hf : ∀ q, f.f q = a q ≫ inclusion K 0 q q (Nat.zero_add q))
    (h : ExactAugmentedRows A a) : QuasiIso f := by
  let S : Grid.{u,w} R := (CochainComplex.single₀ (CC.{u,w} (R := R))).obj A
  have hzero (q : ℕ) : a q ≫ (K.d 0 1).f q = 0 := by
    apply ModuleCat.hom_ext
    ext x : 1
    exact (h q).2.1 _ |>.2 ⟨x,rfl⟩
  let a₀ : A ⟶ K.X 0 := CochainComplex.ofHom a (by
    intro q
    apply ModuleCat.hom_ext
    ext x : 1
    change (K.X 0).d q (q+1) (a q x) = a (q+1) (A.d q (q+1) x)
    have hh := comm_apply f q (q+1) x
    rw [hf, hf] at hh
    change (Total K).d q (q+1) (inclusion K 0 q q (Nat.zero_add q) (a q x)) =
      inclusion K 0 (q+1) (q+1) (Nat.zero_add _) (a (q+1) (A.d q (q+1) x)) at hh
    rw [differential_inclusion] at hh
    have hz : (K.d 0 1).f q (a q x) = 0 :=
      congrArg (fun g : A.X q ⟶ (K.X 1).X q => g x) (hzero q)
    rw [hz, map_zero, zero_add, pow_zero, one_smul] at hh
    have ee := congrArg (fun z => projection K 0 (q+1) (q+1) z) hh
    simpa only [projection_inclusion_same] using ee)
  have ha₀ : a₀ ≫ K.d 0 1 = 0 := by
    ext q : 1
    exact hzero q
  let g : S ⟶ K := (CochainComplex.fromSingle₀Equiv K A).symm ⟨a₀, ha₀⟩
  have hg₀ (q : ℕ) : (g.f 0).f q = a q := by
    change (g.f 0).f q = a₀.f q
    have e : g.f 0 = a₀ := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero a₀ ha₀
    exact congrArg (fun k : A ⟶ K.X 0 => k.f q) e
  let l : A ⟶ Total S := CochainComplex.ofHom
    (fun q => inclusion S 0 q q (Nat.zero_add q)) (by
      intro q
      change inclusion S 0 q q (Nat.zero_add q) ≫ (Total S).d q (q+1) =
        A.d q (q+1) ≫ inclusion S 0 (q+1) (q+1) (Nat.zero_add _)
      rw [CoverComplex.total_d_on_summand]
      have hz : (S.d 0 (0+1)).f q = 0 := rfl
      rw [hz, zero_comp, zero_add, pow_zero, one_smul]
      rfl)
  have hl : IsIso l := by
    have (q : ℕ) : IsIso (l.f q) := singleColumn_inclusion_isIso A q
    exact HomologicalComplex.Hom.isIso_of_components l
  have he : f = l ≫ totalMap g := by
    ext q : 1
    rw [hf q]
    change a q ≫ inclusion K 0 q q (Nat.zero_add q) =
      inclusion S 0 q q (Nat.zero_add q) ≫ (HomologicalComplex₂.total.map g (up ℕ)).f q
    rw [HomologicalComplex₂.ιTotal_map, hg₀]
  rw [he]
  apply (quasiIso_iff_comp_left l _).2
  apply rowComparison
  intro q
  let rowMap : S.flip.X q ⟶ K.flip.X q := ((HomologicalComplex₂.flipFunctor (ModuleCat.{w} R) (up ℕ) (up ℕ)).map g).f q
  refine ⟨fun p => (cycleComparison_iff rowMap p).2 ?_⟩
  cases p with
  | zero =>
    have hdK : (K.flip.X q).d 0 0 = 0 := (K.flip.X q).shape _ _ (by simp)
    constructor
    · rintro x _ ⟨b,hb⟩
      change (K.flip.X q).d 0 0 b = (g.f 0).f q x at hb
      rw [hdK] at hb
      have hb' : 0 = a q x := by
        change (0 : (K.X 0).X q ⟶ (K.X 0).X q) b = _ at hb
        simpa only [ModuleCat.hom_zero, LinearMap.zero_apply, hg₀] using hb
      have hx := (h q).1 (hb'.symm.trans (map_zero _).symm)
      exact ⟨0, (map_zero _).trans hx.symm⟩
    · intro y hy
      obtain ⟨x,hx⟩ := ((h q).2.1 y).1 hy
      refine ⟨x, ?_, 0, ?_⟩
      · change (0 : A.X q ⟶ (S.X 1).X q) x = 0
        rfl
      · change (g.f 0).f q x - y = (K.flip.X q).d 0 0 0
        rw [hg₀, hx, sub_self, map_zero]
  | succ p =>
    have hz : IsZero ((S.X (p+1)).X q) := by
      exact (HomologicalComplex.eval (ModuleCat.{w} R) (up ℕ) q).map_isZero
        (isZero_single_obj_X (up ℕ) 0 A (p+1) (by omega))
    constructor
    · intro x _ _
      have hx : x=0 := (ModuleCat.subsingleton_of_isZero hz).allEq _ _
      exact ⟨0, by rw [map_zero, hx]⟩
    · intro y hy
      obtain ⟨b,hb⟩ := ((h q).2.2 p y).1 hy
      refine ⟨0,map_zero _, -b, ?_⟩
      rw [map_zero, zero_sub]
      change -y = (K.d p (p+1)).f q (-b)
      rw [map_neg]
      exact congrArg Neg.neg hb.symm

theorem rowAugmentation : rowAugmentation_type.{u,w} := by
  intro R _ K A a f hf h
  exact rowAugmentationQuasiIso a f hf h


/-- Shift each column upward, extending by zero in the new low degrees. -/
def shiftedGrid (j : ℕ) (K : Grid.{u,w} R) : Grid.{u,w} R :=
  (((embeddingUp'Add (1 : ℕ) j).extendFunctor (ModuleCat.{w} R)).mapHomologicalComplex
    (up ℕ)).obj K

/-- The finite direct sum of bicomplexes with the indicated shifts in
vertical degree. A finite product represents the direct sum. -/
def shiftedGridSum (r : ℕ) (B : Fin r → Grid.{u,w} R)
    (s : Fin r → ℕ) : Grid.{u,w} R :=
  ∏ᶜ fun j => shiftedGrid (s j) (B j)

def shiftedGridSumColumn (r : ℕ) (B : Fin r → Grid.{u,w} R) (s : Fin r → ℕ) (p : ℕ) :
    (shiftedGridSum r B s).X p ≅ ∏ᶜ fun j => (degreeRaise (s j)).obj ((B j).X p) :=
  PreservesProduct.iso (HomologicalComplex.eval (CC.{u,w} (R := R)) (up ℕ) p)
    (fun j => shiftedGrid (s j) (B j))

/-- The homology of a column in the finite shifted sum is the finite
direct sum of the shifted column homologies. -/
def shiftedGridSumColumnHomology (r : ℕ) (B : Fin r → Grid.{u,w} R) (s : Fin r → ℕ)
    (p q : ℕ) :
    ((shiftedGridSum r B s).X p).homology q ≅
      ∏ᶜ fun j => ((degreeRaise (s j)).obj ((B j).X p)).homology q :=
  (homologyFunctor _ (up ℕ) q).mapIso (shiftedGridSumColumn r B s p) ≪≫
    PreservesProduct.iso (homologyFunctor _ (up ℕ) q) _

/-- Reindexing a column up by `j` yields its original cohomology in
degree `q` at the shifted degree `q+j`. -/
def degreeRaiseHomology (C : CC.{u,w} (R := R)) (j q : ℕ) :
    ((degreeRaise j).obj C).homology (q+j) ≅ C.homology q :=
  C.extendHomologyIso (embeddingUp'Add (1 : ℕ) j) (j := q) rfl

/-- The shifted column has zero cohomology below its first shifted degree. -/
theorem degreeRaiseExactBelow (C : CC.{u,w} (R := R)) (j q : ℕ) (h : q<j) :
    ((degreeRaise j).obj C).ExactAt q :=
  C.extend_exactAt (embeddingUp'Add (1 : ℕ) j) q (fun i hi => by
    change i+j=q at hi
    omega)

/-- Column comparison for a map from the canonical shifted sum. -/
theorem shiftedGridSumComparison (r : ℕ) (B : Fin r → Grid.{u,w} R) (s : Fin r → ℕ)
    {L : Grid.{u,w} R} (f : shiftedGridSum r B s ⟶ L)
    (h : ∀ p, QuasiIso ((shiftedGridSumColumn r B s p).inv ≫ f.f p)) :
    QuasiIso (totalMap f) :=
  shiftedColumnComparison f r B s (shiftedGridSumColumn r B s) h

end Geo0702.TotalComparison
