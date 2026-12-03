import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SplitRelationExample
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StandardExactStructures
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationGroup
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

open CategoryTheory CategoryTheory.Limits

namespace KTheoryFoundations.SplitRelationExample

noncomputable section

variable (p : ℕ)

instance : (finitePrimary p).IsClosedUnderSubobjects where
  prop_of_mono f hf hY := by
    rcases hY with ⟨hfin, k, hk⟩
    have hi := (AddCommGrpCat.mono_iff_injective f).mp hf
    refine ⟨Finite.of_injective _ hi, k, fun a => hi ?_⟩
    change f.hom (p ^ k • a) = f.hom 0
    rw [map_nsmul, map_zero, hk]

instance : (finitePrimary p).IsClosedUnderQuotients where
  prop_of_epi f hf hX := by
    rcases hX with ⟨hfin, k, hk⟩
    have hs := (AddCommGrpCat.epi_iff_surjective f).mp hf
    refine ⟨Finite.of_surjective _ hs, k, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := hs b
    change p ^ k • f.hom a = 0
    rw [← map_nsmul, hk, map_zero]

instance : (inclusion p).PreservesHomology where
  preservesKernels := (finitePrimary p).preservesKernels_ι
  preservesCokernels := (finitePrimary p).preservesCokernels_ι

-- The induced zero morphisms and the zero morphisms from the preadditive
-- structure agree. Use the full-subcategory construction of kernels and cokernels.
instance : HasKernels (FinitePrimary p) := by
  have h : @HasKernels (FinitePrimary p) _
      (ObjectProperty.instHasZeroMorphismsFullSubcategory (finitePrimary p)) := inferInstance
  exact h

instance : HasCokernels (FinitePrimary p) := by
  have h : @HasCokernels (FinitePrimary p) _
      (ObjectProperty.instHasZeroMorphismsFullSubcategory (finitePrimary p)) := inferInstance
  exact h

private theorem comparison_isIso {A B : FinitePrimary p} (f : A ⟶ B) :
    IsIso (Abelian.coimageImageComparison f) := by
  have := Functor.PreservesHomology.preservesKernel (inclusion p) f
  have := Functor.PreservesHomology.preservesCokernel (inclusion p) f
  have := Functor.PreservesHomology.preservesKernel (inclusion p) (cokernel.π f)
  have := Functor.PreservesHomology.preservesCokernel (inclusion p) (kernel.ι f)
  have := IsIso.of_isIso_fac_right
    (Abelian.PreservesCoimage.hom_coimageImageComparison (inclusion p) f).symm
  exact (finitePrimary p).fullyFaithfulι.isIso_of_isIso_map _

instance : Abelian (FinitePrimary p) := by
  have hI : ∀ {A B : FinitePrimary p} (f : A ⟶ B),
      IsIso (Abelian.coimageImageComparison f) := @comparison_isIso p
  exact Abelian.ofCoimageImageComparisonIsIso

private theorem shortExact_iff_ambient (S : ShortComplex (FinitePrimary p)) :
    (S.map (inclusion p)).ShortExact ↔ S.ShortExact := by
  constructor
  · intro h
    have := h.mono_f
    have := h.epi_g
    exact ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful (inclusion p)).mp h.exact)
      (Functor.mono_of_mono_map (inclusion p) h.mono_f)
      (Functor.epi_of_epi_map (inclusion p) h.epi_g)
  · intro h
    have := Functor.PreservesHomology.preservesKernel (inclusion p) S.g
    have := Functor.PreservesHomology.preservesCokernel (inclusion p) S.f
    have hm : Mono ((inclusion p).map S.f) :=
      Fork.IsLimit.mono (KernelFork.mapIsLimit _ h.fIsKernel (inclusion p))
    have he : Epi ((inclusion p).map S.g) :=
      Cofork.IsColimit.epi (CokernelCofork.mapIsColimit _ h.gIsCokernel (inclusion p))
    exact h.map (inclusion p)

variable [Fact p.Prime]

private theorem inclusion_injective : Function.Injective (inclusionHom p) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [inclusionHom_natCast, ZMod.natCast_eq_zero_iff, pow_two,
    Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos] at hx
  exact (ZMod.natCast_eq_zero_iff _ _).2 hx

private theorem inclusion_exactAt_reduction :
    ∀ y : ZMod (p ^ 2), reductionHom p y = 0 → ∃ x, inclusionHom p x = y := by
  intro y hy
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [reductionHom_natCast, ZMod.natCast_eq_zero_iff] at hy
  obtain ⟨k, rfl⟩ := hy
  exact ⟨(k : ZMod p), inclusionHom_natCast p k⟩

theorem cyclicSequence_shortExact : (cyclicSequence p).ShortExact := by
  apply (shortExact_iff_ambient p _).mp
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_) ?_ ?_
  · exact inclusion_exactAt_reduction p
  · exact (AddCommGrpCat.mono_iff_injective _).mpr (inclusion_injective p)
  · apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0))

section Layer

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private def multiplesCongr (e : A ≃+ B) (n : ℕ) :
    multiples A n ≃+ multiples B n :=
  (e.addSubgroupMap (multiples A n)).trans
    (AddEquiv.addSubgroupCongr (e.map_range_nsmulAddMonoidHom n))

private theorem multiples_card_prod (n : ℕ) :
    Nat.card (multiples (A × B) n) = Nat.card (multiples A n) * Nat.card (multiples B n) := by
  have h : nsmulAddMonoidHom (α := A × B) n =
      (nsmulAddMonoidHom (α := A) n).prodMap (nsmulAddMonoidHom (α := B) n) := by
    ext x <;> rfl
  unfold multiples
  rw [h, AddMonoidHom.range_prodMap,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod]

omit [Fact p.Prime] in
/-- The denominator of the layer, considered as a subgroup of the original
group, consists of the multiples of `p²`. -/
private theorem map_denominator (A : Type*) [AddCommGroup A] :
    (multiples (multiples A p) p).map (multiples A p).subtype = multiples A (p ^ 2) := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩, rfl⟩
    exact ⟨y, by simp [pow_two, mul_nsmul]⟩
  · rintro ⟨y, rfl⟩
    let z : multiples A p := ⟨p • y, ⟨y, rfl⟩⟩
    exact ⟨p • z, ⟨z, rfl⟩, by simp [z, pow_two, mul_nsmul]⟩

omit [Fact p.Prime] in
private theorem layer_card_mul (A : Type*) [AddCommGroup A] :
    Nat.card (layer p A) * Nat.card (multiples A (p ^ 2)) = Nat.card (multiples A p) := by
  have e := (multiples (multiples A p) p).equivMapOfInjective
    (multiples A p).subtype Subtype.val_injective
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (multiples (multiples A p) p),
    ← map_denominator p A]
  exact congrArg (Nat.card (layer p A) * ·) (Nat.card_congr e.toEquiv).symm

private theorem layer_card_eq_pow [Finite A] :
    Nat.card (layer p A) = p ^ Module.finrank (ZMod p) (layer p A) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

private theorem layerDimension_eq_of_card_eq [Finite A] [Finite B]
    (h : Nat.card (layer p A) = Nat.card (layer p B)) :
    layerDimension p A = layerDimension p B := by
  rw [layer_card_eq_pow p, layer_card_eq_pow p] at h
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.pow_right_injective (Fact.out : p.Prime).two_le h)

private theorem layerDimension_congr [Finite A] [Finite B] (e : A ≃+ B) :
    layerDimension p A = layerDimension p B := by
  apply layerDimension_eq_of_card_eq
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := multiples A (p ^ 2)))
  rw [layer_card_mul, Nat.card_congr (multiplesCongr e (p ^ 2)).toEquiv,
    layer_card_mul, Nat.card_congr (multiplesCongr e p).toEquiv]

theorem layerDimension_prod [Finite A] [Finite B] :
    layerDimension p (A × B) = layerDimension p A + layerDimension p B := by
  have hc : Nat.card (layer p (A × B)) =
      Nat.card (layer p A) * Nat.card (layer p B) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := multiples (A × B) (p ^ 2)))
    rw [layer_card_mul, multiples_card_prod, multiples_card_prod, mul_mul_mul_comm,
      layer_card_mul, layer_card_mul]
  simp only [layer_card_eq_pow] at hc
  rw [← pow_add] at hc
  simpa only [layerDimension, Nat.cast_add] using
    congrArg (fun n : ℕ => (n : ℤ)) (Nat.pow_right_injective (Fact.out : p.Prime).two_le hc)

private def biprodEquiv (X Y : FinitePrimary p) : (X ⊞ Y).obj ≃+ (X.obj × Y.obj) :=
  let iso := IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit X Y) (productFanIsLimit X Y)
  ((inclusion p).mapIso iso).addCommGroupIsoToAddEquiv

private theorem layerDimension_iso {X Y : FinitePrimary p} (e : X ≅ Y) :
    layerDimension p X.obj = layerDimension p Y.obj :=
  layerDimension_congr p ((inclusion p).mapIso e).addCommGroupIsoToAddEquiv

theorem layerDimension_biprod (X Y : FinitePrimary p) :
    layerDimension p (X ⊞ Y).obj = layerDimension p X.obj + layerDimension p Y.obj :=
  (layerDimension_congr p (biprodEquiv p X Y)).trans (layerDimension_prod p)

private theorem multiples_card_of_annihilated (n : ℕ) (h : ∀ x : A, n • x = 0) :
    Nat.card (multiples A n) = 1 := by
  have : Subsingleton (multiples A n) := ⟨fun x y => Subtype.ext <| by
    rcases x with ⟨_, a, rfl⟩
    rcases y with ⟨_, b, rfl⟩
    change n • a = n • b
    rw [h, h]⟩
  exact Nat.card_unique

private theorem zmod_annihilated (n : ℕ) (x : ZMod n) : n • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem layerDimension_primeCyclic : layerDimension p (primeCyclic p).obj = 0 := by
  change layerDimension p (ZMod p) = 0
  have h1 := multiples_card_of_annihilated p (zmod_annihilated p)
  have h2 := multiples_card_of_annihilated (p ^ 2) (A := ZMod p) (by
    intro x
    rw [pow_two, mul_nsmul, zmod_annihilated])
  have hc := layer_card_mul p (ZMod p)
  rw [h1, h2, mul_one, layer_card_eq_pow] at hc
  have hzero := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hc.trans (pow_zero p).symm)
  simp [layerDimension, hzero]

theorem layerDimension_squareCyclic : layerDimension p (squareCyclic p).obj = 1 := by
  change layerDimension p (ZMod (p ^ 2)) = 1
  have hrange : (inclusionHom p).range = multiples (ZMod (p ^ 2)) p := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective a
      exact ⟨(m : ZMod (p ^ 2)), by
        rw [inclusionHom_natCast, nsmulAddMonoidHom_apply, nsmul_eq_mul, Nat.cast_mul]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective a
      exact ⟨(m : ZMod p), by
        rw [inclusionHom_natCast, nsmulAddMonoidHom_apply, nsmul_eq_mul, Nat.cast_mul]⟩
  have hr : Nat.card (multiples (ZMod (p ^ 2)) p) = p := by
    rw [← hrange, ← Nat.card_congr (AddMonoidHom.ofInjective (inclusion_injective p)).toEquiv,
      Nat.card_zmod]
  have h2 := multiples_card_of_annihilated (p ^ 2) (zmod_annihilated (p ^ 2))
  have hc := layer_card_mul p (ZMod (p ^ 2))
  rw [hr, h2, mul_one, layer_card_eq_pow] at hc
  have hone := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hc.trans (pow_one p).symm)
  exact congrArg (fun n : ℕ => (n : ℤ)) hone

end Layer

theorem finitePrimary_iff_card {p : ℕ} [Fact p.Prime] (A : AddCommGrpCat.{0}) :
    finitePrimary p A ↔ Finite A ∧ ∃ n : ℕ, Nat.card A = p ^ n := by
  constructor
  · rintro ⟨hf, k, hk⟩
    have hp : IsPGroup p (Multiplicative A) :=
      isPGroup_iff_exists_pow_pow_eq_one.mpr ⟨k, fun x => congrArg Multiplicative.ofAdd (hk x.toAdd)⟩
    exact ⟨hf, hp.exists_card_eq⟩
  · rintro ⟨hf, k, hk⟩
    exact ⟨hf, k, fun x => hk ▸ (card_nsmul_eq_zero' (x := x))⟩

theorem finitePrimary_abelian {p : ℕ} [Fact p.Prime] : Nonempty (Abelian (FinitePrimary p)) :=
  ⟨inferInstance⟩

omit [Fact p.Prime] in
private theorem isZero_of_card_one (X : FinitePrimary p) (h : Nat.card X.obj = 1) :
    IsZero X := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  exact IsZero.of_full_of_faithful_of_isZero (inclusion p) X
    (AddCommGrpCat.isZero_of_subsingleton X.obj)

theorem squareCyclic_indecomposable : Indecomposable (squareCyclic p) := by
  classical
  have hp : p.Prime := Fact.out
  have hnonzero : p • (1 : ZMod (p ^ 2)) ≠ 0 := by
    rw [nsmul_eq_mul, mul_one]
    intro hz
    have h := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact (not_le_of_gt (by simpa [pow_two] using
      (Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos : p * 1 < p * p))) (Nat.le_of_dvd hp.pos h)
  refine ⟨?_, ?_⟩
  · intro h
    have h' := (inclusion p).map_isZero h
    have hs : Subsingleton (ZMod (p ^ 2)) := AddCommGrpCat.subsingleton_of_isZero h'
    exact hnonzero (hs.elim _ _)
  · intro X Y i
    let e : ZMod (p ^ 2) ≃+ (X.obj × Y.obj) :=
      ((inclusion p).mapIso i).addCommGroupIsoToAddEquiv.trans (biprodEquiv p X Y)
    obtain ⟨m, hm⟩ := ((finitePrimary_iff_card X.obj).mp X.property).2
    obtain ⟨n, hn⟩ := ((finitePrimary_iff_card Y.obj).mp Y.property).2
    have hc := Nat.card_congr e.toEquiv
    rw [Nat.card_zmod, Nat.card_prod, hm, hn, ← pow_add] at hc
    have hmn := Nat.pow_right_injective hp.two_le hc
    by_cases h₁ : m = 0
    · exact Or.inl (isZero_of_card_one p X (by simpa [h₁] using hm))
    by_cases h₂ : n = 0
    · exact Or.inr (isZero_of_card_one p Y (by simpa [h₂] using hn))
    have hm' : Nat.card X.obj = p := by simpa [show m = 1 by omega] using hm
    have hn' : Nat.card Y.obj = p := by simpa [show n = 1 by omega] using hn
    have hx (x : X.obj) : p • x = 0 := calc
      p • x = Nat.card X.obj • x := congrArg (fun a : ℕ => a • x) hm'.symm
      _ = 0 := card_nsmul_eq_zero'
    have hy (y : Y.obj) : p • y = 0 := calc
      p • y = Nat.card Y.obj • y := congrArg (fun a : ℕ => a • y) hn'.symm
      _ = 0 := card_nsmul_eq_zero'
    exfalso
    apply hnonzero
    apply e.injective
    rw [map_nsmul, map_zero]
    exact Prod.ext (hx _) (hy _)

open ExactKZeroPresentation

private def freeLayerDimension : FreeAbelianGroup (ObjectClasses.{0} (FinitePrimary p)) →+ ℤ :=
  FreeAbelianGroup.lift fun c =>
    layerDimension p ((fromSkeleton _).obj ((equivShrink (Skeleton (FinitePrimary p))).symm c)).obj

@[simp] private theorem freeLayerDimension_generator (X : FinitePrimary p) :
    freeLayerDimension p (generator.{0} X) = layerDimension p X.obj := by
  simp only [freeLayerDimension, generator, FreeAbelianGroup.lift_apply_of, objectClass]
  rw [Equiv.symm_apply_apply]
  exact layerDimension_iso p (fromSkeletonToSkeletonIso X)

/-- The layer dimension induces a homomorphism on the split Grothendieck group. -/
def splitLayerDimension (split : ExactStructure (FinitePrimary p))
    (hsplit : ∀ S : ShortComplex (FinitePrimary p), split.IsConflation S → Nonempty S.Splitting) :
    ExactKZero.{0} split →+ ℤ :=
  QuotientAddGroup.lift (relations.{0} split) (freeLayerDimension p) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨s⟩ := hsplit S hS
    have h := (layerDimension_iso p s.isoBinaryBiproduct).trans
      (layerDimension_biprod p S.X₁ S.X₃)
    change freeLayerDimension p (relator.{0} S) = 0
    simp [relator, h])

@[simp] theorem splitLayerDimension_ofObj (split : ExactStructure (FinitePrimary p))
    (hsplit : ∀ S : ShortComplex (FinitePrimary p), split.IsConflation S → Nonempty S.Splitting)
    (X : FinitePrimary p) :
    splitLayerDimension p split hsplit (ExactKZero.ofObj.{0} split X) = layerDimension p X.obj :=
  freeLayerDimension_generator p X

theorem exactStructure_comparison :
    ∃ usual split : ExactStructure (FinitePrimary p),
      (∀ S : ShortComplex (FinitePrimary p),
        usual.IsConflation S ↔ (S.map (inclusion p)).ShortExact) ∧
      (∀ S : ShortComplex (FinitePrimary p), split.IsConflation S ↔ Nonempty S.Splitting) ∧
      usual.IsConflation (cyclicSequence p) ∧
      ExactKZero.ofObj.{0} usual (squareCyclic p) =
        2 • ExactKZero.ofObj.{0} usual (primeCyclic p) ∧
      (∃ I : ExactKZero.{0} split →+ ℤ,
        ∀ A : FinitePrimary p, I (ExactKZero.ofObj.{0} split A) = layerDimension p A.obj) ∧
      ExactKZero.ofObj.{0} split (squareCyclic p) ≠
        2 • ExactKZero.ofObj.{0} split (primeCyclic p) := by
  obtain ⟨usual, husual⟩ := ExactStructure.abelian_exactStructure_exists (FinitePrimary p)
  obtain ⟨split, hsplit⟩ := ExactStructure.split_exactStructure_exists (FinitePrimary p)
  have hSeq := (husual (cyclicSequence p)).2 (cyclicSequence_shortExact p)
  let I := splitLayerDimension p split (fun S => (hsplit S).mp)
  refine ⟨usual, split, fun S => (husual S).trans (shortExact_iff_ambient p S).symm,
    hsplit, hSeq, ?_, ⟨I, splitLayerDimension_ofObj p split _⟩, ?_⟩
  · rw [two_nsmul]
    exact ExactKZero.ofObj_conflation.{0} usual hSeq
  · intro h
    have h' := congrArg I h
    change splitLayerDimension p split _ _ = splitLayerDimension p split _ _ at h'
    simp only [map_nsmul, splitLayerDimension_ofObj, layerDimension_primeCyclic,
      layerDimension_squareCyclic, nsmul_zero, one_ne_zero] at h'

end
end KTheoryFoundations.SplitRelationExample
