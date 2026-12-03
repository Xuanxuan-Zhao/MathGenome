import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Dimension.Finrank

open CategoryTheory CategoryTheory.Limits

namespace KTheoryFoundations.SplitRelationExample

noncomputable section

/-- Finite abelian groups annihilated by some power of `p`. -/
def finitePrimary (p : ℕ) : ObjectProperty AddCommGrpCat.{0} :=
  fun A => Finite A ∧ ∃ k : ℕ, ∀ a : A, p ^ k • a = 0

/-- The full category of finite abelian `p`-groups. -/
abbrev FinitePrimary (p : ℕ) := (finitePrimary p).FullSubcategory

abbrev inclusion (p : ℕ) : FinitePrimary p ⥤ AddCommGrpCat.{0} := (finitePrimary p).ι

instance (p : ℕ) : Preadditive (FinitePrimary p) :=
  Preadditive.ofFullyFaithful (finitePrimary p).fullyFaithfulι

-- Use the zero maps furnished by the preadditive structure throughout.
instance (priority := 1100) (p : ℕ) : HasZeroMorphisms (FinitePrimary p) :=
  Preadditive.preadditiveHasZeroMorphisms

instance (p : ℕ) : (inclusion p).Additive := (finitePrimary p).fullyFaithfulι.additive_ofFullyFaithful

instance {p : ℕ} (A : FinitePrimary p) : Finite A.obj := A.property.1

instance (p : ℕ) : (finitePrimary p).ContainsZero where
  exists_zero := ⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
    inferInstance, 0, fun _ => Subsingleton.elim _ _⟩

/-- The cartesian product, with componentwise addition. -/
def product {p : ℕ} (A B : FinitePrimary p) : FinitePrimary p := by
  refine ⟨AddCommGrpCat.of (A.obj × B.obj), inferInstance, ?_⟩
  obtain ⟨m, hm⟩ := A.property.2
  obtain ⟨n, hn⟩ := B.property.2
  refine ⟨m + n, fun x => Prod.ext ?_ ?_⟩
  · change p ^ (m + n) • x.1 = 0
    rw [add_comm m n, pow_add, mul_nsmul, hm]
  · change p ^ (m + n) • x.2 = 0
    rw [pow_add, mul_nsmul, hn]

def productFan {p : ℕ} (A B : FinitePrimary p) : BinaryFan A B :=
  BinaryFan.mk
    (P := product A B)
    (ObjectProperty.homMk (AddCommGrpCat.ofHom (AddMonoidHom.fst A.obj B.obj)))
    (ObjectProperty.homMk (AddCommGrpCat.ofHom (AddMonoidHom.snd A.obj B.obj)))

def productFanIsLimit {p : ℕ} (A B : FinitePrimary p) : IsLimit (productFan A B) := by
  apply BinaryFan.IsLimit.mk (productFan A B)
    (fun f g => ObjectProperty.homMk (AddCommGrpCat.ofHom (f.hom.hom.prod g.hom.hom)))
  · intros
    rfl
  · intros
    rfl
  · intro W f g h hf hg
    apply ObjectProperty.hom_ext
    ext x
    exact Prod.ext (ConcreteCategory.congr_hom (congrArg (fun a => a.hom) hf) x)
      (ConcreteCategory.congr_hom (congrArg (fun a => a.hom) hg) x)

instance (p : ℕ) : HasBinaryProducts (FinitePrimary p) :=
  letI : ∀ {A B : FinitePrimary p}, HasLimit (pair A B) :=
    fun {A B} => ⟨⟨productFan A B, productFanIsLimit A B⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

instance (p : ℕ) : HasFiniteProducts (FinitePrimary p) := by
  have : HasTerminal (FinitePrimary p) := (isZero_zero (FinitePrimary p)).isTerminal.hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

instance (p : ℕ) : HasFiniteBiproducts (FinitePrimary p) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance (p : ℕ) : HasBinaryBiproducts (FinitePrimary p) :=
  hasBinaryBiproducts_of_finite_biproducts _

private def finiteGroupModel (s : Σ n : ℕ, AddCommGroup (Fin n)) : AddCommGrpCat.{0} :=
  @AddCommGrpCat.of (Fin s.1) s.2

instance (p : ℕ) : ObjectProperty.EssentiallySmall.{0} (finitePrimary p) where
  exists_small_le' := by
    refine ⟨ObjectProperty.ofObj finiteGroupModel, inferInstance, ?_⟩
    intro A hA
    have : Finite A := hA.1
    let e := (Finite.equivFin A).symm
    let model := finiteGroupModel ⟨Nat.card A, e.addCommGroup⟩
    have e' : model ≅ A := by
      let ae : model ≃+ A := e.addEquiv
      exact ae.toAddCommGrpIso
    exact ⟨model, ObjectProperty.ofObj_apply finiteGroupModel _, ⟨e'.symm⟩⟩

instance (p : ℕ) : EssentiallySmall.{0} (FinitePrimary p) := by
  change EssentiallySmall.{0} (finitePrimary p).FullSubcategory
  infer_instance

variable (p : ℕ)

/-- A cyclic residue group whose modulus divides a power of `p`. -/
def residueGroup (n : ℕ) [NeZero n] (h : ∃ k : ℕ, n ∣ p ^ k) : FinitePrimary p := by
  refine ⟨AddCommGrpCat.of (ZMod n), inferInstance, ?_⟩
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  intro x
  change (p ^ k) • (x : ZMod n) = 0
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 hk, zero_mul]

variable [Fact p.Prime]

scoped instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
scoped instance : NeZero (p ^ 2) := ⟨pow_ne_zero _ (NeZero.ne p)⟩

abbrev primeCyclic : FinitePrimary p := residueGroup p p ⟨1, by simp⟩

abbrev squareCyclic : FinitePrimary p := residueGroup p (p ^ 2) ⟨2, dvd_rfl⟩

/-- Multiplication by `p` on an integer lift of the residue. -/
def inclusionHom : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨zmultiplesHom _ (p : ZMod (p ^ 2)), by
    rw [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul,
      ← pow_two, ZMod.natCast_self]⟩

/-- Reduction of residues modulo `p`. -/
def reductionHom : ZMod (p ^ 2) →+ ZMod p :=
  (ZMod.castHom (show p ∣ p ^ 2 by exact dvd_pow_self p (by decide)) (ZMod p)).toAddMonoidHom

omit [Fact p.Prime] in
@[simp] theorem inclusionHom_natCast (n : ℕ) :
    inclusionHom p (n : ZMod p) = (p * n : ℕ) := by
  rw [← Int.cast_natCast, inclusionHom, ZMod.lift_coe, zmultiplesHom_apply,
    zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, mul_comm]

omit [Fact p.Prime] in
@[simp] theorem reductionHom_natCast (n : ℕ) :
    reductionHom p (n : ZMod (p ^ 2)) = (n : ZMod p) := by
  exact map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) n

/-- The two standard maps between the cyclic groups, viewed as a short complex. -/
def cyclicSequence : ShortComplex (FinitePrimary p) :=
  ShortComplex.mk (X₁ := primeCyclic p) (X₂ := squareCyclic p) (X₃ := primeCyclic p)
    (ObjectProperty.homMk (AddCommGrpCat.ofHom (inclusionHom p)))
    (ObjectProperty.homMk (AddCommGrpCat.ofHom (reductionHom p))) (by
      apply ObjectProperty.hom_ext
      ext x
      change reductionHom p (inclusionHom p x) = 0
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
      rw [inclusionHom_natCast, reductionHom_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul])

omit [Fact p.Prime] in
/-- The group `pA`. -/
abbrev multiples (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) n).range

omit [Fact p.Prime] in
/-- The layer `pA/p(pA)`. Its denominator is computed inside `pA`. -/
abbrev layer (A : Type*) [AddCommGroup A] :=
  (multiples A p) ⧸ multiples (multiples A p) p

instance (A : Type*) [AddCommGroup A] : Module (ZMod p) (layer p A) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

/-- The integer-valued dimension of `pA/p²A` over `𝔽_p`. -/
def layerDimension (A : Type*) [AddCommGroup A] : ℤ :=
  Module.finrank (ZMod p) (layer p A)

end
end KTheoryFoundations.SplitRelationExample

namespace KTheoryFoundations.Specs.C02SplitExample

open KTheoryFoundations.SplitRelationExample
open KTheoryFoundations.Specs.A06Def

/-- The full subcategory of finite abelian groups killed by powers of `p` is abelian. -/
def AbelianCategory : Prop := ∀ {p : ℕ} [Fact p.Prime], Nonempty (Abelian (FinitePrimary p))

/-- Over a prime, the object condition is equivalent to having finite `p`-power order. -/
def FinitePrimaryIff : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (A : AddCommGrpCat.{0}),
    finitePrimary p A ↔ Finite A ∧ ∃ n : ℕ, Nat.card A = p ^ n

def ExactSequence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (cyclicSequence p).ShortExact

def IndecomposableSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Indecomposable (squareCyclic p)

def AdditiveDimension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X Y : FinitePrimary p),
    layerDimension p (X ⊞ Y).obj = layerDimension p X.obj + layerDimension p Y.obj

def PrimeDimension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], layerDimension p (primeCyclic p).obj = 0

def SquareDimension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], layerDimension p (squareCyclic p).obj = 1

/-- The two exact structures on the same category give different relations.
The homomorphism out of the split relation group is induced by the layer dimension. -/
def ExactStructureComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ usual split : ExactStructureData (FinitePrimary p),
    (∀ S : ShortComplex (FinitePrimary p),
      usual.IsConflation S ↔ (S.map (inclusion p)).ShortExact) ∧
    (∀ S : ShortComplex (FinitePrimary p), split.IsConflation S ↔ Nonempty S.Splitting) ∧
    usual.IsConflation (cyclicSequence p) ∧
    ofObjValue.{0} usual (squareCyclic p) = 2 • ofObjValue.{0} usual (primeCyclic p) ∧
    (∃ I : exactKZeroValue.{0} split →+ ℤ,
      ∀ A : FinitePrimary p, I (ofObjValue.{0} split A) = layerDimension p A.obj) ∧
    ofObjValue.{0} split (squareCyclic p) ≠ 2 • ofObjValue.{0} split (primeCyclic p)

end KTheoryFoundations.Specs.C02SplitExample
