import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.Tower
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.OneDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOneDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ClosedDegree
noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Module
open private hensImmediate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private degree_trans from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
universe u v w z
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
namespace OneDegree
open scoped nonZeroDivisors
section Residues
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial
variable {k : Type u} [Field k] {E : Type v} [Field E] {D : Type w} [Field D]
  [Algebra k E] [Algebra E D] [Algebra k D] [IsScalarTower k E D]

/-- Clear a common denominator, then compare each coefficient over E. -/
lemma rationalIndependent {t : D} (tr : Transcendental E t)
    {ι : Type*} [Fintype ι] {b : ι → E} (li : LinearIndependent k b) :
    LinearIndependent k⟮t⟯ (fun j => algebraMap E D (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let S := Algebra.adjoin k ({t} : Set D)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite S⁰ c
  have pol (i : ι) : ∃ p : k[X], aeval t p = (d.val : D) * (c i : D) := by
    obtain ⟨y,hy⟩ := hd i
    have e : (y : D) = (d.val : D) * (c i : D) := congrArg Subtype.val hy
    rw [← e]
    have hy' : (y : D) ∈ Algebra.adjoin k ({t} : Set D) := y.property
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  choose p hp using pol
  have eq : ∑ i, (p i).map (algebraMap k E) * C (b i) = 0 := by
    apply (transcendental_iff_injective.mp tr)
    simp only [map_sum,map_mul,aeval_map_algebraMap,aeval_C,hp,mul_assoc,← Finset.mul_sum]
    simp only [Algebra.smul_def] at hc
    change ∑ i, (c i : D) * algebraMap E D (b i) = 0 at hc
    rw [hc,mul_zero,map_zero]
  have pj : p j = 0 := by
    ext n
    have e := congrArg (fun q : E[X] => q.coeff n) eq
    simp only [finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at e
    rw [coeff_zero]
    exact Fintype.linearIndependent_iff.mp li (fun i => (p i).coeff n) (by
      simpa only [Algebra.smul_def] using e) j
  have e := hp j
  rw [pj,map_zero] at e
  exact Subtype.ext ((mul_eq_zero.mp e.symm).resolve_left
    (fun h => nonZeroDivisors.ne_zero d.property (Subtype.ext h)))

lemma residueBound {R : Type z} [Field R] [Algebra R D]
    [FiniteDimensional k E] [FiniteDimensional R D]
    (h : (Set.range (algebraMap R D) ⊆ Set.range (algebraMap k D)) ∨
      ∃ t : D, Transcendental E t ∧ Set.range (algebraMap R D) ⊆ (k⟮t⟯ : Set D)) :
    finrank k E ≤ finrank R D := by
  let b := Module.finBasis k E
  let f := fun j => algebraMap E D (b j)
  have li : LinearIndependent R f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    simp only [Algebra.smul_def] at hc
    rcases h with h|⟨t,tr,h⟩
    · choose a ha using fun i => h (Set.mem_range_self (f := algebraMap R D) (c i))
      have e : ∑ i, a i • b i = 0 := by
        apply (algebraMap E D).injective
        simp only [Algebra.smul_def,map_sum,map_mul,← IsScalarTower.algebraMap_apply k E D,
          ha,map_zero]
        exact hc
      have z := Fintype.linearIndependent_iff.mp b.linearIndependent a e j
      apply (algebraMap R D).injective
      rw [← ha,z,map_zero,map_zero]
    · let a : _ → k⟮t⟯ := fun i => ⟨_,h (Set.mem_range_self (f := algebraMap R D) (c i))⟩
      have z := Fintype.linearIndependent_iff.mp (rationalIndependent tr b.linearIndependent)
        a (by simp only [Algebra.smul_def]; exact hc) j
      apply (algebraMap R D).injective
      rw [map_zero]
      exact congrArg Subtype.val z
  simpa using li.fintype_card_le_finrank
end Residues

lemma indexBound {G : Type*} [AddCommGroup G] {D : Type*} [AddCommGroup D]
    (P : AddSubgroup G) (Q : AddSubgroup D) [Q.FiniteIndex] (f : G →+ D)
    (h : ∀ g, f g ∈ Q → g ∈ P) : P.index ≤ Q.index := by
  classical
  have s := QuotientAddGroup.mk'_surjective P
  choose a ha using s
  apply Nat.card_le_card_of_injective (fun x => QuotientAddGroup.mk' Q (f (a x)))
  intro x y e
  rw [← ha x, ← ha y]
  apply (QuotientAddGroup.eq).mpr
  apply h
  rw [map_add,map_neg]
  exact (QuotientAddGroup.eq).mp e

section Parameter
variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  {A : ValuationSubring K} {B : ValuationSubring F}
  (i : IsValuedEmbedding A B (algebraMap K F))

lemma saturatedOfSpan {g : Gamma B} (hg : Gauss.rationalize i g ≠ 0)
    (span : ∀ x, x ∈ (valueHom i).range ⊔ AddSubgroup.zmultiples g)
    (x : Gamma B) (n : ℕ) (hn : 0 < n) (h : n • x ∈ (valueHom i).range) :
    x ∈ (valueHom i).range := by
  obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp (span x)
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  let P := (valueHom i).range
  have mem : ((n : ℤ) * m) • g ∈ P := by
    rw [nsmul_add] at h
    rw [mul_smul,Nat.cast_smul_eq_nsmul]
    exact (P.add_mem_cancel_left (P.nsmul_mem ha n)).mp h
  have z : m = 0 := by
    by_contra hm
    apply hg
    let f := TensorProduct.mk ℤ ℚ (Gamma B ⧸ P) 1
    apply (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) f).mpr
    refine ⟨⟨(n : ℤ)*m,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by omega) hm)⟩,?_⟩
    change ((n : ℤ)*m) • QuotientAddGroup.mk' P g = 0
    rw [← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr mem
  rw [z,zero_smul,add_zero]
  exact ha

lemma parameterSides {t : F} (gen : K⟮t⟯ = ⊤)
    (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    (∀ x : Gamma B, ∀ n : ℕ, 0 < n → n • x ∈ (valueHom i).range →
      x ∈ (valueHom i).range) ∧
    (letI := (residueMap i).toAlgebra
     Function.Surjective (residueMap i) ∨
      (Transcendental (Residue A) (residue B t) ∧ (Residue A)⟮residue B t⟯ = ⊤)) := by
  letI := (residueMap i).toAlgebra
  have allRes : residue B '' (K⟮t⟯ : Set F) = Set.univ := by
    rw [gen]
    exact Set.image_univ.trans (Set.range_eq_univ.mpr (residue_surj B))
  rcases ht with ⟨nt,h⟩|r
  · let g := finiteValue B (Units.mk0 t nt)
    let x : Unit → Fˣ := fun _ => Units.mk0 t nt
    let y : Empty → F := Empty.elim
    have ne : Gauss.rationalize i g ≠ 0 := by
      intro e
      let P := (valueHom i).range
      let f := TensorProduct.mk ℤ ℚ (Gamma B ⧸ P) 1
      have ez : f (QuotientAddGroup.mk' P g) = 0 := e
      obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) f).mp ez
      change n.val • QuotientAddGroup.mk' P g = 0 at hn
      rw [← map_zsmul] at hn
      have mem : n.val • g ∈ P := (QuotientAddGroup.eq_zero_iff _).mp hn
      apply h n.val.natAbs (Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero n.property))
      rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
      rcases abs_choice n.val with he|he
      · rw [he]; exact mem
      · rw [he,neg_smul]; exact P.neg_mem mem
    have ind : Gauss.Independent i x y :=
      ⟨linearIndependent_unique_iff.mpr ne,algebraicIndependent_empty_type⟩
    have ran : Set.range (Gauss.family x y) = {t} := by
      ext z
      constructor
      · rintro ⟨(_|e),rfl⟩
        · rfl
        · exact e.elim
      · rintro rfl; exact ⟨.inl (),rfl⟩
    obtain ⟨v,s⟩ := Gauss.sides i x y ind
    rw [ran,show Set.range (finiteValue B ∘ x) = {g} by change Set.range (fun _ : Unit => g) = _; exact Set.range_const,
      ← AddSubgroup.zmultiples_eq_closure,gen] at v
    refine ⟨saturatedOfSpan i ne (fun a => ?_),.inl ?_⟩
    · obtain ⟨z,rfl⟩ := finiteValue_surjective B a
      exact (v _).mp ⟨z,trivial,rfl⟩
    · rw [ran,allRes,Set.range_eq_empty,adjoin_empty] at s
      intro z
      exact IntermediateField.mem_bot.mp (show z ∈ (⊥ : IntermediateField (Residue A) (Residue B))
        from Set.ext_iff.mp s z |>.mp trivial)
  · let x : Empty → Fˣ := Empty.elim
    let y : Unit → F := fun _ => t
    have ind : Gauss.Independent i x y :=
      ⟨linearIndependent_empty_type,algebraicIndependent_unique_type_iff.mpr r.2⟩
    have ran : Set.range (Gauss.family x y) = {t} := by
      ext z
      constructor
      · rintro ⟨(e|_),rfl⟩
        · exact e.elim
        · rfl
      · rintro rfl; exact ⟨.inr (),rfl⟩
    obtain ⟨v,s⟩ := Gauss.sides i x y ind
    rw [ran,gen,Set.range_eq_empty,AddSubgroup.closure_empty,sup_bot_eq] at v
    rw [ran,allRes,show Set.range (residue B ∘ y) = {residue B t} by change Set.range (fun _ : Unit => residue B t) = _; exact Set.range_const] at s
    refine ⟨fun a _ _ _ => ?_,.inr ⟨r.2,SetLike.coe_injective s.symm⟩⟩
    obtain ⟨z,rfl⟩ := finiteValue_surjective B a
    exact (v _).mp ⟨z,trivial,rfl⟩
end Parameter

section Square
variable {K : Type u} [Field K] {F : Type v} [Field F] {E : Type w} [Field E]
    {D : Type z} [Field D] [Algebra K F] [Algebra K E] [Algebra E D]
    {A : ValuationSubring K} {B : ValuationSubring F}
    {V : ValuationSubring E} {W : ValuationSubring D}
    (i : IsValuedEmbedding A B (algebraMap K F))
    (a : IsValuedEmbedding A V (algebraMap K E))
    (b : IsValuedEmbedding V W (algebraMap E D))
    {f : F →+* D} (d : IsValuedEmbedding B W f)

lemma squareSides (comm : f.comp (algebraMap K F) = (algebraMap E D).comp (algebraMap K E)) :
    valueMap d ∘ valueMap i = valueMap b ∘ valueMap a ∧
    (residueMap d).comp (residueMap i) = (residueMap b).comp (residueMap a) := by
  have c := embedding_comp i d
  obtain ⟨e,r⟩ := side_comp i d c
  generalize he : f.comp (algebraMap K F) = g at c e r
  rw [comm] at he
  subst g
  exact ⟨e.symm.trans (side_comp a b c).1,r.symm.trans (side_comp a b c).2⟩

variable {H : Type v} [Field H] [Algebra F H] [Algebra H D]
  {C : ValuationSubring H} (l : IsValuedEmbedding C W (algebraMap H D))

include i b in
lemma constantBounds [FiniteDimensional K E] [FiniteDimensional H D]
    (h : IsHenselization.{v,v,v} B C) {t : F} (gen : K⟮t⟯ = ⊤)
    (ht : ValueTranscendental i t ∨ ResidueTranscendental i t)
    (comm : ((algebraMap H D).comp (algebraMap F H)).comp (algebraMap K F) =
      (algebraMap E D).comp (algebraMap K E)) :
    ramificationIndex a ≤ ramificationIndex l ∧ residueDegree a ≤ residueDegree l := by
  let j := h.2.1
  let m := embedding_comp j l
  obtain ⟨ev,er⟩ := squareSides i a b m comm
  obtain ⟨sv,sr⟩ := side_comp j l m
  obtain ⟨sat,res⟩ := parameterSides i gen ht
  obtain ⟨vi,ri⟩ := hensImmediate h
  obtain ⟨idx,fd,_⟩ := fundamental_inequality l inferInstance
  constructor
  · apply indexBound _ _ (valueHom b)
    rintro g ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := vi x
    have e : valueHom m y = valueHom b g := (congrFun sv y).trans hx
    obtain ⟨n,hn,z,hz⟩ := value_torsion a g
    have aux (w) : valueHom m (valueHom i w) = valueHom b (valueHom a w) :=
      congrFun ev w
    have hy : n • y ∈ (valueHom i).range := by
      refine ⟨z,(side_embeddings m).1 ?_⟩
      change valueHom m (valueHom i z) = valueHom m (n • y)
      rw [aux,map_nsmul,e,← map_nsmul,hz]
      rfl
    obtain ⟨w,hw⟩ := sat y n hn hy
    exact ⟨w,(side_embeddings b).1 ((aux w).symm.trans (by rw [hw,e]; rfl))⟩
  · letI := (residueMap a).toAlgebra
    letI := (residueMap i).toAlgebra
    letI := (residueMap l).toAlgebra
    letI := (residueMap b).toAlgebra
    letI := ((residueMap b).comp (residueMap a)).toAlgebra
    haveI : IsScalarTower (Residue A) (Residue V) (Residue W) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : FiniteDimensional (Residue A) (Residue V) :=
      (fundamental_inequality a inferInstance).2.1
    let q : Residue B →ₐ[Residue A] Residue W :=
      { residueMap m with commutes' := fun x => DFunLike.congr_fun er x }
    have sub : Set.range (residueMap l) ⊆ Set.range q := by
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := ri x
      exact ⟨y,DFunLike.congr_fun sr y⟩
    apply residueBound (D := Residue W)
    rcases res with sur|⟨tr,eq⟩
    · left
      apply sub.trans
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := sur x
      exact ⟨y,(q.commutes y).symm⟩
    · right
      refine ⟨q (residue B t),Transcendental.extendScalars _ (show
        Transcendental (Residue A) (q (residue B t)) from fun e =>
          tr ((isAlgebraic_algHom_iff q q.injective).mp e)),sub.trans ?_⟩
      rw [← Set.image_singleton,← adjoin_map,eq]
      rintro _ ⟨x,rfl⟩
      exact ⟨x,trivial,rfl⟩

/- When the upper field has degree at most the constant degree, both
side bounds are sharp, including for inseparable changes of constants. -/
include i b in
lemma constantDegrees [FiniteDimensional K E] [FiniteDimensional H D]
    (h : IsHenselization.{v,v,v} B C) {t : F} (gen : K⟮t⟯ = ⊤)
    (ht : ValueTranscendental i t ∨ ResidueTranscendental i t)
    (comm : ((algebraMap H D).comp (algebraMap F H)).comp (algebraMap K F) =
      (algebraMap E D).comp (algebraMap K E))
    (eq : DegreeEquality a) (bd : finrank H D ≤ finrank K E) :
    DegreeEquality l ∧ ramificationIndex l = ramificationIndex a ∧
      residueDegree l = residueDegree a := by
  obtain ⟨ev,er⟩ := constantBounds i a b l h gen ht comm
  have low := (fundamental_inequality l inferInstance).2.2
  unfold DegreeEquality at eq
  have up := bd.trans eq.le
  have pos := finrank_pos (R := K) (M := E)
  rw [eq] at pos
  have pe : 0 < ramificationIndex a := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have pf : 0 < residueDegree a := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have bound := low.trans up
  refine ⟨le_antisymm (up.trans (Nat.mul_le_mul ev er)) low,le_antisymm ?_ ev,le_antisymm ?_ er⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ er).trans bound) pf
  · exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ ev).trans bound) pe
end Square

section Span
variable {k : Type u} [Field k] {M : Type w} [Field M] [Algebra k M]
  {D : Type v} [Field D] [Algebra k D] (R : Type z) [Field R] [Algebra k R]
  [Algebra R D] [IsScalarTower k R D] [FiniteDimensional k M]
  (f : M →ₐ[k] D)

lemma spanCompositum :
    Submodule.span R (Set.range (fun i => f (Module.finBasis k M i))) =
      (adjoin R (Set.range f)).toSubalgebra.toSubmodule := by
  let L := f.fieldRange
  haveI : Algebra.IsAlgebraic k L := by
    constructor
    intro y
    rw [IntermediateField.isAlgebraic_iff]
    obtain ⟨x,hx⟩ := y.property
    rw [← hx]
    exact (Algebra.IsAlgebraic.isAlgebraic x).algHom f
  have base : Submodule.span k (Set.range (fun i => f (Module.finBasis k M i))) =
      L.toSubalgebra.toSubmodule := by
    rw [← Function.comp_def, Set.range_comp,← show (⇑f.toLinearMap) = f from rfl,
      ← Submodule.map_span,Module.Basis.span_eq,Submodule.map_top]
    rfl
  rw [← Submodule.span_span_of_tower k R,base]
  change Submodule.span R (L : Set D) = (adjoin R (L : Set D)).toSubalgebra.toSubmodule
  rw [adjoin_intermediateField_toSubalgebra_of_isAlgebraic R L (.inr inferInstance),
    Algebra.adjoin_eq_span]
  congr 1
  exact congrArg SetLike.coe (Submonoid.closure_eq L.toSubmonoid).symm

lemma compositumFinite :
    FiniteDimensional R (adjoin R (Set.range f)) ∧
    finrank R (adjoin R (Set.range f)) ≤ finrank k M := by
  have e := spanCompositum R f
  let b := fun i => f (Module.finBasis k M i)
  have h : FiniteDimensional R (Submodule.span R (Set.range b)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have l := finrank_range_le_card (R := R) b
  rw [Fintype.card_fin] at l
  unfold b at h l
  unfold Set.finrank at l
  rw [e] at h l
  exact ⟨h,l⟩
end Span
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

section Stages
variable {K : Type u} [Field K] {F H Ω : Type v} [Field F] [Field H] [Field Ω]
    [Algebra K F] [Algebra F H] [Algebra H Ω] [Algebra K H] [IsScalarTower K F H]
    [Algebra K Ω] [IsScalarTower K H Ω]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
    {W : ValuationSubring Ω}
    (i : IsValuedEmbedding A B (algebraMap K F))
    (l : IsValuedEmbedding C W (algebraMap H Ω))

include i in
lemma finiteStage {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]
    (g : E →ₐ[K] Ω) (hd : Defectless A) (h : IsHenselization.{v,v,v} B C)
    {t : F} (gen : K⟮t⟯ = ⊤) (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    let D := adjoin H (Set.range g)
    FiniteDimensional H D ∧ DegreeEquality (restrict_extension l D) := by
  let D := adjoin H (Set.range g)
  obtain ⟨fd,bd⟩ := compositumFinite H g
  let r := restrict_extension l D
  let e := g.toRingHom.codRestrict D (fun x => subset_adjoin H _ ⟨x,rfl⟩)
  letI := e.toAlgebra
  let V := W.comap (algebraMap D Ω)
  let U := V.comap (algebraMap E D)
  have b : IsValuedEmbedding U V (algebraMap E D) := extends_iff_comap.mpr rfl
  have comm : ((algebraMap H D).comp (algebraMap F H)).comp (algebraMap K F) =
      (algebraMap E D).comp (algebraMap K E) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change algebraMap H Ω (algebraMap F H (algebraMap K F x)) = g (algebraMap K E x)
    rw [g.commutes,IsScalarTower.algebraMap_apply K H Ω,IsScalarTower.algebraMap_apply K F H]
  have a : IsValuedEmbedding A U (algebraMap K E) := by
    have c := embedding_comp i (embedding_comp h.2.1 r)
    rw [comm] at c
    exact fun x y => (c x y).trans (b _ _).symm
  exact ⟨fd,(constantDegrees i a b r h gen ht comm (hd E U a inferInstance) bd).1⟩

/-- Every finite set of coefficients occurs in a finite defectless stage. -/
def Cofinal {H Ω : Type v} [Field H] [Field Ω] [Algebra H Ω]
    {C : ValuationSubring H} {W : ValuationSubring Ω}
    (l : IsValuedEmbedding C W (algebraMap H Ω)) (U : IntermediateField H Ω) : Prop :=
  ∀ s : Set Ω, s.Finite → s ⊆ U → ∃ E : IntermediateField H Ω, s ⊆ E ∧ E ≤ U ∧
    FiniteDimensional H E ∧ DegreeEquality (restrict_extension l E)

include i in
lemma stages (g : AlgebraicClosure K →ₐ[K] Ω) (hd : Defectless A)
    (h : IsHenselization.{v,v,v} B C) {t : F} (gen : K⟮t⟯ = ⊤)
    (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    Cofinal l (adjoin H (Set.range g)) := by
  classical
  let U := adjoin H (Set.range g)
  let T := fun s : Finset (AlgebraicClosure K) =>
    adjoin H (Set.range (g.comp (adjoin K (s : Set (AlgebraicClosure K))).val))
  have mono : Monotone T := by
    intro s t st
    apply adjoin.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,adjoin.mono K _ _ (SetLike.coe_subset_coe.mpr st) x.property⟩,rfl⟩
  have le : U ≤ ⨆ s, T s := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨x,rfl⟩
    apply (le_iSup T {x} : T {x} ≤ _)
    exact subset_adjoin H _ ⟨⟨x,subset_adjoin K _ (by simp)⟩,rfl⟩
  intro s hs su
  obtain ⟨t,st⟩ := ((isCompactElement_iff_le_of_directed_sSup_le _).mp
    (adjoin_finite_isCompactElement (F := H) hs)) (Set.range T)
      (Set.range_nonempty _) (directedOn_range.mpr mono.directed_le)
      (by rw [sSup_range]; exact (adjoin_le_iff.mpr su).trans le)
  obtain ⟨⟨a,rfl⟩,ha⟩ := st
  let M := adjoin K (a : Set (AlgebraicClosure K))
  haveI : FiniteDimensional K M := finiteDimensional_adjoin (fun x _ =>
    Algebra.IsIntegral.isIntegral x)
  refine ⟨T a,adjoin_le_iff.mp ha,?_,finiteStage i l (g.comp M.val) hd h gen ht⟩
  apply adjoin.mono
  rintro _ ⟨x,rfl⟩
  exact ⟨x,rfl⟩
end Stages

section Descent
variable {H Ω : Type v} [Field H] [Field Ω] [Algebra H Ω]

lemma capture {U : IntermediateField H Ω} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → Ω) (y : κ → Ω)
    (h : ∀ j, y j ∈ Submodule.span U (Set.range x)) :
    ∃ s : Set Ω, s.Finite ∧ s ⊆ U ∧ ∀ E : IntermediateField H Ω, s ⊆ E →
      ∀ j, y j ∈ Submodule.span E (Set.range x) := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun U).mp (h j)
  refine ⟨Set.range (fun p : κ × ι => (c p.1 p.2 : Ω)),Set.finite_range _,
    ?_,fun E he j => (Submodule.mem_span_range_iff_exists_fun E).mpr ?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (c p.1 p.2).property
  · exact ⟨fun i => ⟨_,he ⟨(j,i),rfl⟩⟩,hc j⟩

lemma descendSides {E U D T : Type v} [Field E] [Field U] [Field D] [Field T]
    [Algebra E D] [Algebra E U] [Algebra U T] [FiniteDimensional E D]
    {A : ValuationSubring E} {B : ValuationSubring D}
    {V : ValuationSubring U} {W : ValuationSubring T}
    (i : IsValuedEmbedding A B (algebraMap E D))
    (a : IsValuedEmbedding A V (algebraMap E U))
    (b : IsValuedEmbedding V W (algebraMap U T))
    {f : D →+* T} (d : IsValuedEmbedding B W f)
    (comm : f.comp (algebraMap E D) = (algebraMap U T).comp (algebraMap E U))
    {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → Tˣ) (y : κ → W)
    (hx : Function.Injective (fun j => (↑(finiteValue W (x j)) : Gamma W ⧸ (valueHom b).range)))
    (hy : letI := (residueMap b).toAlgebra
          LinearIndependent (Residue V) (fun j => IsLocalRing.residue W (y j)))
    (mx : ∀ j, (x j : T) ∈ Set.range f) (my : ∀ j, (y j : T) ∈ Set.range f) :
    Fintype.card ι ≤ ramificationIndex i ∧ Fintype.card κ ≤ residueDegree i := by
  obtain ⟨ev,er⟩ := squareSides i a b d comm
  obtain ⟨idx,fd,_⟩ := fundamental_inequality i inferInstance
  constructor
  · choose z hz using mx
    let w := fun j => Units.mk0 (z j) (show z j ≠ 0 from fun e =>
      (x j).ne_zero ((hz j).symm.trans (by rw [e,map_zero])))
    have hv (j) : valueHom d (finiteValue B (w j)) = finiteValue W (x j) :=
      (valueMap_finiteValue d _).trans (congrArg _ (Units.ext (hz j)))
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective (fun j =>
      (↑(finiteValue B (w j)) : Gamma B ⧸ (valueHom i).range))
    intro j k e
    apply hx
    apply QuotientAddGroup.eq.mpr
    obtain ⟨g,hg⟩ := QuotientAddGroup.eq.mp e
    refine ⟨valueHom a g,?_⟩
    have eq : valueHom d (valueHom i g) = valueHom b (valueHom a g) := congrFun ev g
    rw [← eq,hg,map_add,map_neg,hv,hv]
  · letI := (residueMap i).toAlgebra
    letI := (residueMap b).toAlgebra
    choose z hz using my
    have li : LinearIndependent (Residue A) (fun j => residue B (z j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      apply (residueMap a).injective
      rw [map_zero]
      apply Fintype.linearIndependent_iff.mp hy (fun k => residueMap a (c k)) _ j
      have eq (u) : residueMap d (algebraMap (Residue A) (Residue B) u) =
          algebraMap (Residue V) (Residue W) (residueMap a u) := DFunLike.congr_fun er u
      have e := congrArg (residueMap d) hc
      simp only [Algebra.smul_def,map_sum,map_mul,eq,residueMap_residue,hz,residue_integral,map_zero] at e
      simpa only [Algebra.smul_def] using e
    exact li.fintype_card_le_finrank

lemma towerDown {M N : Type v} [Field M] [Field N] [Algebra H M] [Algebra M N]
    [Algebra H N] [IsScalarTower H M N] [FiniteDimensional H M] [FiniteDimensional H N]
    {C : ValuationSubring H} {R : ValuationSubring M} {S : ValuationSubring N}
    (j : IsValuedEmbedding C R (algebraMap H M)) (a : IsValuedEmbedding R S (algebraMap M N))
    (b : IsValuedEmbedding C S (algebraMap H N)) (d : DegreeEquality b) : DegreeEquality j := by
  haveI := Module.Finite.right H M N
  obtain ⟨e,f,_⟩ := tower_degrees j a b inferInstance inferInstance
  refine le_antisymm ?_ (fundamental_inequality j inferInstance).2.2
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R := M) (M := N))
  rw [finrank_mul_finrank,show finrank H N = _ from d,e,f,mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (fundamental_inequality a inferInstance).2.2

variable {M : Type v} [Field M] [Algebra H M] [FiniteDimensional H M]
  {C : ValuationSubring H} {R : ValuationSubring M} {W : ValuationSubring Ω}
  (j : IsValuedEmbedding C R (algebraMap H M))
  (f : M →ₐ[H] Ω) (m : IsValuedEmbedding R W f.toRingHom)
  (l : IsValuedEmbedding C W (algebraMap H Ω))

include m in
lemma finishStage (E : IntermediateField H Ω) [FiniteDimensional H E]
    (de : DegreeEquality (restrict_extension l E))
    (dd : DegreeEquality (restrict_extension (Gauss.incl W E) (adjoin E (Set.range f)))) :
    DegreeEquality j := by
  let D := adjoin E (Set.range f)
  haveI : FiniteDimensional E D := (compositumFinite E f).1
  haveI : FiniteDimensional H D := Module.Finite.trans E D
  let S := W.comap (algebraMap D Ω)
  have b : IsValuedEmbedding C S (algebraMap H D) := restrict_extension l (D.restrictScalars H)
  have db := degree_trans (restrict_extension l E) (restrict_extension (Gauss.incl W E) D) b de dd
  let g := f.toRingHom.codRestrict D (fun x => subset_adjoin E _ ⟨x,rfl⟩)
  letI := g.toAlgebra
  haveI : IsScalarTower H M D := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (f.commutes x).symm
  have a : IsValuedEmbedding R S (algebraMap M D) :=
    fun x y => (m x y).trans ((Gauss.incl W D) (g x) (g y)).symm
  exact towerDown j a b db

def DistinctValues {D T : Type v} [Field D] [Field T] [Algebra D T]
    {V : ValuationSubring D} {S : ValuationSubring T}
    (b : IsValuedEmbedding V S (algebraMap D T)) {ι : Type*} (x : ι → Tˣ) :=
  Function.Injective (fun j => (↑(finiteValue S (x j)) : Gamma S ⧸ (valueHom b).range))

def IndependentResidues {D T : Type v} [Field D] [Field T] [Algebra D T]
    {V : ValuationSubring D} {S : ValuationSubring T}
    (b : IsValuedEmbedding V S (algebraMap D T)) {κ : Type*} (y : κ → S) :=
  letI := (residueMap b).toAlgebra
  LinearIndependent (Residue V) (fun j => IsLocalRing.residue S (y j))

/- Write the representatives in a spanning family from M, and that family
in the product basis. Descend all three coefficient arrays at once. -/
include m in
lemma descendBasis (U : IntermediateField H Ω) (co : Cofinal l U)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → (adjoin U (Set.range f))ˣ)
    (y : κ → W.comap (algebraMap (adjoin U (Set.range f)) Ω))
    (hx : DistinctValues (restrict_extension (Gauss.incl W U) (adjoin U (Set.range f))) x)
    (hy : IndependentResidues (restrict_extension (Gauss.incl W U) (adjoin U (Set.range f))) y)
    (sp : let T := adjoin U (Set.range f)
          Submodule.span U (Set.range (fun p : ι × κ => (x p.1 : T) * (y p.2 : T))) = ⊤) :
    DegreeEquality j := by
  let T := adjoin U (Set.range f)
  let X : ι → Ω := fun r => ((x r : T) : Ω)
  let Y : κ → Ω := fun r => ((y r : T) : Ω)
  let P := fun p : ι × κ => X p.1 * Y p.2
  let Z := fun r => f (Module.finBasis H M r)
  have sZ : Submodule.span U (Set.range Z) = T.toSubalgebra.toSubmodule := spanCompositum U f
  obtain ⟨s,fs,su,sx⟩ := capture (U := U) Z X (by
    rw [sZ]; exact fun r => (x r : T).property)
  obtain ⟨t,ft,tu,ty⟩ := capture (U := U) Z Y (by
    rw [sZ]; exact fun r => (y r : T).property)
  obtain ⟨r,fr,ru,rp⟩ := capture (U := U) P Z (by
    intro k
    let z : T := ⟨Z k,subset_adjoin U _ ⟨_,rfl⟩⟩
    have hz : z ∈ Submodule.span U (Set.range (fun p : ι × κ => (x p.1 : T) * (y p.2 : T))) :=
      (show Submodule.span U _ = ⊤ from sp).symm ▸ Submodule.mem_top
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun U).mp hz
    apply (Submodule.mem_span_range_iff_exists_fun U).mpr
    refine ⟨c,?_⟩
    have e := congrArg T.val.toLinearMap hc
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e)
  obtain ⟨E,sub,eu,fd,de⟩ := co (s ∪ t ∪ r) ((fs.union ft).union fr)
    (Set.union_subset (Set.union_subset su tu) ru)
  obtain ⟨st,re⟩ := Set.union_subset_iff.mp sub
  obtain ⟨se,te⟩ := Set.union_subset_iff.mp st
  let D := adjoin E (Set.range f)
  haveI : FiniteDimensional E D := (compositumFinite E f).1
  have sd : Submodule.span E (Set.range Z) = D.toSubalgebra.toSubmodule := spanCompositum E f
  have bd : finrank E D ≤ Fintype.card ι * Fintype.card κ := by
    have le : D.toSubalgebra.toSubmodule ≤ Submodule.span E (Set.range P) := by
      rw [← sd]
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (rp E re))
    haveI := Module.Finite.span_of_finite E (Set.finite_range P)
    have a := finrank_range_le_card (R := E) P
    rw [Fintype.card_prod] at a
    exact (Submodule.finrank_mono le).trans a
  let g := inclusion eu
  letI := g.toRingHom.toAlgebra
  have a : IsValuedEmbedding (W.comap (algebraMap E Ω)) (W.comap (algebraMap U Ω))
      (algebraMap E U) := extends_iff_comap.mpr rfl
  haveI : IsScalarTower E U Ω := IsScalarTower.of_algebraMap_eq' rfl
  have du : D ≤ T.restrictScalars E := by
    apply adjoin_le_iff.mpr
    exact subset_adjoin U _
  let p := (inclusion du).toRingHom
  let i := restrict_extension (Gauss.incl W E) D
  let b := restrict_extension (Gauss.incl W U) T
  have d : IsValuedEmbedding (W.comap (algebraMap D Ω)) (W.comap (algebraMap T Ω)) p :=
    extends_iff_comap.mpr rfl
  have mx (k) : (x k : T) ∈ Set.range p := by
    have e := sx E se k
    rw [sd] at e
    exact ⟨⟨X k,e⟩,rfl⟩
  have my (k) : (y k : T) ∈ Set.range p := by
    have e := ty E te k
    rw [sd] at e
    exact ⟨⟨Y k,e⟩,rfl⟩
  obtain ⟨ex,ey⟩ := descendSides i a b d rfl x y hx hy mx my
  exact finishStage j f m l E de
    (le_antisymm (bd.trans (Nat.mul_le_mul ex ey)) (fundamental_inequality i inferInstance).2.2)

include m in
lemma descend (U : IntermediateField H Ω) (co : Cofinal l U)
    (hd : Defectless (W.comap (algebraMap U Ω))) : DegreeEquality j := by
  classical
  let T := adjoin U (Set.range f)
  let V := W.comap U.val.toRingHom
  let S := W.comap (algebraMap T Ω)
  let b := restrict_extension (Gauss.incl W U) T
  haveI : FiniteDimensional U T := (compositumFinite U f).1
  obtain ⟨idx,fd,_⟩ := fundamental_inequality b inferInstance
  letI := (residueMap b).toAlgebra
  let Q := Gamma S ⧸ (valueHom b).range
  letI : Fintype Q := Fintype.ofFinite _
  let B := Module.finBasis (Residue V) (Residue S)
  have sur : Function.Surjective (fun x : Tˣ => (↑(finiteValue S x) : Q)) :=
    (QuotientAddGroup.mk'_surjective _).comp (finiteValue_surjective S)
  choose x hx using sur
  choose y hy using fun j => IsLocalRing.residue_surjective (B j)
  have inj : Function.Injective (fun j => (↑(finiteValue S (x j)) : Q)) :=
    fun a c e => (hx a).symm.trans (e.trans (hx c))
  have li : LinearIndependent (Residue V) (fun j => (IsLocalRing.residue S (y j) : Residue S)) := by
    simp_rw [hy]
    exact B.linearIndependent
  apply descendBasis j f m l U co x y inj li
  haveI : Nonempty (Fin (finrank (Residue V) (Residue S))) := B.index_nonempty
  apply (product_linearIndependent b x y inj li).span_eq_top_of_card_eq_finrank
  rw [Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card]
  exact (show finrank U T = _ from hd T S b inferInstance).symm
end Descent

section Change
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {F U : Type v} [Field F] [Field U] [Algebra K F] [Algebra L U]
  {A : ValuationSubring K} {B : ValuationSubring F}
  {V : ValuationSubring L} {W : ValuationSubring U}
  (i : IsValuedEmbedding A B (algebraMap K F))
  (a : IsValuedEmbedding A V (algebraMap K L))
  (b : IsValuedEmbedding V W (algebraMap L U))
  {f : F →+* U} (d : IsValuedEmbedding B W f)

include a d in
lemma changeParameter (comm : f.comp (algebraMap K F) = (algebraMap L U).comp (algebraMap K L))
    {t : F} (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    ValueTranscendental b (f t) ∨ ResidueTranscendental b (f t) := by
  obtain ⟨ev,er⟩ := squareSides i a b d comm
  rcases ht with ⟨nt,h⟩|h
  · have nf := (map_ne_zero_iff f f.injective).mpr nt
    refine .inl ⟨nf,?_⟩
    rintro n hn ⟨g,hg⟩
    obtain ⟨m,hm,z,hz⟩ := value_torsion a g
    have v : valueHom d (finiteValue B (Units.mk0 t nt)) =
        finiteValue W (Units.mk0 (f t) nf) :=
      (valueMap_finiteValue d _).trans (congrArg _ (Units.ext rfl))
    have e : valueHom d (valueHom i z) = valueHom b (valueHom a z) := congrFun ev z
    change m • g = valueHom a z at hz
    apply h (m*n) (Nat.mul_pos hm hn)
    refine ⟨z,(side_embeddings d).1 ?_⟩
    change valueHom d (valueHom i z) = valueHom d _
    rw [e,← hz,map_nsmul,hg,map_nsmul,v,mul_smul]
  · letI := (residueMap a).toAlgebra
    letI := (residueMap b).toAlgebra
    letI := (residueMap i).toAlgebra
    letI := ((residueMap b).comp (residueMap a)).toAlgebra
    haveI : IsScalarTower (Residue A) (Residue V) (Residue W) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.IsAlgebraic (Residue A) (Residue V) := residue_algebraic a
    let q : Residue B →ₐ[Residue A] Residue W :=
      { residueMap d with commutes' := fun x => DFunLike.congr_fun er x }
    have tr : Transcendental (Residue V) (residue W (f t)) := by
      rw [← residueMap_residue d]
      apply Transcendental.extendScalars (R := Residue A)
      exact fun e => h.2 ((isAlgebraic_algHom_iff q q.injective).mp e)
    exact .inr ⟨(residue_ne_zero_iff W _).mp tr.ne_zero,tr⟩
end Change

open private moveHenselization from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange

section Union
variable {F H U : Type v} [Field F] [Field H] [Field U] [Algebra F H] [Algebra H U]
  {B : ValuationSubring F} {C : ValuationSubring H} {W : ValuationSubring U}
  (h : IsHenselization.{v,v,v} B C)
  (l : IsValuedEmbedding C W (algebraMap H U))

/- The henselization of R inside U contains H by uniqueness over F.
If H and R generate U, this identifies the whole compositum. -/
include h l in
lemma hensCompositum {R : Type v} [Field R] [Algebra R U]
    (hw : Henselian W)
    (inc : ∀ x, algebraMap H U (algebraMap F H x) ∈ Set.range (algebraMap R U))
    (gen : ∀ P : IntermediateField R U, (∀ x, algebraMap H U x ∈ P) → P = ⊤) :
    IsHenselization.{v,v,v} (W.comap (algebraMap R U)) W := by
  obtain ⟨P,hp⟩ := RankOneDegree.hensInside (E := R) hw
  let r := Gauss.incl W P
  let f := ((algebraMap H U).comp (algebraMap F H)).codRestrict P (by
    intro x
    obtain ⟨y,e⟩ := inc x
    exact e ▸ P.algebraMap_mem y)
  have w : IsValuedEmbedding B (W.comap (algebraMap P U)) f :=
    fun x y => (embedding_comp h.2.1 l x y).trans (r (f x) (f y)).symm
  obtain ⟨g,⟨hg,eg⟩,_⟩ := h.extend_unique hp.2.2.1 w
  have e : (algebraMap P U).comp g = algebraMap H U := by
    apply (h.extend_unique hw (embedding_comp h.2.1 l)).unique
    · exact ⟨embedding_comp hg r,by rw [RingHom.comp_assoc,eg]; rfl⟩
    · exact ⟨l,rfl⟩
  have top := gen P (fun x => (DFunLike.congr_fun e x) ▸ (g x).property)
  have sur : Function.Surjective (algebraMap P U) := fun x =>
    ⟨⟨x,by rw [top]; trivial⟩,rfl⟩
  exact moveHenselization hp (RingHom.id R) (algebraMap P U) (fun x => ⟨x,rfl⟩)
    sur (embedding_id _) r (fun _ => rfl)
end Union

section Closed
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [IsAlgClosed L] {F H U : Type v} [Field F] [Field H] [Field U]
  [Algebra K F] [Algebra F H] [Algebra H U] [Algebra L U]
  {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
  {W : ValuationSubring U}
  (i : IsValuedEmbedding A B (algebraMap K F))
  (h : IsHenselization.{v,v,v} B C)
  (l : IsValuedEmbedding C W (algebraMap H U))

include i h l in
lemma overClosure (closed : Laws.closedDegree.{u,v}) (hw : Henselian W)
    {t : F} (gen : K⟮t⟯ = ⊤) (ht : ValueTranscendental i t ∨ ResidueTranscendental i t)
    (comm : ((algebraMap H U).comp (algebraMap F H)).comp (algebraMap K F) =
      (algebraMap L U).comp (algebraMap K L))
    (top : adjoin H (Set.range (algebraMap L U)) = ⊤) : Defectless W := by
  let V := W.comap (algebraMap L U)
  have b : IsValuedEmbedding V W (algebraMap L U) := extends_iff_comap.mpr rfl
  let f := (algebraMap H U).comp (algebraMap F H)
  have d := embedding_comp h.2.1 l
  have a : IsValuedEmbedding A V (algebraMap K L) := by
    have c := embedding_comp i d
    rw [comm] at c
    exact fun x y => (c x y).trans (b _ _).symm
  have tr := changeParameter i a b d comm ht
  let R := L⟮f t⟯
  let s : R := AdjoinSimple.gen L (f t)
  have rs : L⟮s⟯ = ⊤ := by
    apply lift_injective R
    rw [lift_adjoin_simple,lift_top]
    rfl
  have r := restrict_extension b R
  have down := RankOneDegree.parameterDown (Gauss.incl W R) r b (s := s)
  apply closed r s rs (tr.imp down.1 down.2)
  apply hensCompositum h l hw
  · intro x
    suffices f x ∈ R from ⟨⟨f x,this⟩,rfl⟩
    have hx : x ∈ K⟮t⟯ := by rw [gen]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = t := hy
      exact mem_adjoin_simple_self _ _
    | algebraMap y =>
      have e : f (algebraMap K F y) = algebraMap L U (algebraMap K L y) :=
        DFunLike.congr_fun comm y
      rw [e]
      exact R.algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact R.add_mem ha hb
    | inv _ _ ha => rw [map_inv₀]; exact R.inv_mem ha
    | mul _ _ _ _ ha hb => rw [map_mul]; exact R.mul_mem ha hb
  · intro P hp
    apply eq_top_iff.mpr
    intro x htop
    clear htop
    have hx : x ∈ adjoin H (Set.range (algebraMap L U)) := by rw [top]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨z,rfl⟩ := hy
      exact P.algebraMap_mem (algebraMap L R z)
    | algebraMap y => exact hp y
    | add _ _ _ _ ha hb => exact P.add_mem ha hb
    | inv _ _ ha => exact P.inv_mem ha
    | mul _ _ _ _ ha hb => exact P.mul_mem ha hb
end Closed

section Apply
variable {K : Type u} [Field K] {F H Ω : Type v} [Field F] [Field H] [Field Ω]
    [Algebra K F] [Algebra F H] [Algebra H Ω] [Algebra K H] [IsScalarTower K F H]
    [Algebra K Ω] [IsScalarTower K H Ω] [Algebra.IsAlgebraic H Ω]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
    {W : ValuationSubring Ω}
    (i : IsValuedEmbedding A B (algebraMap K F))
    (l : IsValuedEmbedding C W (algebraMap H Ω))

include i l in
lemma unionDefectless (closed : Laws.closedDegree.{u,v})
    (g : AlgebraicClosure K →ₐ[K] Ω)
    (h : IsHenselization.{v,v,v} B C) {t : F} (gen : K⟮t⟯ = ⊤)
    (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    let U := adjoin H (Set.range g)
    Defectless (W.comap (algebraMap U Ω)) := by
  let U := adjoin H (Set.range g)
  let e := g.toRingHom.codRestrict U (fun x => subset_adjoin H _ ⟨x,rfl⟩)
  letI := e.toAlgebra
  let r := restrict_extension l U
  apply overClosure (L := AlgebraicClosure K) i h r closed
    (henselian_algebraic h.2.2.1 r) gen ht
  · apply RingHom.ext
    intro x
    apply Subtype.ext
    change algebraMap H Ω (algebraMap F H (algebraMap K F x)) = g (algebraMap K _ x)
    rw [g.commutes,IsScalarTower.algebraMap_apply K H Ω,IsScalarTower.algebraMap_apply K F H]
  · apply lift_injective U
    rw [lift_adjoin,lift_top,← Set.range_comp]
    rfl
end Apply

end OneDegree

/-- One-variable defectlessness conditional on the algebraically closed case.
The finite-stage argument in fact only needs defectlessness of the constants. -/
theorem oneDegree_conditional.{a,b} (closed : Laws.closedDegree.{a,b}) :
    Laws.oneDegree.{a,b} := by
  intro K _ F H _ _ _ _ A B C _ hd i t gen ht h M _ _ R j fin
  let Ω := AlgebraicClosure M
  letI := ((algebraMap F H).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F H := IsScalarTower.of_algebraMap_eq' rfl
  letI := ((algebraMap H Ω).comp (algebraMap K H)).toAlgebra
  haveI : IsScalarTower K H Ω := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic H Ω := Algebra.IsAlgebraic.trans H M Ω
  obtain ⟨W,w⟩ := exists_extension R (algebraMap M Ω)
  have l : IsValuedEmbedding C W (algebraMap H Ω) := by
    rw [IsScalarTower.algebraMap_eq H M Ω]
    exact embedding_comp j w
  let g : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  exact OneDegree.descend j (IsScalarTower.toAlgHom H M Ω) w l _
    (OneDegree.stages i l g hd h gen ht)
    (OneDegree.unionDefectless i l closed g h gen ht)

end JointFoundations.FND03.Valued

universe v8_closure_b272d1c95ad6ccf5_u0 v8_closure_b272d1c95ad6ccf5_u1
theorem _root_.«JointFoundations».«FND03».«Valued».«oneDegree» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«oneDegree».{v8_closure_b272d1c95ad6ccf5_u0, v8_closure_b272d1c95ad6ccf5_u1} :=
  @_root_.«JointFoundations».«FND03».«Valued».«oneDegree_conditional».{v8_closure_b272d1c95ad6ccf5_u0, v8_closure_b272d1c95ad6ccf5_u1} (@_root_.«JointFoundations».«FND03».«Valued».«closedDegree».{v8_closure_b272d1c95ad6ccf5_u0, v8_closure_b272d1c95ad6ccf5_u1})
