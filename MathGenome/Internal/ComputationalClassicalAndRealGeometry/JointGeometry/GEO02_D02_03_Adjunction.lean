import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Adjunction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_03
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Normalization

open MvPolynomial
open scoped Pointwise
open _root_.Specs.GEO02.D02_03.Adjunction

private theorem map_span_list {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (xs : List R) :
    Ideal.map f (Ideal.span {x | x ∈ xs}) = Ideal.span {x | x ∈ xs.map f} := by
  rw [Ideal.map_span]
  congr 1
  ext x
  simp [List.mem_map]

private theorem mem_colon_list {R : Type*} [CommRing R]
    (I : Ideal R) (bs : List R) (x : R) :
    x ∈ I.colon (Ideal.span {b | b ∈ bs} : Set R) ↔ ∀ b ∈ bs, x * b ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · exact fun h b hb => h b (Ideal.subset_span hb)
  · intro h b hb
    induction hb using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y z _ _ hy hz => simpa [smul_eq_mul, mul_add] using I.add_mem hy hz
    | smul r y _ hy => simpa [smul_eq_mul, mul_left_comm x r y] using I.mul_mem_left r hy

/-- In the presenting ring, test the colon using the lifts of the ideal generators. -/
theorem liftedColon : liftedColon.{u,v} := by
  intro k _ B _ n f hf a bs
  dsimp only
  have he :
      Ideal.comap f (Ideal.span {f a} * Ideal.span {b | b ∈ bs.map f}) =
        RingHom.ker f ⊔ Ideal.span {b | b ∈ bs.map (fun b => a * b)} := by
    have ha' : Ideal.map f (Ideal.span {a}) = Ideal.span {f a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← map_span_list f, ← ha', ← Ideal.map_mul, Ideal.comap_map_of_surjective f hf, sup_comm]
    congr 1
    rw [Ideal.span_mul_span]
    congr 1
    ext x
    simp [List.mem_map]
  intro p
  rw [mem_colon_list]
  constructor
  · intro h b hb
    exact Submodule.mem_colon_singleton.mpr
      (he ▸ Ideal.mem_comap.mpr (by simpa only [smul_eq_mul, map_mul] using h (f b) (List.mem_map_of_mem hb)))
  · intro h b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    have hm := Submodule.mem_colon_singleton.mp (h r hr)
    change p * r ∈ _ at hm
    exact (map_mul f p r) ▸ Ideal.mem_comap.mp (he.symm ▸ hm)

section Kernel

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}
variable (f : MvPolynomial (Fin n) k →ₐ[k] K) (a : MvPolynomial (Fin n) k)
variable (q : Fin m → MvPolynomial (Fin n) k)

private theorem adjunctionEval_rename :
    (adjunctionEval f a q).comp (rename (Fin.castAdd m)) = f := by
  ext i
  simp [adjunctionEval]

private theorem adjunctionEval_new (i : Fin m) :
    adjunctionEval f a q (X (Fin.natAdd n i)) = f (q i) / f a := by
  simp [adjunctionEval]

/-- Clearing the denominator in the quotient by the adjunction equations
identifies the evaluation kernel with the saturation. -/
theorem adjunctionKernel : adjunctionKernel.{u,w} := by
  intro k K _ _ _ n m f a ha q p
  let ι := rename (R := k) (Fin.castAdd (n := n) m)
  let I := adjunctionIdeal (RingHom.ker f.toRingHom) a q
  let ev := adjunctionEval f a q
  let π := Ideal.Quotient.mk I
  have hev (r : MvPolynomial (Fin n) k) : ev (ι r) = f r :=
    DFunLike.congr_fun (adjunctionEval_rename f a q) r
  have hrel (i : Fin m) : ι a * X (Fin.natAdd n i) - ι (q i) ∈ I :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have hold {r : MvPolynomial (Fin n) k} (hr : f r = 0) : ι r ∈ I :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr)
  have hle : I ≤ RingHom.ker ev.toRingHom := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr (fun r hr => ?_)) (Ideal.span_le.mpr ?_)
    · exact RingHom.mem_ker.mpr (hev r |>.trans hr)
    · rintro _ ⟨i, rfl⟩
      change ev (ι a * X (Fin.natAdd n i) - ι (q i)) = 0
      rw [map_sub, map_mul, hev, hev, adjunctionEval_new]
      rw [mul_comm (f a), div_mul_cancel₀ _ ha, sub_self]
  change ev p = 0 ↔ ∃ e : ℕ, ι a ^ e * p ∈ I
  constructor
  · intro hp
    have clear (r : MvPolynomial (Fin (n + m)) k) :
        ∃ e : ℕ, ∃ s : MvPolynomial (Fin n) k, π (ι a ^ e * r) = π (ι s) := by
      induction r using MvPolynomial.induction_on with
      | C c => exact ⟨0, C c, by simp [ι]⟩
      | add r t hr ht =>
        obtain ⟨e, s, hs⟩ := hr
        obtain ⟨d, v, hv⟩ := ht
        refine ⟨e + d, a ^ d * s + a ^ e * v, ?_⟩
        simp only [map_mul, map_add, map_pow] at hs hv ⊢
        rw [pow_add]
        linear_combination (π (ι a)) ^ d * hs + (π (ι a)) ^ e * hv
      | mul_X r j hr =>
        obtain ⟨e, s, hs⟩ := hr
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · refine ⟨e, s * X i, ?_⟩
          simp only [← mul_assoc, map_mul, hs, ι, rename_X]
        · refine ⟨e + 1, s * q i, ?_⟩
          have hi : π (ι a) * π (X (Fin.natAdd n i)) = π (ι (q i)) := by
            have hi := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel i)
            simpa [π, map_sub, map_mul, sub_eq_zero] using hi
          simp only [map_mul, map_pow] at hs ⊢
          rw [pow_succ]
          linear_combination (π (ι a) * π (X (Fin.natAdd n i))) * hs + π (ι s) * hi
    obtain ⟨e, s, hs⟩ := clear p
    have hdiff : ι a ^ e * p - ι s ∈ I :=
      Ideal.Quotient.eq.mp hs
    have hzero := RingHom.mem_ker.mp (hle hdiff)
    change ev (ι a ^ e * p - ι s) = 0 at hzero
    rw [map_sub, map_mul, map_pow, hp, mul_zero, zero_sub, neg_eq_zero, hev] at hzero
    exact ⟨e, sub_add_cancel (ι a ^ e * p) (ι s) ▸ I.add_mem hdiff (hold hzero)⟩
  · rintro ⟨e, he⟩
    have hh := RingHom.mem_ker.mp (hle he)
    change ev (ι a ^ e * p) = 0 at hh
    rw [map_mul, map_pow, hev] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ ha)

/-- The old variables generate the given algebra and the new variables generate
the adjoining fractions. -/
theorem adjunctionRange : adjunctionRange.{u,w} := by
  intro k K _ _ _ n m f a q
  have h (g : Fin n → K) (h : Fin m → K) :
      Set.range (Fin.append g h) = Set.range g ∪ Set.range h := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl ⟨j, by simp⟩
      · exact Or.inr ⟨j, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd m i, by simp⟩
      · exact ⟨Fin.natAdd n i, by simp⟩
  rw [adjunctionEval, ← Algebra.adjoin_range_eq_range_aeval,
    h, Algebra.adjoin_union, Set.range_comp' f X,
    ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top]

end Kernel


section Codes

open _root_.Specs.GEO02.Division
open Groebner.CodedDivision
open JointGeometry.Specs.IdealOperations (spanList)
open private smallOrder eliminationOrder eliminationBlock
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_03

open private firstLess pad comparisonOf from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_03

private structure ComparisonLaws {n : ℕ} (less : Exponent n → Exponent n → Bool) : Prop where
  irrefl : ∀ a, ¬ less a a = true
  transLE : ∀ a b c, (¬ less b a = true) → (¬ less c b = true) → ¬ less c a = true
  antisymmLE : ∀ a b, (¬ less b a = true) → (¬ less a b = true) → a = b
  totalLE : ∀ a b, (¬ less b a = true) ∨ (¬ less a b = true)
  asymm : ∀ a b, less a b = true → ¬ less b a = true
  mono : ∀ a b, a ≤ b → ¬ less b a = true
  addLE : ∀ a b, (¬ less b a = true) → ∀ c, ¬ less (b + c) (a + c) = true
  wellFounded : WellFounded (fun a b => less a b = true)

private theorem comparisonLaws {n : ℕ} (ref : MonomialOrder (Fin n))
    (less : Exponent n → Exponent n → Bool)
    (exact_lt : ∀ a b : Fin n →₀ ℕ, less a b = true ↔ ref.toSyn a < ref.toSyn b) :
    ComparisonLaws less := by
  let key (a : Exponent n) := ref.toSyn (Exponent.toFinsupp a)
  have hlt (a b : Exponent n) : less a b = true ↔ key a < key b :=
    exact_lt (Exponent.toFinsupp a) (Exponent.toFinsupp b)
  have hle (a b : Exponent n) : (¬ less b a = true) ↔ key a ≤ key b :=
    (not_congr (hlt b a)).trans not_lt
  have hkey (a b : Exponent n) : key (a + b) = key a + key b := by
    change ref.toSyn (Exponent.toFinsupp (a + b)) =
      ref.toSyn (Exponent.toFinsupp a) + ref.toSyn (Exponent.toFinsupp b)
    rw [show Exponent.toFinsupp (a + b) = Exponent.toFinsupp a + Exponent.toFinsupp b by
      ext i; rfl, map_add]
  refine
    { irrefl := fun a => (hle a a).mpr le_rfl
      transLE := fun a b c h₁ h₂ => (hle _ _).mpr ((hle _ _).mp h₁ |>.trans ((hle _ _).mp h₂))
      antisymmLE := fun a b h₁ h₂ => Exponent.toFinsupp.injective
        (ref.toSyn.injective (le_antisymm ((hle _ _).mp h₁) ((hle _ _).mp h₂)))
      totalLE := fun a b => (le_total (key a) (key b)).imp (hle _ _).mpr (hle _ _).mpr
      asymm := fun a b h => (hle _ _).mpr ((hlt _ _).mp h).le
      mono := fun a b h => (hle _ _).mpr (ref.toSyn_monotone h)
      addLE := fun a b h c => (hle _ _).mpr (by
        simpa only [hkey] using add_le_add_left ((hle _ _).mp h) (key c))
      wellFounded := Subrelation.wf (fun {_ _} h => (hlt _ _).mp h)
        (InvImage.wf key ref.wellFoundedLT_syn) }

/-- Native monomial-order data on finite exponent vectors, with the ordering
laws supplied as proofs. -/
private def orderWithComparison {n : ℕ} (less : Exponent n → Exponent n → Bool)
    (h : ComparisonLaws less) : MonomialOrder (Fin n) := by
  let lo : LinearOrder (Exponent n) :=
    { le := fun a b => ¬ less b a = true
      lt := fun a b => less a b = true
      le_refl := h.irrefl
      le_trans := h.transLE
      le_antisymm := h.antisymmLE
      le_total := h.totalLE
      lt_iff_le_not_ge := fun a b => ⟨fun hab => ⟨h.asymm a b hab, not_not_intro hab⟩,
        fun hab => not_not.mp hab.2⟩
      toDecidableLE := fun a b => inferInstanceAs (Decidable (¬ less b a = true))
      toDecidableLT := fun a b => inferInstanceAs (Decidable (less a b = true))
      min := fun a b => if ¬ less b a = true then a else b
      max := fun a b => if ¬ less b a = true then b else a }
  have hadd : @IsOrderedAddMonoid (Exponent n) inferInstance lo.toPartialOrder.toPreorder := by
    refine @IsOrderedAddMonoid.mk (Exponent n) inferInstance lo.toPartialOrder.toPreorder h.addLE ?_
    intro a b hab c
    change ¬ less (c + b) (c + a) = true
    simpa only [add_comm c] using h.addLE a b hab c
  exact
    { syn := Exponent n
      linearOrderSyn := lo
      toSyn :=
        { toFun := fun a i => a i
          invFun := fun a =>
            { support := Finset.univ.filter (fun i => a i ≠ 0)
              toFun := a
              mem_support_toFun := by simp }
          left_inv := fun a => Finsupp.ext fun i => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }
      toSyn_monotone := fun a b hab => h.mono _ _ hab
      isOrderedAddMonoid_syn := hadd
      wellFoundedLT_syn := h.wellFounded }

private def smallLess (n : ℕ) (a b : Exponent n) : Bool :=
  firstLess (n + 1) (fun i => pad a i.rev) (fun i => pad b i.rev)

private def largeLess (n : ℕ) (a b : Exponent n) : Bool :=
  firstLess n (fun i => a i.rev) (fun i => b i.rev)

private theorem as_function {n : ℕ} (a : Fin n →₀ ℕ) :
    Exponent.toFinsupp (fun i => a i) = a :=
  Finsupp.equivFunOnFinite_symm_coe a

private theorem smallLess_exact (n : ℕ) (a b : Fin n →₀ ℕ) :
    smallLess n a b = true ↔ (smallOrder n).toSyn a < (smallOrder n).toSyn b := by
  have h := (IdealOperations.smallComparison n).exact_lt (fun i => a i) (fun i => b i)
  rw [as_function, as_function] at h
  exact h

private theorem largeLess_exact (n : ℕ) (a b : Fin n →₀ ℕ) :
    largeLess n a b = true ↔ (eliminationOrder n).toSyn a < (eliminationOrder n).toSyn b := by
  have h := (IdealOperations.largeComparison n).exact_lt (fun i => a i) (fun i => b i)
  rw [as_function, as_function] at h
  exact h

private def executableSmallOrder (n : ℕ) :=
  orderWithComparison (smallLess n) (comparisonLaws (smallOrder n) _ (smallLess_exact n))

private def executableLargeOrder (n : ℕ) :=
  orderWithComparison (largeLess n) (comparisonLaws (eliminationOrder n) _ (largeLess_exact n))

private def cmp (n : ℕ) : Comparison (executableSmallOrder n) :=
  comparisonOf _ (smallLess n) (IdealOperations.smallComparison n).computable (by
    intro a b
    rfl)

private def largeCmp (n : ℕ) : Comparison (executableLargeOrder n) :=
  comparisonOf _ (largeLess n) (IdealOperations.largeComparison n).computable (by
    intro a b
    rfl)

private theorem executableRestriction (n : ℕ) :
    JointGeometry.Specs.BlockBridge.IsRestriction
      (r := 1) (executableSmallOrder n) (executableLargeOrder (n + 1)) := by
  intro a b
  change (¬ smallLess n b a = true) ↔
    ¬ largeLess (n + 1) (VariableBlocks.extendExponent 1 b) (VariableBlocks.extendExponent 1 a) = true
  rw [smallLess_exact, largeLess_exact, not_lt, not_lt]
  exact VariableBlocks.restrictedOrder_isRestriction _ a b

private theorem executableBlock (n : ℕ) (a : Fin n →₀ ℕ) (b : Fin (n + 1) →₀ ℕ)
    (h : ∃ j : Fin 1, 0 < b (VariableBlocks.addedIndex n 1 j)) :
    (executableLargeOrder (n + 1)).toSyn (VariableBlocks.extendExponent 1 a) <
      (executableLargeOrder (n + 1)).toSyn b :=
  (largeLess_exact _ _ _).mpr (eliminationBlock n a b h)

variable {k : Type*} [Field k] (E : EffectiveField k)
local notation "scalar" => E.toScalarCoding
private abbrev CodePoly (n : ℕ) := Stored E (cmp n).toStorageOrder
local notation "S" => CodePoly E

private def operations (n : ℕ) :=
  IdealOperations.algorithms E (cmp n) (largeCmp (n + 1))
    (executableRestriction n) (executableBlock n)

private def one (n : ℕ) : S n :=
  single E (cmp n) 0 ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

private theorem denote_one (n : ℕ) : denote (one E n) = 1 := by
  have he : Exponent.toFinsupp (0 : Exponent n) = 0 := by ext i; rfl
  simp [one, he, ScalarCoding.value, E.one_correct, monomial_zero']

private def pack {n : ℕ} (p : PolynomialCode) (h : p.Valid scalar n) : S n :=
  sum E (cmp n) (p.pmap
    (fun t ht => single E (cmp n) (fun i => t.1[i.val]?.getD 0) ⟨t.2, ht⟩)
    (fun t ht => (h t ht).2))

private theorem denote_pack {n : ℕ} (p : PolynomialCode) (h : p.Valid scalar n) :
    denote (pack E p h) = p.denote scalar n := by
  rw [pack, denote_sum, List.map_pmap, PolynomialCode.denote, SparseStorage.denote,
    List.map_map]
  congr 1
  rw [← List.pmap_eq_map (fun t ht => (h t ht).2)]
  apply List.pmap_congr_left
  intro t ht h₁ h₂
  simp

private def unpack {n : ℕ} (p : S n) : PolynomialCode :=
  p.val.map fun t => (List.ofFn t.1, t.2)

private theorem valid_unpack {n : ℕ} (p : S n) : (unpack E p).Valid scalar n := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact ⟨List.length_ofFn, (p.property.2 s hs).1⟩

private theorem denote_unpack {n : ℕ} (p : S n) : (unpack E p).denote scalar n = denote p := by
  unfold unpack PolynomialCode.denote
  have he : (p.val.map (fun t => (List.ofFn t.1, t.2))).map
      (fun t => (fun i : Fin n => t.1[i.val]?.getD 0, t.2)) = p.val := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id p.val]
    apply List.map_congr_left
    intro t _
    simp
  rw [he]
  rfl

private def packList {n : ℕ} (ps : List PolynomialCode) (h : ∀ p ∈ ps, p.Valid scalar n) :
    List (S n) := ps.pmap (fun p hp => pack E p hp) h

private theorem denote_packList {n : ℕ} (ps : List PolynomialCode) (h : ∀ p ∈ ps, p.Valid scalar n) :
    (packList E ps h).map denote = ps.map (PolynomialCode.denote scalar n) := by
  rw [packList, List.map_pmap, ← List.pmap_eq_map h]
  apply List.pmap_congr_left
  intro p hp h₁ h₂
  apply denote_pack

private theorem span_code_eq {n : ℕ} (ps : List PolynomialCode) :
    codeSpan scalar n ps = spanList (ps.map (PolynomialCode.denote scalar n)) := by
  unfold codeSpan spanList
  congr 1
  ext p
  simp [List.mem_map]

private theorem span_presentation (Q : PresentationCode) :
    Q.relations scalar = spanList (Q.2.map (PolynomialCode.denote scalar Q.1)) :=
  span_code_eq E Q.2

private def colonIntersection {n : ℕ} (F : List (S n)) (bs : List (S n)) : List (S n) :=
  bs.foldr (fun b acc => (operations E n).intersection ((operations E n).quotient F b) acc)
    [one E n]

private theorem mem_colonIntersection {n : ℕ} (F bs : List (S n))
    (p : MvPolynomial (Fin n) k) :
    p ∈ spanList ((colonIntersection E F bs).map denote) ↔
      ∀ b ∈ bs.map denote, p ∈ (spanList (F.map denote)).colon {b} := by
  induction bs with
  | nil => simp [colonIntersection, denote_one, spanList]
  | cons b bs ih =>
    change p ∈ spanList (((operations E n).intersection
      ((operations E n).quotient F b) (colonIntersection E F bs)).map denote) ↔ _
    rw [(operations E n).intersection_correct, (operations E n).quotient_correct,
      Ideal.mem_inf, ih]
    simp

private def member {n : ℕ} (F : List (S n)) (p : S n) : Bool :=
  ((operations E n).radical ((operations E n).quotient F p) (one E n)).isSome

private theorem member_true {n : ℕ} (F : List (S n)) (p : S n) :
    member E F p = true ↔ denote p ∈ spanList (F.map denote) := by
  rw [member, Option.isSome_iff_ne_none,
    ((operations E n).radical_correct _ _).1,
    (operations E n).quotient_correct, denote_one]
  simp [Ideal.mem_radical_iff, Submodule.mem_colon_singleton]

variable {A K : Type*} [CommRing A] [Algebra k A] [Field K] [Algebra A K] [Algebra k K]
variable (P : BasePresentation E.toScalarCoding A)

private theorem list_span_append {n : ℕ} (xs ys : List (MvPolynomial (Fin n) k)) :
    spanList (xs ++ ys) = spanList xs ⊔ spanList ys := by
  rw [spanList, spanList, spanList, ← Ideal.span_union]
  congr 1
  ext x
  simp

/-- Intersect the lifted singleton colons and test their intersection against
the lifted principal ideal. -/
def quotientProcedure : QuotientProcedure (K := K) (A := A) E P := by
  intro Q a bs hQ ha hbs
  let n := Q.presentation.1
  let L := packList E Q.presentation.2 hQ.1
  let t := pack E a ha
  let G := packList E bs hbs
  let F := L ++ G.map (mul E (cmp n) t)
  let U := colonIntersection E F G
  let V := t :: L
  refine ⟨(U.map (unpack E), U.all (member E V)), ?_⟩
  let f : MvPolynomial (Fin n) k →+* Q.image K P := (Q.eval K P).rangeRestrict.toRingHom
  let N := (Ideal.span {f (denote t)} * Ideal.span {b | b ∈ (G.map denote).map f}).colon
    (Ideal.span {b | b ∈ (G.map denote).map f} : Set (Q.image K P))
  let M : Ideal (Q.image K P) := Ideal.span {f (denote t)}
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have hker : spanList (L.map denote) = RingHom.ker f := by
    dsimp only [L]
    refine (congrArg spanList (denote_packList E Q.presentation.2 hQ.1)).trans ?_
    refine (span_presentation E Q.presentation).symm.trans (hQ.2.2.2.trans ?_)
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hF : spanList (F.map denote) =
      RingHom.ker f ⊔ Ideal.span {b | b ∈ (G.map denote).map (fun b => denote t * b)} := by
    dsimp only [F]
    rw [List.map_append, list_span_append, hker]
    congr 1
    simp only [spanList, List.map_map, Function.comp_def, denote_mul]
    rfl
  have hU : spanList (U.map denote) = Ideal.comap f N := by
    ext p
    rw [Ideal.mem_comap, liftedColon f hf (denote t) (G.map denote), ← hF]
    exact mem_colonIntersection E F G p
  have hV : spanList (V.map denote) = Ideal.comap f M := by
    change Ideal.span {b | b ∈ (denote t :: L.map denote)} = _
    rw [show {b | b ∈ (denote t :: L.map denote)} =
      {denote t} ∪ {b | b ∈ L.map denote} by ext b; simp,
      Ideal.span_union, ← spanList, hker]
    change _ = Ideal.comap f (Ideal.span {f (denote t)})
    rw [← Set.image_singleton (f := f), ← Ideal.map_span, Ideal.comap_map_of_surjective f hf]
    rfl
  have htest : U.all (member E V) = true ↔ N = M := by
    rw [List.all_eq_true]
    simp only [member_true]
    have hle : M ≤ N := by
      intro x hx
      apply Submodule.mem_colon.mpr
      intro y hy
      exact Ideal.mul_mem_mul hx hy
    rw [le_antisymm_iff, and_iff_left hle, ← Ideal.comap_le_comap_iff_of_surjective f hf N M,
      ← hU, ← hV]
    change (∀ x ∈ U, denote x ∈ _) ↔ Ideal.span {p | p ∈ U.map denote} ≤ _
    rw [Ideal.span_le]
    exact ⟨fun h _ hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx,
      fun h x hx => h (List.mem_map_of_mem hx)⟩
  have hlist : (U.map (unpack E)).map (Q.evalCode K P) = (U.map denote).map f := by
    simp only [List.map_map, Function.comp_def, EmbeddedPresentation.evalCode, f, denote_unpack]
    rfl
  have hmap : Ideal.span {p | p ∈ (U.map denote).map f} = N := by
    rw [← map_span_list, ← spanList, hU, Ideal.map_comap_of_surjective f hf]
  have ha' : f (denote t) = Q.evalCode K P a := by
    dsimp only [t]
    rw [denote_pack]
    rfl
  have hbs' : (G.map denote).map f = bs.map (Q.evalCode K P) := by
    dsimp only [G]
    rw [denote_packList, List.map_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact valid_unpack E p
  · simpa only [quotientCorrect, hlist, N, ha', hbs'] using hmap
  · simpa only [N, M, ha', hbs'] using htest


section Fractions

variable [IsDomain A] [IsFractionRing A K] [IsScalarTower k A K]

private noncomputable abbrev baseMap : MvPolynomial (Fin P.code.1) k →ₐ[k] K :=
  (IsScalarTower.toAlgHom k A K).comp P.eval

private structure StoredFraction (E : EffectiveField k) (P : BasePresentation E.toScalarCoding A) where
  num : CodePoly E (P.code.1)
  den : CodePoly E (P.code.1)
  den_ne : baseMap (K := K) E P (denote den) ≠ 0

local notation "T" => StoredFraction (K := K) E P
local notation "g" => baseMap (K := K) E P
private abbrev baseCmp (P : BasePresentation E.toScalarCoding A) := cmp P.code.1
local notation "cp" => baseCmp E P

private noncomputable def value (x : T) : K :=
  g (denote x.num) / g (denote x.den)

private def fracOfPoly (r : CodePoly E (P.code.1)) : T :=
  ⟨r, one E P.code.1, by simp [denote_one]⟩

omit [IsDomain A] [IsFractionRing A K] in
@[simp] private theorem value_ofPoly (r : CodePoly E (P.code.1)) :
    value E P (fracOfPoly E P r : T) = g (denote r) := by
  simp [value, fracOfPoly, denote_one]

private def fracOfCode (r : FractionCode) (hr : r.Valid P) : T :=
  ⟨pack E r.1 hr.1, pack E r.2 hr.2.1, by
    rw [denote_pack]
    exact fun h => hr.2.2 ((IsFractionRing.injective A K) (h.trans (map_zero _).symm))⟩

omit [IsDomain A] in
private theorem value_ofCode (r : FractionCode) (hr : r.Valid P) :
    value E P (fracOfCode E P r hr : T) = r.denote K P := by
  simp only [value, fracOfCode, denote_pack]
  rfl

private def fracAdd (x y : T) : T :=
  ⟨add E cp (mul E cp x.num y.den) (mul E cp y.num x.den),
    mul E cp x.den y.den, by
      rw [denote_mul, map_mul]
      exact mul_ne_zero x.den_ne y.den_ne⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem value_add (x y : T) :
    value E P (fracAdd E P x y) = value E P x + value E P y := by
  simp only [value, fracAdd, denote_add, denote_mul, map_add, map_mul]
  rw [div_add_div _ _ x.den_ne y.den_ne]
  ring

private def fracMul (x y : T) : T :=
  ⟨mul E cp x.num y.num, mul E cp x.den y.den, by
    rw [denote_mul, map_mul]
    exact mul_ne_zero x.den_ne y.den_ne⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem value_mul (x y : T) :
    value E P (fracMul E P x y) = value E P x * value E P y := by
  simp only [value, fracMul, denote_mul, map_mul, div_mul_div_comm]

private def fracDiv (x y : T) (hy : value E P y ≠ 0) : T :=
  ⟨mul E cp x.num y.den, mul E cp x.den y.num, by
    rw [denote_mul, map_mul]
    exact mul_ne_zero x.den_ne (fun h => hy (by simp [value, h]))⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem value_div (x y : T) (hy : value E P y ≠ 0) :
    value E P (fracDiv E P x y hy) = value E P x / value E P y := by
  simp only [value, fracDiv, denote_mul, map_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private def fracPow (x : T) : ℕ → T
  | 0 => fracOfPoly E P (one E P.code.1)
  | e + 1 => fracMul E P (fracPow x e) x

private theorem value_pow (x : T) (e : ℕ) :
    value E P (fracPow E P x e) = value E P x ^ e := by
  induction e with
  | zero => simp [fracPow, denote_one]
  | succ e ih => simp [fracPow, value_mul, ih, pow_succ]

private def fracProd (xs : List T) : T :=
  xs.foldr (fracMul E P) (fracOfPoly E P (one E P.code.1))

private theorem value_prod (xs : List T) :
    value E P (fracProd E P xs) = (xs.map (value E P)).prod := by
  induction xs with
  | nil => simp [fracProd, denote_one]
  | cons x xs ih =>
    change value E P (fracMul E P x (fracProd E P xs)) = _
    rw [value_mul, ih, List.map_cons, List.prod_cons]

private def fracSum (xs : List T) : T :=
  xs.foldr (fracAdd E P) (fracOfPoly E P (zero E cp))

private theorem value_sum (xs : List T) :
    value E P (fracSum E P xs) = (xs.map (value E P)).sum := by
  induction xs with
  | nil => simp [fracSum]
  | cons x xs ih =>
    change value E P (fracAdd E P x (fracSum E P xs)) = _
    rw [value_add, ih, List.map_cons, List.sum_cons]

private def evaluateTerm {n : ℕ} (xs : Fin n → T)
    (t : List ℕ × ℕ) (ht : E.toScalarCoding.Valid t.2) : T :=
  fracMul E P (fracOfPoly E P (single E cp 0 ⟨t.2, ht⟩))
    (fracProd E P (List.ofFn fun i => fracPow E P (xs i) (t.1[i.val]?.getD 0)))

private theorem value_term {n : ℕ} (xs : Fin n → T)
    (t : List ℕ × ℕ) (ht : E.toScalarCoding.Valid t.2) :
    value E P (evaluateTerm E P xs t ht) =
      aeval (value E P ∘ xs)
        (monomial (Exponent.toFinsupp (fun i : Fin n => t.1[i.val]?.getD 0)) (E.toScalarCoding.value t.2)) := by
  have h : Exponent.toFinsupp (0 : Exponent P.code.1) = 0 := by ext i; rfl
  rw [evaluateTerm, value_mul, value_ofPoly, denote_single, h, monomial_zero',
    value_prod, List.map_ofFn, List.prod_ofFn, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [value_pow, Exponent.toFinsupp]

private def evaluateFraction {n : ℕ} (xs : Fin n → T)
    (p : PolynomialCode) (hp : p.Valid scalar n) : T :=
  fracSum E P (p.pmap (evaluateTerm E P xs) (fun t ht => (hp t ht).2))

private theorem value_evaluate {n : ℕ} (xs : Fin n → T)
    (p : PolynomialCode) (hp : p.Valid scalar n) :
    value E P (evaluateFraction E P xs p hp) =
      aeval (value E P ∘ xs) (p.denote scalar n) := by
  rw [evaluateFraction, value_sum, List.map_pmap, PolynomialCode.denote, SparseStorage.denote,
    map_list_sum, List.map_map, List.map_map]
  congr 1
  rw [← List.pmap_eq_map (fun t ht => (hp t ht).2)]
  apply List.pmap_congr_left
  intro t ht h₁ h₂
  apply value_term

private def fractionOutput (x : T) : FractionCode :=
  (unpack E x.num, unpack E x.den)

omit [IsDomain A] [IsFractionRing A K] in
private theorem fractionOutput_valid (x : T) : (fractionOutput E P x).Valid P := by
  refine ⟨valid_unpack E _, valid_unpack E _, ?_⟩
  intro h
  apply x.den_ne
  change algebraMap A K (P.eval (denote x.den)) = 0
  have hz : P.eval (denote x.den) = 0 := by
    simpa only [fractionOutput, BasePresentation.evalCode, denote_unpack] using h
  rw [hz, map_zero]

omit [IsDomain A] [IsFractionRing A K] in
private theorem fractionOutput_value (x : T) : (fractionOutput E P x).denote K P = value E P x := by
  simp only [FractionCode.denote, BasePresentation.evalCode, fractionOutput, denote_unpack]
  rfl


private def storedX (n : ℕ) (i : Fin n) : S n :=
  single E (cmp n) (fun j => if j = i then 1 else 0) ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

private theorem denote_storedX (n : ℕ) (i : Fin n) : denote (storedX E n i) = X i := by
  have h : Exponent.toFinsupp (fun j : Fin n => if j = i then 1 else 0) = Finsupp.single i 1 := by
    ext j
    simp [Exponent.toFinsupp, Finsupp.single_apply, eq_comm]
  simp [storedX, h, ScalarCoding.value, E.one_correct, X]

open private recode denote_recode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_03

private def extendCode {n : ℕ} (m : ℕ) (p : S n) : S (n + m) :=
  recode E (cmp n) (cmp (n + m)) (fun a => Fin.append a 0) p

private theorem denote_extendCode {n : ℕ} (m : ℕ) (p : S n) :
    denote (extendCode E m p) = rename (Fin.castAdd m) (denote p) := by
  rw [extendCode, denote_recode]
  change _ = rename (Fin.castAdd m) (List.sum _)
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have he : Exponent.toFinsupp (Fin.append t.1 (0 : Fin m → ℕ)) =
      VariableBlocks.extendExponent m (Exponent.toFinsupp t.1) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append t.1 (0 : Fin m → ℕ) (Fin.castAdd m j) =
        VariableBlocks.extendExponent m (Exponent.toFinsupp t.1)
          (VariableBlocks.retainedIndex n m j)
      rw [VariableBlocks.extendExponent_retained, Fin.append_left]
      rfl
    · change Fin.append t.1 (0 : Fin m → ℕ) (Fin.natAdd n j) =
        VariableBlocks.extendExponent m (Exponent.toFinsupp t.1)
          (VariableBlocks.addedIndex n m j)
      rw [VariableBlocks.extendExponent_added, Fin.append_right]
      rfl
  simp [rename_monomial, he, VariableBlocks.extendExponent,
    JointGeometry.Specs.VariableBlocks.extendExponentValue, Finsupp.embDomain_eq_mapDomain]

/-- Saturate the finite list of adjunction equations and encode the new
variable images by arithmetic on fractions in the original presentation. -/
def adjunctionProcedure : AdjunctionProcedure (K := K) E P := by
  intro Q a qs hQ ha hqs hne
  let n := Q.presentation.1
  let m := qs.length
  let ce := cmp (n + m)
  let xs (i : Fin n) : FractionCode := Q.2[i.val]'(hQ.2.1.symm ▸ i.isLt)
  have hx (i : Fin n) : (xs i).Valid P := hQ.2.2.1 _ (List.get_mem Q.2 _)
  let rs (i : Fin n) : T := fracOfCode E P (xs i) (hx i)
  let v (p : PolynomialCode) (h : p.Valid scalar n) := evaluateFraction E P rs p h
  let da := v a ha
  have hda : value E P da ≠ 0 := by
    have hf : aeval (value E P ∘ rs) = Q.eval K P := by
      ext i
      simp only [aeval_X, Function.comp_apply]
      change value E P (fracOfCode E P (xs i) (hx i)) = _
      rw [value_ofCode]
      have hi : i.val < Q.2.length := hQ.2.1.symm ▸ i.isLt
      simp [EmbeddedPresentation.eval, xs, List.getElem?_eq_getElem hi]
    change value E P (evaluateFraction E P rs a ha) ≠ 0
    rw [value_evaluate, hf]
    exact hne
  let new (i : Fin m) := fracDiv E P (v (qs.get i) (hqs _ (List.get_mem qs i))) da hda
  let images := Q.2 ++ List.ofFn (fun i => fractionOutput E P (new i))
  let aStored := pack E a ha
  let lifted := (packList E Q.presentation.2 hQ.1).map (extendCode E m)
  let eqs := List.ofFn fun i : Fin m =>
    sub E ce (mul E ce (extendCode E m aStored) (storedX E (n + m) (Fin.natAdd n i)))
      (extendCode E m (pack E (qs.get i) (hqs _ (List.get_mem qs i))))
  let G := (operations E (n + m)).saturation (lifted ++ eqs) (extendCode E m aStored)
  let out : EmbeddedPresentation := ((n + m, G.map (unpack E)), images)
  refine ⟨out, rfl, ?_⟩
  let f := Q.eval K P
  have hfx (i : Fin n) : f (X i) = (xs i).denote K P := by
    have hi : i.val < Q.2.length := hQ.2.1.symm ▸ i.isLt
    simp [f, EmbeddedPresentation.eval, xs, List.getElem?_eq_getElem hi]
  have hv (p : PolynomialCode) (h : p.Valid scalar n) :
      value E P (v p h) = f (p.denote scalar n) := by
    change value E P (evaluateFraction E P rs p h) = _
    rw [value_evaluate]
    have hf : aeval (value E P ∘ rs) = f := by
      ext i
      rw [aeval_X, Function.comp_apply, hfx]
      exact value_ofCode E P _ _
    rw [hf]
  let q (i : Fin m) := (qs.get i).denote scalar n
  have hs : Q.2 = List.ofFn xs := by
    apply List.ext_getElem
    · simpa [n, xs] using hQ.2.1
    · intro i hi hj
      simp [xs]
  have hout : out.eval K P = adjunctionEval f (a.denote scalar n) q := by
    ext j
    change aeval _ (X j) = _
    rw [aeval_X]
    change (images[j.val]?.map (FractionCode.denote K P)).getD 0 = _
    have hj : j.val < n + m := j.isLt
    rw [show images = List.ofFn (Fin.append xs (fun i => fractionOutput E P (new i))) by
      rw [List.ofFn_fin_append, ← hs]]
    simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.map_some, Option.getD_some]
    change (FractionCode.denote K P (Fin.append xs (fun i => fractionOutput E P (new i)) j)) = _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      have hh := DFunLike.congr_fun (adjunctionEval_rename f (a.denote scalar n) q) (X i)
      change adjunctionEval f _ q (rename (Fin.castAdd m) (X i)) = _ at hh
      rw [rename_X] at hh
      exact (hfx i).symm.trans hh.symm
    · rw [Fin.append_right, fractionOutput_value, adjunctionEval_new]
      change value E P (fracDiv E P (v _ _) (v a ha) hda) = _
      rw [value_div, hv, hv]
  have hlift : spanList (lifted.map denote) =
      Ideal.map (rename (Fin.castAdd m)).toRingHom (RingHom.ker f.toRingHom) := by
    rw [← hQ.2.2.2, span_presentation E Q.presentation]
    change Ideal.span {p | p ∈ lifted.map denote} =
      Ideal.map (rename (Fin.castAdd m)).toRingHom
        (Ideal.span {p | p ∈ Q.presentation.2.map (PolynomialCode.denote scalar n)})
    rw [map_span_list]
    congr 1
    dsimp only [lifted]
    rw [List.map_map]
    simp only [Function.comp_def, denote_extendCode]
    have hm := congrArg (List.map (fun p => rename (Fin.castAdd m) p))
      (denote_packList E Q.presentation.2 hQ.1)
    have hsets := congrArg (fun xs => {p | p ∈ xs}) hm
    simp only [List.map_map, Function.comp_def] at hsets ⊢
    exact hsets
  have heqs : spanList (eqs.map denote) =
      Ideal.span (Set.range fun i =>
        rename (Fin.castAdd m) (a.denote scalar n) * X (Fin.natAdd n i) -
          rename (Fin.castAdd m) (q i)) := by
    dsimp only [eqs]
    rw [List.map_ofFn, spanList]
    congr 1
    ext x
    simp [List.mem_ofFn, denote_storedX, denote_extendCode, denote_pack, aStored, ce, q]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    exact valid_unpack E r
  · change images.length = n + m
    simp [images, hQ.2.1, n]
  · intro r hr
    change r ∈ images at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hQ.2.2.1 r hr
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact fractionOutput_valid E P (new i)
  · rw [hout, span_presentation]
    change spanList ((G.map (unpack E)).map (PolynomialCode.denote scalar (n + m))) = _
    rw [List.map_map]
    simp only [Function.comp_def, denote_unpack]
    ext p
    rw [(operations E (n + m)).saturation_correct, denote_extendCode, denote_pack,
      List.map_append, list_span_append, hlift, heqs]
    exact (adjunctionKernel f _ hne q p).symm
  · change (out.eval K P).range = _
    rw [hout, adjunctionRange]
    congr 2
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨qs.get i, List.get_mem qs i, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      exact ⟨i, rfl⟩

end Fractions

end Codes

end JointGeometry.Normalization
