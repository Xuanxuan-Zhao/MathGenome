import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalAffineSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StrongNullstellensatz
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalLocalizationGluing
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalRegularSheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PrimeSpectrum
open SchemeFoundations.ClassicalAffineSets AlgebraicSet
open SchemeFoundations.PrincipalLocalizationGluing

noncomputable section

namespace SchemeFoundations.ClassicalRegularSheaf

universe u

variable {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n}

abbrev regularPresheaf := @Specs.SchemeFoundations.ClassicalRegularSheaf.regularPresheaf
abbrev coordinateEvaluation := @Specs.SchemeFoundations.ClassicalRegularSheaf.coordinateEvaluation
abbrev fractionEvaluation := @Specs.SchemeFoundations.ClassicalRegularSheaf.fractionEvaluation

theorem regular_isSheaf : Specs.SchemeFoundations.ClassicalRegularSheaf.RegularIsSheaf.{u} := by
  classical
  intro k _ _ n Z
  let : PreservesLimits (forget (CommAlgCat.{u} k)) := by
    change PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
      Under.forget (CommRingCat.of k) ⋙ forget CommRingCat.{u})
    infer_instance
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s hs
  let index (x : ↥(⨆ i, U i)) : ι := Classical.choose (Opens.mem_iSup.mp x.property)
  have mem_index (x : ↥(⨆ i, U i)) : x.val ∈ U (index x) :=
    Classical.choose_spec (Opens.mem_iSup.mp x.property)
  let value (x : ↥(⨆ i, U i)) : k := (s (index x)).val ⟨x.val, mem_index x⟩
  have value_eq (x : ↥(⨆ i, U i)) (i : ι) (hx : x.val ∈ U i) :
      value x = (s i).val ⟨x.val, hx⟩ := by
    have h := hs (index x) i
    change restrict inf_le_left (s (index x)) = restrict inf_le_right (s i) at h
    exact congrArg (fun a : regularFunctions (U (index x) ⊓ U i) =>
      a.val ⟨x.val, mem_index x, hx⟩) h
  have hregular : IsRegular (⨆ i, U i) value := by
    intro x
    obtain ⟨W, hW, hxW, a, b, hfrac⟩ := (s (index x)).property ⟨x.val, mem_index x⟩
    refine ⟨W, hW.trans (le_iSup U (index x)), hxW, a, b, fun y => ?_⟩
    exact ⟨(hfrac y).1, (value_eq _ _ (hW y.property)).trans (hfrac y).2⟩
  refine ⟨⟨value, hregular⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact value_eq ⟨x.val, le_iSup U i x.property⟩ i x.property
  · intro t ht
    apply Subtype.ext
    funext x
    exact congrArg (fun a : regularFunctions (U (index x)) =>
      a.val ⟨x.val, mem_index x⟩) (ht (index x))

@[simp] theorem fractionEvaluation_algebraMap (f a : Z.CoordinateRing) :
    fractionEvaluation f (algebraMap Z.CoordinateRing (Localization.Away f) a) =
      coordinateEvaluation (distinguishedOpen f) a := by
  simp [fractionEvaluation, Specs.SchemeFoundations.ClassicalRegularSheaf.fractionEvaluation]

theorem fractionEvaluation_apply :
    Specs.SchemeFoundations.ClassicalRegularSheaf.FractionEvaluationApply.{u} := by
  intro k _ n Z f a m x
  have h := IsLocalization.mk'_spec (Localization.Away f) a (Submonoid.pow f m)
  let atPoint : regularFunctions (distinguishedOpen f) →ₐ[k] k :=
    (Pi.evalAlgHom k (fun _ : distinguishedOpen f => k) x).comp
      (regularFunctions (distinguishedOpen f)).val
  have h' := congrArg ((atPoint.comp (fractionEvaluation f)) :
    Localization.Away f → k) h
  rw [map_mul] at h'
  change (fractionEvaluation f _).val x *
      (fractionEvaluation f (algebraMap _ _ (f ^ m))).val x =
        (fractionEvaluation f (algebraMap _ _ a)).val x at h'
  rw [fractionEvaluation_algebraMap, fractionEvaluation_algebraMap] at h'
  change (fractionEvaluation f _).val x * eval x.val (f ^ m) = eval x.val a at h'
  rw [map_pow] at h'
  exact (eq_div_iff (pow_ne_zero m x.property)).mpr h'

private theorem fractionEvaluation_injective (f : Z.CoordinateRing) :
    Function.Injective (fractionEvaluation f) := by
  intro b c hbc
  obtain ⟨m, a, hsrc⟩ := IsLocalization.Away.surj f (b - c)
  have ha (x : distinguishedOpen f) : eval x.val a = 0 := by
    have h := congrArg (fractionEvaluation f) hsrc
    rw [map_mul, map_sub, hbc, sub_self, zero_mul, fractionEvaluation_algebraMap] at h
    exact (congrArg (fun t : regularFunctions (distinguishedOpen f) => t.val x) h).symm
  have hfa : a * f = 0 := by
    apply eval_ext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : eval x f = 0
    · rw [hx, mul_zero]
    · rw [ha ⟨x, hx⟩, zero_mul]
  have hf : IsUnit (algebraMap Z.CoordinateRing (Localization.Away f) f) :=
    IsLocalization.Away.algebraMap_isUnit f
  have hz : (b - c) * (algebraMap Z.CoordinateRing (Localization.Away f) f ^ m *
      algebraMap Z.CoordinateRing (Localization.Away f) f) = 0 := by
    rw [← mul_assoc, hsrc, ← map_mul, hfa, map_zero]
  apply sub_eq_zero.mp
  exact ((hf.pow m).mul hf).mul_right_cancel (hz.trans (zero_mul _).symm)

private theorem eval_of_algHom (φ : Z.CoordinateRing →ₐ[k] k) :
    ∃ x : Z.Points, eval x = φ := by
  let I := MvPolynomial.vanishingIdeal k Z.carrier
  let ψ := φ.comp (Ideal.Quotient.mkₐ k I)
  let x := ψ ∘ MvPolynomial.X
  have hxψ : ψ = MvPolynomial.aeval x := MvPolynomial.aeval_unique ψ
  have hx : x ∈ Z.carrier := by
    obtain ⟨J, hJ⟩ := Z.isZeroLocus
    rw [← hJ]
    intro p hp
    have hpI : p ∈ I := fun y hy => (hJ.symm ▸ hy : y ∈ MvPolynomial.zeroLocus k J) p hp
    rw [← hxψ]
    change φ (Ideal.Quotient.mk I p) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hpI, map_zero]
  refine ⟨⟨x, hx⟩, AlgHom.ext fun a => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (DFunLike.congr_fun hxψ p).symm

variable [IsAlgClosed k]

/-- A cover of a classical principal open by principal opens also covers the
corresponding open in the prime spectrum. -/
private theorem spec_cover {ι : Type*} (g : ι → Z.CoordinateRing) (f : Z.CoordinateRing)
    (h : distinguishedOpen f ≤ ⨆ i, distinguishedOpen (g i)) :
    basicOpen f ≤ ⨆ i, basicOpen (g i) := by
  let J := Ideal.span (Set.range g)
  have hf : f ∈ J.radical := by
    rw [StrongNullstellensatz.radical_eq_sInf_maximal k Z.CoordinateRing J, Ideal.mem_sInf]
    intro M hM
    obtain ⟨e, he, _⟩ := WeakNullstellensatz.algHom_maximalSpectrum k Z.CoordinateRing
    let φ := e.symm ⟨M, hM.2⟩
    obtain ⟨x, hx⟩ := eval_of_algHom φ
    have hker : RingHom.ker (eval x).toRingHom = M := by
      rw [hx, ← he φ, e.apply_symm_apply]
    by_contra hf
    have hxf : x ∈ distinguishedOpen f := by
      change eval x f ≠ 0
      intro hz
      have hm : f ∈ RingHom.ker (eval x).toRingHom := RingHom.mem_ker.mpr hz
      exact hf (hker ▸ hm)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h hxf)
    have hgi := hM.1 (Ideal.subset_span (Set.mem_range_self i))
    exact hi (show eval x (g i) = 0 from RingHom.mem_ker.mp (hker.symm ▸ hgi))
  intro p hp
  by_contra hn
  apply hp
  apply p.isPrime.radical_le_iff.mpr _ hf
  apply Ideal.span_le.mpr
  rintro a ⟨i, rfl⟩
  by_contra hi
  exact hn (Opens.mem_iSup.mpr ⟨i, hi⟩)

private theorem spec_le {f g : Z.CoordinateRing} (h : distinguishedOpen g ≤ distinguishedOpen f) :
    basicOpen g ≤ basicOpen f := by
  simpa only [iSup_const] using
    (spec_cover (fun _ : Unit => f) g (by simpa only [iSup_const] using h))

omit [IsAlgClosed k] in
private theorem mem_distinguishedOpen (x : Z.Points) (a : Z.CoordinateRing) :
    x ∈ distinguishedOpen a ↔ a ∉ RingHom.ker (eval x).toRingHom := by
  rfl

omit [IsAlgClosed k] in
private theorem classical_le {f g : Z.CoordinateRing} (h : basicOpen g ≤ basicOpen f) :
    distinguishedOpen g ≤ distinguishedOpen f := by
  intro x hx
  let p : PrimeSpectrum Z.CoordinateRing :=
    ⟨RingHom.ker (eval x).toRingHom, RingHom.ker_isPrime _⟩
  exact (mem_distinguishedOpen x f).mpr (h (show p ∈ basicOpen g from hx))

omit [IsAlgClosed k] in
private theorem fractionEvaluation_restrict {f g : Z.CoordinateRing}
    (h : basicOpen g ≤ basicOpen f) (hc : distinguishedOpen g ≤ distinguishedOpen f) :
    (fractionEvaluation g).comp ((ringRes h).restrictScalars k) =
      (restrict hc).comp (fractionEvaluation f) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply RingHom.ext
  intro a
  change fractionEvaluation g (ringRes h (algebraMap _ _ a)) =
    restrict hc (fractionEvaluation f (algebraMap _ _ a))
  rw [ringRes_algebraMap, fractionEvaluation_algebraMap, fractionEvaluation_algebraMap]
  apply Subtype.ext
  rfl

theorem principal_restriction :
    Specs.SchemeFoundations.ClassicalRegularSheaf.PrincipalRestriction.{u} := by
  intro k _ _ n Z f g h
  exact ⟨spec_le h, fractionEvaluation_restrict (spec_le h) h⟩

omit [IsAlgClosed k] in
private theorem distinguishedOpen_neighborhood {U : Opens Z.Points} {x : Z.Points}
    (hx : x ∈ U) : ∃ d : Z.CoordinateRing, x ∈ distinguishedOpen d ∧ distinguishedOpen d ≤ U := by
  obtain ⟨I, hI⟩ :=
    (isClosed_iff_relativeZeroLocus (↑U : Set Z.Points)ᶜ).mp U.isOpen.isClosed_compl
  have hnot : x.val ∉ MvPolynomial.zeroLocus k I := by
    intro hi
    exact (show x ∉ (↑U : Set Z.Points)ᶜ from not_not_intro hx)
      (hI ▸ (show x ∈ Subtype.val ⁻¹' MvPolynomial.zeroLocus k I from hi))
  obtain ⟨p, hp, hpx⟩ := by
    simpa only [MvPolynomial.mem_zeroLocus_iff, not_forall] using hnot
  let d := Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k Z.carrier) p
  refine ⟨d, hpx, fun y hy => ?_⟩
  by_contra hyU
  have hyI : y ∈ Subtype.val ⁻¹' MvPolynomial.zeroLocus k I :=
    hI.symm ▸ (show y ∈ (↑U : Set Z.Points)ᶜ from hyU)
  exact hy (eval_mk y p ▸ (hyI : y.val ∈ MvPolynomial.zeroLocus k I) p hp)

omit [IsAlgClosed k] in
private theorem distinguishedOpen_mul (a b : Z.CoordinateRing) :
    distinguishedOpen (a * b) = distinguishedOpen a ⊓ distinguishedOpen b := by
  ext x
  change eval x (a * b) ≠ 0 ↔ eval x a ≠ 0 ∧ eval x b ≠ 0
  simp [mul_eq_zero, not_or]

omit [IsAlgClosed k] in
private theorem regular_local_lift {f : Z.CoordinateRing}
    (s : regularFunctions (distinguishedOpen f)) (x : distinguishedOpen f) :
    ∃ (g : Z.CoordinateRing) (h : distinguishedOpen g ≤ distinguishedOpen f),
      x.val ∈ distinguishedOpen g ∧
        ∃ a : Localization.Away g, fractionEvaluation g a = restrict h s := by
  obtain ⟨V, hV, hxV, a, b, hfrac⟩ := s.property x
  obtain ⟨d, hxd, hdV⟩ := distinguishedOpen_neighborhood hxV
  let g := b * d
  have hgV : distinguishedOpen g ≤ V := by
    rw [show g = b * d from rfl, distinguishedOpen_mul]
    exact inf_le_right.trans hdV
  have hxg : x.val ∈ distinguishedOpen g := by
    change eval x.val (b * d) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hfrac ⟨x.val, hxV⟩).1 hxd
  refine ⟨g, hgV.trans hV, hxg,
    IsLocalization.mk' (Localization.Away g) (a * d) (Submonoid.pow g 1), ?_⟩
  apply Subtype.ext
  funext y
  rw [fractionEvaluation_apply, pow_one]
  change eval y.val (a * d) / eval y.val (b * d) =
    s.val ⟨y.val, hV (hgV y.property)⟩
  have hyd : eval y.val d ≠ 0 := by
    have hy : eval y.val (b * d) ≠ 0 := y.property
    rw [map_mul] at hy
    exact fun hz => hy (mul_eq_zero.mpr (Or.inr hz))
  rw [(hfrac ⟨y.val, hgV y.property⟩).2, map_mul, map_mul,
    mul_div_mul_right _ _ hyd]

private theorem fractionEvaluation_surjective (f : Z.CoordinateRing) :
    Function.Surjective (fractionEvaluation f) := by
  classical
  intro s
  choose g hle hmem t ht using regular_local_lift s
  have hcover : distinguishedOpen f ≤ ⨆ x, distinguishedOpen (g x) :=
    fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  have hspec (x : distinguishedOpen f) : basicOpen (g x) ≤ basicOpen f :=
    spec_le (hle x)
  have hcomp (x y : distinguishedOpen f) :
      ringRes (basicOpen_mul_le_left (g x) (g y)) (t x) =
        ringRes (basicOpen_mul_le_right (g x) (g y)) (t y) := by
    let hl := basicOpen_mul_le_left (g x) (g y)
    let hr := basicOpen_mul_le_right (g x) (g y)
    let hcl := classical_le hl
    let hcr := classical_le hr
    apply fractionEvaluation_injective (g x * g y)
    calc
      fractionEvaluation _ (ringRes hl (t x)) =
          restrict hcl (fractionEvaluation (g x) (t x)) :=
        DFunLike.congr_fun (fractionEvaluation_restrict hl hcl) (t x)
      _ = restrict hcl (restrict (hle x) s) := congrArg (restrict hcl) (ht x)
      _ = restrict hcr (restrict (hle y) s) := by
        apply Subtype.ext
        rfl
      _ = restrict hcr (fractionEvaluation (g y) (t y)) := congrArg (restrict hcr) (ht y).symm
      _ = fractionEvaluation _ (ringRes hr (t y)) :=
        (DFunLike.congr_fun (fractionEvaluation_restrict hr hcr) (t y)).symm
  obtain ⟨a, ha, _⟩ :=
    ring_gluing f g hspec (spec_cover g f hcover) t hcomp
  refine ⟨a, Subtype.ext (funext fun x => ?_)⟩
  have h := DFunLike.congr_fun (fractionEvaluation_restrict (hspec x) (hle x)) a
  change fractionEvaluation (g x) (ringRes (hspec x) a) =
    restrict (hle x) (fractionEvaluation f a) at h
  rw [ha x, ht x] at h
  exact (congrArg (fun r : regularFunctions (distinguishedOpen (g x)) =>
    r.val ⟨x.val, hmem x⟩) h).symm

theorem principal_open_equivalence :
    Specs.SchemeFoundations.ClassicalRegularSheaf.PrincipalOpenEquivalence.{u} := by
  intro k _ _ n Z f
  exact ⟨AlgEquiv.ofBijective (fractionEvaluation f)
    ⟨fractionEvaluation_injective f, fractionEvaluation_surjective f⟩, rfl⟩

theorem global_evaluation_equivalence :
    Specs.SchemeFoundations.ClassicalRegularSheaf.GlobalEvaluationEquivalence.{u} := by
  intro k _ _ n Z
  let A := Z.CoordinateRing
  have hx (x : Z.Points) : x ∈ distinguishedOpen (1 : A) := by
    change eval x 1 ≠ 0
    simp
  refine ⟨AlgEquiv.ofBijective (coordinateEvaluation ⊤) ⟨?_, ?_⟩, rfl⟩
  · intro a b h
    apply eval_ext
    exact fun x => congrArg (fun r : regularFunctions (⊤ : Opens Z.Points) =>
      r.val ⟨x, trivial⟩) h
  · intro s
    obtain ⟨b, hb⟩ := fractionEvaluation_surjective (1 : A) (restrict le_top s)
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (1 : A) b
    rw [map_one, one_pow, mul_one] at ha
    rw [ha, fractionEvaluation_algebraMap] at hb
    refine ⟨a, Subtype.ext (funext fun x => ?_)⟩
    exact congrArg (fun r : regularFunctions (distinguishedOpen (1 : A)) =>
      r.val ⟨x.val, hx x.val⟩) hb

end SchemeFoundations.ClassicalRegularSheaf
