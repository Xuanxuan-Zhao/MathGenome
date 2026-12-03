import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteLengthKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationUniversalProperty
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Ext

open CategoryTheory CategoryTheory.Limits Category ZeroObject

universe w v u

namespace KTheoryFoundations.FiniteLength

open ExactKZeroPresentation

noncomputable section

variable {E : Type u} [Category.{v} E] [Abelian E]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Transfer a short complex across an isomorphism on its middle term. -/
private def changeMiddle (S : ShortComplex E) {Y : E} (e : S.X₂ ≅ Y) :
    ShortComplex E :=
  ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)

private theorem changeMiddle_exact (S : ShortComplex E) (hS : S.ShortExact)
    {Y : E} (e : S.X₂ ≅ Y) : (changeMiddle S e).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := S) (S₂ := changeMiddle S e) (Iso.refl _) e (Iso.refl _)
      (by simp [changeMiddle]) (by simp [changeMiddle])) hS

/-- Transport the top term of a composition series along an isomorphism. -/
def Series.ofIso {X Y : E} (s : Series X) (e : X ≅ Y) : Series Y :=
  match s with
  | .zero h => .zero (h.of_iso e.symm)
  | .snoc S hS h t => .snoc (changeMiddle S e) (changeMiddle_exact S hS e) h t

variable [EssentiallySmall.{w} E]

@[simp] theorem Series.factors_ofIso {X Y : E} (s : Series X) (e : X ≅ Y) :
    (s.ofIso e).factors.{w} = s.factors.{w} := by
  cases s <;> rfl

private theorem simpleClass_iso {X Y : E} {hX : Simple X} {hY : Simple Y} (e : X ≅ Y) :
    simpleClass.{w} X hX = simpleClass Y hY :=
  Subtype.ext (objectClass_eq_iff.mpr ⟨e⟩)

/-- Pulling back the kernel of the quotient map exhibits the inverse image
as the kernel of the composite quotient map. -/
private def pullbackQuotient {P Y : E} (S : ShortComplex E)
    {a : P ⟶ S.X₁} {b : P ⟶ Y} {g : Y ⟶ S.X₂} (sq : IsPullback a b S.f g) :
    ShortComplex E :=
  ShortComplex.mk b (g ≫ S.g) (by rw [← assoc, ← sq.w, assoc, S.zero, comp_zero])

omit [EssentiallySmall.{w} E] in
private theorem pullbackQuotient_exact {P Y : E} {S : ShortComplex E} (hS : S.ShortExact)
    {a : P ⟶ S.X₁} {b : P ⟶ Y} {g : Y ⟶ S.X₂} (sq : IsPullback a b S.f g)
    (hepi : Epi (g ≫ S.g)) : (pullbackQuotient S sq).ShortExact := by
  let := hS.mono_f
  let hb : Mono b := ⟨fun {W} l r h => sq.hom_ext
    ((cancel_mono S.f).mp (by simp only [assoc, sq.w, reassoc_of% h])) h⟩
  let R := pullbackQuotient S sq
  have hk : IsLimit (KernelFork.ofι R.f R.zero) := by
    have : Mono R.f := hb
    apply KernelFork.IsLimit.ofι'
    intro W k hk
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (k ≫ g) (by
      exact (assoc k g S.g).trans (show k ≫ g ≫ S.g = 0 from hk))
    exact ⟨sq.lift l k hl, sq.lift_snd l k hl⟩
  exact ShortComplex.ShortExact.mk' (R.exact_of_f_is_kernel hk) hb
    hepi

private theorem splice {Z : E} (t : Series Z) :
    ∀ {X Y : E} (f : X ⟶ Y) (g : Y ⟶ Z) (hz : f ≫ g = 0),
      (ShortComplex.mk f g hz).ShortExact → ∀ s : Series X,
        ∃ r : Series Y, r.factors.{w} = s.factors.{w} + t.factors.{w} := by
  induction t with
  | zero h =>
    intro X Y f g hz hS s
    have : IsIso f := (hS.isIso_f_iff).mpr h
    exact ⟨s.ofIso (asIso f), by simp [Series.factors]⟩
  | snoc T hT hSimple t ih =>
    intro X Y f g hz hS s
    let S := ShortComplex.mk f g hz
    let P := S.pull T.f
    have hP : P.ShortExact := hS.pull T.f
    obtain ⟨r, hr⟩ := ih P.f P.g P.zero hP s
    have sq := IsPullback.of_hasPullback T.f g
    have : Epi g := hS.epi_g
    let := hT.epi_g
    let R := pullbackQuotient T sq
    have hR : R.ShortExact := pullbackQuotient_exact hT sq inferInstance
    refine ⟨.snoc R hR hSimple r, ?_⟩
    change simpleClass T.X₃ hSimple ::ₘ r.factors =
      s.factors + (simpleClass T.X₃ hSimple ::ₘ t.factors)
    rw [hr, Multiset.add_cons]

/-- Composition series splice across short exact sequences. -/
theorem factors_additive {S : ShortComplex E} (hS : S.ShortExact)
    (s : Series S.X₁) (t : Series S.X₃) :
    ∃ r : Series S.X₂, r.factors.{w} = s.factors.{w} + t.factors.{w} :=
  splice t S.f S.g S.zero hS s

omit [EssentiallySmall.{w} E] in
/-- A short exact sequence with simple quotient has nonzero middle term. -/
private theorem nonzero_middle {S : ShortComplex E} (hS : S.ShortExact)
    (h : Simple S.X₃) : ¬ IsZero S.X₂ := by
  intro hz
  have := hS.epi_g
  exact h.not_isZero _ (IsZero.of_epi_eq_zero S.g (hz.eq_of_src _ _))

omit [EssentiallySmall.{w} E] in
/-- If one kernel is contained in the other, the induced epimorphism between
the two simple quotients is an isomorphism, so the kernels also agree. -/
private theorem matchedTails {U V X A B : E}
    {i : U ⟶ X} {j : V ⟶ X} {p : X ⟶ A} {q : X ⟶ B}
    {hi : i ≫ p = 0} {hj : j ≫ q = 0}
    (hS : (ShortComplex.mk i p hi).ShortExact)
    (hT : (ShortComplex.mk j q hj).ShortExact)
    (hA : Simple A) (hB : Simple B) (hz : i ≫ q = 0) :
    Nonempty (U ≅ V) ∧ Nonempty (A ≅ B) := by
  obtain ⟨l₀, hl⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel q hz
  let l : A ⟶ B := l₀
  change p ≫ l = q at hl
  have : Epi q := hT.epi_g
  have : Epi l := epi_of_epi_fac hl
  have : IsIso l := isIso_of_epi_of_nonzero
    (fun hz => hB.not_isZero _ (IsZero.of_epi_eq_zero l hz))
  let e := asIso l
  have hk := IsKernel.ofCompIso q p e hl hT.fIsKernel
  exact ⟨⟨IsLimit.conePointUniqueUpToIso hS.fIsKernel hk⟩, ⟨e⟩⟩

private theorem independentAt (hfinite : ∀ X : E, HasFiniteLength X) (n : ℕ) :
    ∀ {X Y : E} (s : Series X), s.factors.{w}.card = n →
      ∀ (t : Series Y), (X ≅ Y) → s.factors.{w} = t.factors.{w} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y s hn t e
    cases s with
    | zero hz =>
      cases t with
      | zero => rfl
      | snoc T hT hB t => exact (nonzero_middle hT hB (hz.of_iso e.symm)).elim
    | snoc S hS hA s =>
      cases t with
      | zero hz => exact (nonzero_middle hS hA (hz.of_iso e)).elim
      | snoc T hT hB t =>
        let T' := changeMiddle T e.symm
        have hT' : T'.ShortExact := changeMiddle_exact T hT e.symm
        have hs : s.factors.{w}.card < n := by
          rw [← hn, Series.factors, Multiset.card_cons]
          omega
        change simpleClass S.X₃ hA ::ₘ s.factors =
          simpleClass T.X₃ hB ::ₘ t.factors
        by_cases h₁ : S.f ≫ T'.g = 0
        · obtain ⟨⟨e₁⟩, ⟨e₃⟩⟩ :=
            matchedTails (hi := S.zero) (hj := T'.zero) hS hT' hA hB h₁
          rw [ih _ hs s rfl t e₁, (simpleClass_iso (hX := hA) (hY := hB) e₃)]
        by_cases h₂ : T'.f ≫ S.g = 0
        · obtain ⟨⟨e₁⟩, ⟨e₃⟩⟩ :=
            matchedTails (hi := T'.zero) (hj := S.zero) hT' hS hB hA h₂
          rw [ih _ hs s rfl t e₁.symm, (simpleClass_iso (hX := hA) (hY := hB) e₃.symm)]
        -- The distinct maximal subobjects meet in this pullback.
        have sq := IsPullback.of_hasPullback S.f T'.f
        have : Simple T'.X₃ := hB
        have hEpiLeft : Epi (S.f ≫ T'.g) := epi_of_nonzero_to_simple h₁
        have hEpiRight : Epi (T'.f ≫ S.g) := epi_of_nonzero_to_simple h₂
        let L := pullbackQuotient T' sq.flip
        let R := pullbackQuotient S sq
        obtain ⟨b⟩ := hfinite (pullback S.f T'.f)
        let s' : Series S.X₁ := .snoc L (pullbackQuotient_exact hT' sq.flip hEpiLeft) hB b
        let t' : Series T.X₁ := .snoc R (pullbackQuotient_exact hS sq hEpiRight) hA b
        have hLeft : s.factors.{w} = s'.factors.{w} :=
          ih _ hs s rfl s' (Iso.refl _)
        have ht' : t'.factors.{w}.card < n := by
          rw [hLeft] at hs
          change (simpleClass T.X₃ hB ::ₘ b.factors.{w}).card < n at hs
          change (simpleClass S.X₃ hA ::ₘ b.factors.{w}).card < n
          simpa only [Multiset.card_cons] using hs
        have hRight : t'.factors.{w} = t.factors.{w} :=
          ih _ ht' t' rfl t (Iso.refl _)
        rw [hLeft, ← hRight]
        exact Multiset.cons_swap _ _ _

/-- Jordan–Hölder independence for finite-length abelian categories. -/
theorem factors_independent (hfinite : ∀ X : E, HasFiniteLength X)
    {X Y : E} (e : X ≅ Y) (s : Series X) (t : Series Y) :
    s.factors.{w} = t.factors.{w} :=
  independentAt hfinite _ s rfl t e

omit [EssentiallySmall.{w} E] in
private theorem zero_id_shortExact {X Y : E} (hz : IsZero X) :
    (ShortComplex.mk (0 : X ⟶ Y) (𝟙 Y) (by simp)).ShortExact := by
  let S := ShortComplex.mk (0 : X ⟶ Y) (𝟙 Y) (by simp)
  have hmono : Mono S.f := ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
  have hg : Mono S.g := by dsimp [S]; infer_instance
  have he : Epi S.g := by dsimp [S]; infer_instance
  exact ShortComplex.ShortExact.mk' ((S.exact_iff_mono rfl).mpr hg) hmono he

/-- The one-step composition series of a simple object. -/
def Series.singleton (X : E) (hX : Simple X) : Series X :=
  .snoc (ShortComplex.mk (0 : (0 : E) ⟶ X) (𝟙 X) (by simp))
    (zero_id_shortExact (isZero_zero E)) hX (.zero (isZero_zero E))

@[simp] theorem Series.multiplicities_singleton (X : E) (hX : Simple X) :
    (Series.singleton X hX).multiplicities.{w} = Finsupp.single (simpleClass X hX) 1 := by
  simp [Series.singleton, Series.multiplicities, Series.factors]

/-- The Grothendieck group of a finite-length abelian category is freely
generated by the classes of its simple objects. -/
theorem exists_addEquiv_multiplicities (A : ExactStructure E)
    (hA : ∀ S : ShortComplex E, A.IsConflation S ↔ S.ShortExact)
    (hfinite : ∀ X : E, HasFiniteLength X) :
    ∃ e : ExactKZero.{w} A ≃+ (SimpleClasses.{w} E →₀ ℤ),
      (∀ (X : E) (s : Series X), e (ExactKZero.ofObj.{w} A X) = s.multiplicities) ∧
      (∀ (X : E) (h : Simple X),
        e.symm (Finsupp.single (simpleClass X h) 1) = ExactKZero.ofObj.{w} A X) := by
  let chosen (X : E) : Series X := (hfinite X).some
  let μ (X : E) : SimpleClasses.{w} E →₀ ℤ := (chosen X).multiplicities
  have hμ (X : E) (s : Series X) : μ X = s.multiplicities := by
    unfold μ Series.multiplicities
    rw [factors_independent hfinite (Iso.refl X) (chosen X) s]
  have μ_iso {X Y : E} (e : X ≅ Y) : μ X = μ Y := by
    unfold μ Series.multiplicities
    rw [factors_independent hfinite e (chosen X) (chosen Y)]
  have μ_add {S : ShortComplex E} (hS : A.IsConflation S) :
      μ S.X₂ = μ S.X₁ + μ S.X₃ := by
    obtain ⟨r, hr⟩ := factors_additive ((hA S).mp hS) (chosen S.X₁) (chosen S.X₃)
    rw [hμ S.X₂ r]
    simp only [μ, Series.multiplicities, hr, Multiset.map_add, Multiset.sum_add]
  obtain ⟨φ, hφ, _⟩ := ExactKZero.existsUnique_lift A μ (fun {_ _} e => μ_iso e) (fun {_} hS => μ_add hS)
  have φ_series (X : E) (s : Series X) : φ (ExactKZero.ofObj A X) = s.multiplicities :=
    (hφ X).trans (hμ X s)
  have φ_simple (X : E) (hX : Simple X) :
      φ (ExactKZero.ofObj A X) = Finsupp.single (simpleClass X hX) 1 := by
    simpa using φ_series X (Series.singleton X hX)
  let rep (c : SimpleClasses.{w} E) : E := c.property.choose
  have hrep (c : SimpleClasses.{w} E) : Simple (rep c) ∧ objectClass (rep c) = c.val :=
    c.property.choose_spec
  have rep_class (c : SimpleClasses.{w} E) : simpleClass (rep c) (hrep c).1 = c :=
    Subtype.ext (hrep c).2
  let ψ : (SimpleClasses.{w} E →₀ ℤ) →+ ExactKZero.{w} A :=
    Finsupp.liftAddHom fun c => zmultiplesHom _ (ExactKZero.ofObj A (rep c))
  have ψ_basis (c : SimpleClasses.{w} E) :
      ψ (Finsupp.single c 1) = ExactKZero.ofObj A (rep c) := by
    simp only [ψ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  have ψ_simple (X : E) (hX : Simple X) :
      ψ (Finsupp.single (simpleClass X hX) 1) = ExactKZero.ofObj A X := by
    rw [ψ_basis]
    obtain ⟨e⟩ := objectClass_eq_iff.mp (hrep (simpleClass X hX)).2
    exact ExactKZero.ofObj_iso A e
  have ψ_series (X : E) (s : Series X) : ψ s.multiplicities = ExactKZero.ofObj A X := by
    induction s with
    | @zero Y hz =>
      have h0 := ExactKZero.ofObj_conflation A
        ((hA _).mpr (zero_id_shortExact (Y := Y) hz))
      change ExactKZero.ofObj A Y = ExactKZero.ofObj A Y + ExactKZero.ofObj A Y at h0
      have hz' := add_left_cancel ((add_zero _).trans h0)
      simpa [Series.multiplicities, Series.factors] using hz'
    | snoc S hS hSimple s ih =>
      simp only [Series.multiplicities, Series.factors, Multiset.map_cons, Multiset.sum_cons,
        map_add, ψ_simple]
      rw [← Series.multiplicities, ih, ExactKZero.ofObj_conflation A ((hA _).mpr hS), add_comm]
  have left : ψ.comp φ = AddMonoidHom.id _ := by
    apply ExactKZero.hom_ext A
    intro X
    exact congrArg ψ (φ_series X (chosen X)) |>.trans (ψ_series X (chosen X))
  have right : φ.comp ψ = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext
    intro c i
    have hSingle : Finsupp.single c i = i • Finsupp.single c (1 : ℤ) := by
      classical
      ext b
      change Finsupp.single c i b = i • Finsupp.single c (1 : ℤ) b
      by_cases h : c = b <;> simp [h]
    rw [hSingle, map_zsmul, map_zsmul]
    congr 1
    change φ (ψ (Finsupp.single c 1)) = Finsupp.single c 1
    rw [ψ_basis, φ_simple (rep c) (hrep c).1, rep_class c]
  let e : ExactKZero.{w} A ≃+ (SimpleClasses.{w} E →₀ ℤ) :=
    { toFun := φ
      invFun := ψ
      left_inv := DFunLike.congr_fun left
      right_inv := DFunLike.congr_fun right
      map_add' := φ.map_add }
  exact ⟨e, φ_series, ψ_simple⟩

end
end KTheoryFoundations.FiniteLength
