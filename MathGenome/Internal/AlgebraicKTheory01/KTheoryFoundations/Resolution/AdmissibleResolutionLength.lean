import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.AdmissibleResolutions
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.AdmissibleResolutionLength
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.Resolution

variable {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]

local notation "L" => HasAdmissibleResolutionOfLengthLE

private theorem pullbackConflation (A : ExactStructure H)
    {J Y B X T : H} {j : J ⟶ Y} {p : Y ⟶ B} {w : j ≫ p = 0}
    (h : A.IsConflation (ShortComplex.mk j p w))
    {f : X ⟶ B} {t : T ⟶ Y} {u : T ⟶ X} (sq : IsPullback t u p f) :
    ∃ (k : J ⟶ T) (wk : k ≫ u = 0), A.IsConflation (ShortComplex.mk k u wk) := by
  let k := sq.lift j 0 (by simp [w])
  have wk : k ≫ u = 0 := sq.lift_snd ..
  have : Mono j := A.mono_of_admissibleMono (A.admissibleMono_f h)
  have : Mono k := by
    have : Mono (k ≫ t) := by simpa [k]
    exact mono_of_mono k t
  refine ⟨k, wk, A.conflation_of_isKernel (A.admissibleEpi_of_isPullback
    (A.admissibleEpi_g h) sq) (KernelFork.IsLimit.ofι' k wk ?_)⟩
  intro Z g hg
  have hgp : (g ≫ t) ≫ p = 0 := by rw [Category.assoc, sq.w, ← Category.assoc, hg, zero_comp]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (A.fIsKernel h) (g ≫ t) hgp
  exact ⟨l, sq.hom_ext (by simpa [k] using hl) (by simp [wk, hg])⟩

/-- Pulling back the first deflation along the kernel of the second gives both
the kernel of the composite and a conflation between the three kernels. -/
private theorem compositeDeflationKernels (A : ExactStructure H)
    {J Y B K C : H} {j : J ⟶ Y} {p : Y ⟶ B} {i : K ⟶ B} {q : B ⟶ C}
    {wj : j ≫ p = 0} {wi : i ≫ q = 0}
    (hp : A.IsConflation (ShortComplex.mk j p wj))
    (hq : A.IsConflation (ShortComplex.mk i q wi)) :
    ∃ (U : H) (t : U ⟶ Y) (u : U ⟶ K) (k : J ⟶ U)
      (wt : t ≫ (p ≫ q) = 0) (wk : k ≫ u = 0),
      A.IsConflation (ShortComplex.mk t (p ≫ q) wt) ∧
      A.IsConflation (ShortComplex.mk k u wk) := by
  obtain ⟨U, t, u, sq, _⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g hp) i
  obtain ⟨k, wk, hk⟩ := pullbackConflation A hp sq
  have wt : t ≫ (p ≫ q) = 0 := by rw [← Category.assoc, sq.w, Category.assoc, wi, comp_zero]
  have : Mono i := A.mono_of_admissibleMono (A.admissibleMono_f hq)
  have : Mono t := sq.mono_fst_of_mono
  refine ⟨U, t, u, k, wt, wk, A.conflation_of_isKernel
    (A.admissibleEpi_comp (A.admissibleEpi_g hp) (A.admissibleEpi_g hq))
    (KernelFork.IsLimit.ofι' t wt ?_), hk⟩
  intro Z g hg
  have hgq : (g ≫ p) ≫ q = 0 := by simpa only [Category.assoc] using hg
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (A.fIsKernel hq) (g ≫ p) hgq
  exact ⟨sq.lift g l hl.symm, sq.lift_fst ..⟩

theorem lengthZero (A : ExactStructure H) (P : ObjectProperty H) : L A P 0 = P :=
  funext fun M => propext (hasAdmissibleResolutionOfLengthLE_zero_iff A P M)

theorem lengthMonotone (A : ExactStructure H) (P : ObjectProperty H) : Monotone (L A P) := by
  rintro r s hrs M ⟨n, hn, h⟩
  exact ⟨n, hn.trans hrs, h⟩

theorem lengthExhaustive (A : ExactStructure H) (P : ObjectProperty H)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M) (M : H) : ∃ r, L A P r M := by
  obtain ⟨r, h⟩ := hfinite M
  exact ⟨r, r, le_rfl, h⟩

variable (A : ExactStructure H) (P : ObjectProperty H)

private theorem lengthOfMembership {M : H} (r : ℕ) (hM : P M) : L A P r M :=
  ⟨0, Nat.zero_le r, ⟨.nil hM⟩⟩

private theorem lengthOfConflation {S : ShortComplex H} (hS : A.IsConflation S)
    {r : ℕ} (hK : L A P r S.X₁) (hQ : P S.X₂) : L A P (r + 1) S.X₃ := by
  obtain ⟨n, hn, ⟨R⟩⟩ := hK
  exact ⟨n+1, Nat.succ_le_succ hn, ⟨.cons S.f S.g S.zero hS hQ R⟩⟩

variable [HasZeroObject P.FullSubcategory]

private theorem firstResolutionStep (r : ℕ) (M : H) (hM : L A P (r + 1) M) :
    ∃ (K Q : H) (i : K ⟶ Q) (p : Q ⟶ M) (w : i ≫ p = 0),
      A.IsConflation (ShortComplex.mk i p w) ∧ L A P r K ∧ P Q := by
  obtain ⟨R⟩ := (hasAdmissibleResolutionOfLengthLE_iff_nonempty A P (r + 1) M).mp hM
  cases R with
  | cons i p w h hQ tail => exact ⟨_, _, i, p, w, h, ⟨r, le_rfl, ⟨tail⟩⟩, hQ⟩

private theorem existsResolvingDeflation (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M)
    (M : H) : ∃ (Q : H) (p : Q ⟶ M), P Q ∧ A.AdmissibleEpi p := by
  obtain ⟨r, hr⟩ := lengthExhaustive A P hfinite M
  obtain ⟨_, Q, _, p, _, h, _, hQ⟩ := firstResolutionStep A P r M
    (lengthMonotone A P (Nat.le_succ r) M hr)
  exact ⟨Q, p, hQ, A.admissibleEpi_g h⟩

theorem kernelOfDeflationToResolvingObject (hker : IsClosedUnderDeflationKernels A P)
    (r : ℕ) ⦃S : ShortComplex H⦄ (hS : A.IsConflation S)
    (hB : L A P r S.X₂) (hQ : P S.X₃) : L A P r S.X₁ := by
  cases r with
  | zero =>
    rw [lengthZero] at hB ⊢
    exact hker hS hB hQ
  | succ r =>
    obtain ⟨J, Q, j, p, _, hp, hJ, hP⟩ := firstResolutionStep A P r S.X₂ hB
    obtain ⟨U, _, u, k, _, wk, hcomp, hk⟩ := compositeDeflationKernels A hp hS
    have hU : P U := hker hcomp hP hQ
    exact lengthOfConflation A P (S := ShortComplex.mk k u wk) hk hJ hU

private theorem kernelOfResolvingDeflation (hker : IsClosedUnderDeflationKernels A P)
    (r : ℕ) (hext : IsClosedUnderConflationExtensions A (L A P r))
    ⦃S : ShortComplex H⦄ (hS : A.IsConflation S) (hQ : P S.X₂)
    (hC : L A P (r + 1) S.X₃) : L A P r S.X₁ := by
  obtain ⟨J, Q, j, p, _, hp, hJ, hP⟩ := firstResolutionStep A P r S.X₃ hC
  obtain ⟨T, t, u, sq, _⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g hp) S.g
  obtain ⟨kJ, wJ, hJ'⟩ := pullbackConflation A hp sq
  have hT : L A P r T := hext (S := ShortComplex.mk kJ u wJ) hJ' hJ
    (lengthOfMembership A P r hQ)
  obtain ⟨k, wk, hk⟩ := pullbackConflation A hS sq.flip
  exact kernelOfDeflationToResolvingObject A P hker r
    (S := ShortComplex.mk k t wk) hk hT hP

theorem lengthExtensionClosed (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M) (r : ℕ) :
    IsClosedUnderConflationExtensions A (L A P r) := by
  induction r with
  | zero => simpa only [lengthZero] using hext
  | succ r ih =>
    intro S hS hLeft hRight
    obtain ⟨J, Q, j, p, _, hp, hJ, hQ⟩ := firstResolutionStep A P r S.X₃ hRight
    obtain ⟨T, t, u, sq, _⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g hS) p
    obtain ⟨k, wk, hk⟩ := pullbackConflation A hS sq
    obtain ⟨l, wl, hl⟩ := pullbackConflation A hp sq.flip
    obtain ⟨R, f, hR, hdefl⟩ := existsResolvingDeflation A P hfinite T
    obtain ⟨I, i, wi, hi⟩ := hdefl
    -- The cover of the pullback induces a cover of the left term of S.
    obtain ⟨U, _, a, b, _, wb, hu, hb⟩ := compositeDeflationKernels A hi hk
    have hU : P U := hker hu hR hQ
    have hI : L A P r I := kernelOfResolvingDeflation A P hker r ih
      (S := ShortComplex.mk b a wb) hb hU hLeft
    -- The kernel of the resulting cover of the middle term is an extension
    -- by the first syzygy of the right term.
    obtain ⟨V, c, d, e, wc, we, hc, he⟩ := compositeDeflationKernels A hi hl
    have hV : L A P r V := ih (S := ShortComplex.mk e d we) he hI hJ
    exact lengthOfConflation A P (S := ShortComplex.mk c (f ≫ t) wc) hc hV hR

theorem kernelOfDeflationFromResolvingObject (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M)
    (r : ℕ) ⦃S : ShortComplex H⦄ (hS : A.IsConflation S)
    (hQ : P S.X₂) (hC : L A P (r + 1) S.X₃) : L A P r S.X₁ :=
  kernelOfResolvingDeflation A P hker r (lengthExtensionClosed A P hext hker hfinite r)
    hS hQ hC

theorem kernelOfDeflationFromPrecedingLength (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M)
    (r : ℕ) ⦃S : ShortComplex H⦄ (hS : A.IsConflation S)
    (hB : L A P r S.X₂) (hC : L A P (r + 1) S.X₃) : L A P r S.X₁ := by
  cases r with
  | zero =>
    rw [lengthZero] at hB
    exact kernelOfDeflationFromResolvingObject A P hext hker hfinite 0 hS hB hC
  | succ r =>
    obtain ⟨J, Q, j, p, _, hp, hJ, hQ⟩ := firstResolutionStep A P r S.X₂ hB
    obtain ⟨U, t, u, k, wt, wk, ht, hk⟩ := compositeDeflationKernels A hp hS
    have hU : L A P (r + 1) U := kernelOfDeflationFromResolvingObject A P hext hker hfinite
      (r + 1) (S := ShortComplex.mk t (p ≫ S.g) wt) ht hQ hC
    obtain ⟨I, R, i, f, _, hf, hI, hR⟩ := firstResolutionStep A P r U hU
    obtain ⟨V, v, l, m, wv, wm, hv, hm⟩ := compositeDeflationKernels A hf hk
    have hV : L A P r V := lengthExtensionClosed A P hext hker hfinite r
      (S := ShortComplex.mk m l wm) hm hI hJ
    exact lengthOfConflation A P (S := ShortComplex.mk v (f ≫ u) wv) hv hV hR

theorem oneStepResolutionFromPrecedingLength (r : ℕ) (M : H) (hM : L A P (r + 1) M) :
    ∃ (K Q : H) (i : K ⟶ Q) (p : Q ⟶ M) (w : i ≫ p = 0),
      A.IsConflation (ShortComplex.mk i p w) ∧ L A P r K ∧ L A P r Q := by
  obtain ⟨K, Q, i, p, w, h, hK, hQ⟩ := firstResolutionStep A P r M hM
  exact ⟨K, Q, i, p, w, h, hK, lengthOfMembership A P r hQ⟩

section InheritedExactStructure

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

open private zeroToIdentityConflation from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.AdmissibleResolutions

private theorem identityToZeroConflation (A : ExactStructure H) {Z X : H} (hZ : IsZero Z) :
    A.IsConflation (ShortComplex.mk (𝟙 X) (0 : X ⟶ Z) (comp_zero ..)) := by
  refine A.conflation_of_isCokernel (A.admissibleMono_id X) ?_
  exact CokernelCofork.IsColimit.ofEpiOfIsZero _ (inferInstanceAs (Epi (𝟙 X))) hZ

private theorem biproductConflation (A : ExactStructure H) (X Y : H) :
    A.IsConflation (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)) := by
  have h := A.admissibleMono_f
    (zeroToIdentityConflation (X := Y) A (isZero_zero H))
  exact A.conflation_of_isCokernel
    (A.admissibleMono_of_isPushout h (IsPushout.of_has_biproduct X Y).flip)
    (biprod.isCokernelInlCokernelFork X Y)

private theorem pushoutConflation (A : ExactStructure H)
    {X Y C X' T : H} {i : X ⟶ Y} {p : Y ⟶ C} {w : i ≫ p = 0}
    (h : A.IsConflation (ShortComplex.mk i p w))
    {f : X ⟶ X'} {t : Y ⟶ T} {u : X' ⟶ T} (sq : IsPushout i f t u) :
    ∃ (k : T ⟶ C) (wk : u ≫ k = 0), A.IsConflation (ShortComplex.mk u k wk) := by
  let k := sq.desc p 0 (by simp [w])
  have wk : u ≫ k = 0 := sq.inr_desc ..
  have : Epi p := A.epi_of_admissibleEpi (A.admissibleEpi_g h)
  have : Epi k := by
    have : Epi (t ≫ k) := by simpa [k]
    exact epi_of_epi t k
  refine ⟨k, wk, A.conflation_of_isCokernel (A.admissibleMono_of_isPushout
    (A.admissibleMono_f h) sq) (CokernelCofork.IsColimit.ofπ' k wk ?_)⟩
  intro Z g hg
  have hgi : i ≫ (t ≫ g) = 0 := by rw [← Category.assoc, sq.w, Category.assoc, hg, comp_zero]
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (A.gIsCokernel h) (t ≫ g) hgi
  exact ⟨l, sq.hom_ext (by simpa [k] using hl) (by rw [← Category.assoc, wk, zero_comp, hg])⟩

private theorem compositeInflationCokernels (A : ExactStructure H)
    {X B Y J K : H} {i : X ⟶ B} {j : B ⟶ Y} {p : B ⟶ J} {q : Y ⟶ K}
    {wi : i ≫ p = 0} {wj : j ≫ q = 0}
    (hi : A.IsConflation (ShortComplex.mk i p wi))
    (hj : A.IsConflation (ShortComplex.mk j q wj)) :
    ∃ (U : H) (t : Y ⟶ U) (u : J ⟶ U) (k : U ⟶ K)
      (wt : (i ≫ j) ≫ t = 0) (wk : u ≫ k = 0),
      A.IsConflation (ShortComplex.mk (i ≫ j) t wt) ∧
      A.IsConflation (ShortComplex.mk u k wk) := by
  obtain ⟨U, t, u, sq, _⟩ := A.admissibleMono_pushout (A.admissibleMono_f hj) p
  obtain ⟨k, wk, hk⟩ := pushoutConflation A hj sq
  have wt : (i ≫ j) ≫ t = 0 := by rw [Category.assoc, sq.w, ← Category.assoc, wi, zero_comp]
  have : Epi p := A.epi_of_admissibleEpi (A.admissibleEpi_g hi)
  have : Epi t := sq.epi_inl_of_epi
  refine ⟨U, t, u, k, wt, wk, A.conflation_of_isCokernel
    (A.admissibleMono_comp (A.admissibleMono_f hi) (A.admissibleMono_f hj))
    (CokernelCofork.IsColimit.ofπ' t wt ?_), hk⟩
  intro Z g hg
  have hgi : i ≫ (j ≫ g) = 0 := by simpa only [Category.assoc] using hg
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (A.gIsCokernel hi) (j ≫ g) hgi
  exact ⟨sq.desc g l hl.symm, sq.inl_desc ..⟩

private theorem extensionClosedFiniteBiproducts (A : ExactStructure H) (P : ObjectProperty H)
    [P.ContainsZero] (hext : IsClosedUnderConflationExtensions A P) :
    HasFiniteBiproducts P.FullSubcategory := by
  have : ∀ {X Y : P.FullSubcategory}, HasLimit (pair X Y) := by
    intro X Y
    let h := biproductConflation A X.obj Y.obj
    let M : P.FullSubcategory := ⟨X.obj ⊞ Y.obj, hext h X.property Y.property⟩
    let f : M ⟶ X := ObjectProperty.homMk biprod.fst
    let g : M ⟶ Y := ObjectProperty.homMk biprod.snd
    refine HasLimit.mk ⟨BinaryFan.mk f g, BinaryFan.isLimitMk ?_ ?_ ?_ ?_⟩
    · exact fun s => ObjectProperty.homMk (biprod.lift s.fst.hom s.snd.hom)
    · intro s
      apply P.hom_ext
      exact biprod.lift_fst _ _
    · intro s
      apply P.hom_ext
      exact biprod.lift_snd _ _
    · intro s m hfst hsnd
      apply P.hom_ext
      apply biprod.hom_ext
      · exact (congrArg InducedCategory.Hom.hom hfst).trans (biprod.lift_fst _ _).symm
      · exact (congrArg InducedCategory.Hom.hom hsnd).trans (biprod.lift_snd _ _).symm
  have : HasBinaryProducts P.FullSubcategory := hasBinaryProducts_of_hasLimit_pair _
  have : HasFiniteProducts P.FullSubcategory := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

private noncomputable def extensionClosedExactStructure (A : ExactStructure H)
    (P : ObjectProperty H) [HasFiniteBiproducts P.FullSubcategory] [P.ContainsZero]
    (hext : IsClosedUnderConflationExtensions A P) : ExactStructure P.FullSubcategory where
  IsConflation S := A.IsConflation (S.map P.ι)
  isKernel := fun {S} h => ⟨isLimitOfReflects P.ι
    ((isLimitMapConeForkEquiv' P.ι S.zero).symm (A.fIsKernel h))⟩
  isCokernel := fun {S} h => ⟨isColimitOfReflects P.ι
    ((isColimitMapCoconeCoforkEquiv' P.ι S.zero).symm (A.gIsCokernel h))⟩
  conflation_of_iso := fun {S T} e h => A.conflation_of_iso (P.ι.mapShortComplex.mapIso e) h
  admissibleMono_id X := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    exact ⟨⟨Z, hPZ⟩, 0, comp_zero .., identityToZeroConflation A hZ⟩
  admissibleEpi_id X := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    exact ⟨⟨Z, hPZ⟩, 0, zero_comp .., zeroToIdentityConflation A hZ⟩
  admissibleMono_comp := by
    intro X B Y i j hi hj
    obtain ⟨J, p, _, hp⟩ := hi
    obtain ⟨K, q, _, hq⟩ := hj
    obtain ⟨U, t, u, k, wt, wk, ht, hk⟩ := compositeInflationCokernels A hp hq
    have hU : P U := hext (S := ShortComplex.mk u k wk) hk J.property K.property
    exact ⟨⟨U, hU⟩, ObjectProperty.homMk t, P.hom_ext wt, ht⟩
  admissibleEpi_comp := by
    intro Y B C p q hp hq
    obtain ⟨J, j, _, hj⟩ := hp
    obtain ⟨K, i, _, hi⟩ := hq
    obtain ⟨U, t, u, k, wt, wk, ht, hk⟩ := compositeDeflationKernels A hj hi
    have hU : P U := hext (S := ShortComplex.mk k u wk) hk J.property K.property
    exact ⟨⟨U, hU⟩, ObjectProperty.homMk t, P.hom_ext wt, ht⟩
  admissibleMono_pushout := by
    intro X Y X' i hi f
    obtain ⟨C, p, _, hp⟩ := hi
    obtain ⟨T, t, u, sq, _⟩ := A.admissibleMono_pushout (A.admissibleMono_f hp) f.hom
    obtain ⟨k, wk, hk⟩ := pushoutConflation A hp sq
    have hT : P T := hext (S := ShortComplex.mk u k wk) hk X'.property C.property
    refine ⟨⟨T, hT⟩, ObjectProperty.homMk t, ObjectProperty.homMk u,
      IsPushout.of_map_of_faithful P.ι sq, C, ObjectProperty.homMk k, P.hom_ext wk, hk⟩
  admissibleEpi_pullback := by
    intro Y C C' p hp f
    obtain ⟨J, j, _, hj⟩ := hp
    obtain ⟨T, t, u, sq, _⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g hj) f.hom
    obtain ⟨k, wk, hk⟩ := pullbackConflation A hj sq
    have hT : P T := hext (S := ShortComplex.mk k u wk) hk J.property C'.property
    refine ⟨⟨T, hT⟩, ObjectProperty.homMk t, ObjectProperty.homMk u,
      IsPullback.of_map_of_faithful P.ι sq, J, ObjectProperty.homMk k, P.hom_ext wk, hk⟩

private theorem lengthContainsZero (r : ℕ) : (L A P r).ContainsZero :=
  ⟨⟨_, P.ι.map_isZero (isZero_zero P.FullSubcategory),
    lengthOfMembership A P r (0 : P.FullSubcategory).property⟩⟩

/-- Finite biproducts for the full subcategory of objects with bounded resolution length. -/
theorem lengthHasFiniteBiproducts (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M) (r : ℕ) :
    HasFiniteBiproducts (LengthSubcategory A P r) := by
  have := lengthContainsZero A P r
  exact extensionClosedFiniteBiproducts A (L A P r) (lengthExtensionClosed A P hext hker hfinite r)

/-- The length subcategory equipped with its inherited exact structure. -/
noncomputable def lengthExactStructure (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M) (r : ℕ) :
    @ExactStructureData (LengthSubcategory A P r) _ _
      (lengthHasFiniteBiproducts A P hext hker hfinite r) := by
  letI := lengthHasFiniteBiproducts A P hext hker hfinite r
  letI := lengthContainsZero A P r
  exact extensionClosedExactStructure A (L A P r) (lengthExtensionClosed A P hext hker hfinite r)

theorem lengthInheritedExact (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M) (r : ℕ) :
    ∃ b : HasFiniteBiproducts (LengthSubcategory A P r),
      ∃ B : @ExactStructureData (LengthSubcategory A P r) _ _ b,
        ∀ S, B.IsConflation S ↔ IsLengthSubcategoryConflation A P r S :=
  ⟨lengthHasFiniteBiproducts A P hext hker hfinite r,
    lengthExactStructure A P hext hker hfinite r, fun _ => Iff.rfl⟩

/-- The preceding full subcategory is closed under admissible subobjects
in the next one. -/
theorem lengthSubcategory_admissibleSubobjectClosed
    (hext : IsClosedUnderConflationExtensions A P)
    (hker : IsClosedUnderDeflationKernels A P)
    (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M) (r : ℕ)
    {S : ShortComplex (LengthSubcategory A P (r + 1))}
    (hS : IsLengthSubcategoryConflation A P (r + 1) S)
    (hB : L A P r S.X₂.obj) : L A P r S.X₁.obj :=
  kernelOfDeflationFromPrecedingLength A P hext hker hfinite r
    (S := S.map (lengthSubcategoryInclusion A P (r + 1))) hS hB S.X₃.property

variable (hext : IsClosedUnderConflationExtensions A P)
  (hker : IsClosedUnderDeflationKernels A P)
  (hfinite : ∀ M, HasFiniteAdmissibleResolution A P M)

/-- The one-step resolution can be taken inside the larger full subcategory,
with both resolving terms in the preceding full subcategory. -/
theorem lengthSubcategory_hasOneStepResolution (r : ℕ) (M : LengthSubcategory A P (r + 1)) :
    letI := lengthHasFiniteBiproducts A P hext hker hfinite (r + 1)
    HasAdmissibleResolutionOfLengthLE (lengthExactStructure A P hext hker hfinite (r + 1))
      ((L A P r).inverseImage (lengthSubcategoryInclusion A P (r + 1))) 1 M := by
  have := lengthHasFiniteBiproducts A P hext hker hfinite (r + 1)
  obtain ⟨K, Q, i, p, w, h, hK, hQ⟩ := oneStepResolutionFromPrecedingLength A P r M.obj M.property
  let K' : LengthSubcategory A P (r + 1) := ⟨K, lengthMonotone A P (Nat.le_succ r) K hK⟩
  let Q' : LengthSubcategory A P (r + 1) := ⟨Q, lengthMonotone A P (Nat.le_succ r) Q hQ⟩
  let i' : K' ⟶ Q' := ObjectProperty.homMk i
  let p' : Q' ⟶ M := ObjectProperty.homMk p
  have w' : i' ≫ p' = 0 := ObjectProperty.hom_ext _ w
  exact ⟨1, le_rfl, ⟨.cons i' p' w' h hQ (.nil hK)⟩⟩

end InheritedExactStructure

end KTheoryFoundations.Resolution
