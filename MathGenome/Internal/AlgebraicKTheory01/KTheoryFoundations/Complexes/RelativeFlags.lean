import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StandardExactStructures
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

noncomputable section

open CategoryTheory CategoryTheory.Limits
open KTheoryFoundations.Waldhausen.SConstructionSpec
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.RelativeFlags

abbrev Relative := @Specs.RelativeFlags.Relative

abbrev Quotient := @Specs.RelativeFlags.Quotient
abbrev quotient := @Specs.RelativeFlags.quotient
abbrev evaluate := @Specs.RelativeFlags.evaluate

section Diagrams

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (A : ExactStructure C)

/-- The cokernel of an inflation is unchanged by pushing out the inflation. -/
private theorem pushout_conflation {X Y : C} {S : ShortComplex C}
    (hS : A.IsConflation S) {a : S.X₁ ⟶ X} {b : S.X₂ ⟶ Y} {i : X ⟶ Y}
    (sq : IsPushout S.f a b i) {p : Y ⟶ S.X₃} (hp : b ≫ p = S.g) (w : i ≫ p = 0) :
    A.IsConflation (ShortComplex.mk i p w) := by
  apply A.conflation_of_isCokernel (A.admissibleMono_of_isPushout (A.admissibleMono_f hS) sq)
  refine CokernelCofork.IsColimit.ofπ _ _ ?_ ?_ ?_
  · intro T t ht
    exact (CokernelCofork.IsColimit.desc' (A.gIsCokernel hS) (b ≫ t)
      (by rw [← Category.assoc, sq.w, Category.assoc, ht, comp_zero])).1
  · intro T t ht
    apply sq.hom_ext
    · rw [← Category.assoc, hp]
      exact (CokernelCofork.IsColimit.desc' (A.gIsCokernel hS) (b ≫ t) _).2
    · rw [← Category.assoc, w, zero_comp, ht]
  · intro T t ht l hl
    have := A.epi_of_admissibleEpi (A.admissibleEpi_g hS)
    apply (cancel_epi S.g).1
    exact (congrArg (fun k => k ≫ l) hp.symm).trans (by
      rw [Category.assoc, hl]
      exact ((CokernelCofork.IsColimit.desc' (A.gIsCokernel hS) (b ≫ t) _).2).symm)

/-- The kernel of a deflation is unchanged by pulling back the deflation. -/
private theorem pullback_conflation {X Y : C} {S : ShortComplex C}
    (hS : A.IsConflation S) {a : X ⟶ S.X₂} {b : Y ⟶ S.X₃} {p : X ⟶ Y}
    (sq : IsPullback a p S.g b) {i : S.X₁ ⟶ X} (hi : i ≫ a = S.f) (w : i ≫ p = 0) :
    A.IsConflation (ShortComplex.mk i p w) := by
  apply A.conflation_of_isKernel (A.admissibleEpi_of_isPullback (A.admissibleEpi_g hS) sq)
  refine KernelFork.IsLimit.ofι _ _ ?_ ?_ ?_
  · intro T t ht
    exact (KernelFork.IsLimit.lift' (A.fIsKernel hS) (t ≫ a)
      (by rw [Category.assoc, sq.w, ← Category.assoc, ht, zero_comp])).1
  · intro T t ht
    apply sq.hom_ext
    · rw [Category.assoc, hi]
      exact (KernelFork.IsLimit.lift' (A.fIsKernel hS) (t ≫ a) _).2
    · rw [Category.assoc, w, comp_zero, ht]
  · intro T t ht l hl
    have := A.mono_of_admissibleMono (A.admissibleMono_f hS)
    apply (cancel_mono S.f).1
    exact (congrArg (fun k => l ≫ k) hi.symm).trans (by
      rw [← Category.assoc, hl]
      exact ((KernelFork.IsLimit.lift' (A.fIsKernel hS) (t ≫ a) _).2).symm)

/-- If two conflations have a common kernel, the square on their deflations
is a pullback. The pushout of the two inflations provides a split extension
in which the universal lift can be constructed. -/
private theorem pullback_of_common_kernel {K B D C₁ C₂ : C}
    {i : K ⟶ B} {p : B ⟶ C₁} {j : K ⟶ D} {q : D ⟶ C₂}
    {b : B ⟶ D} {c : C₁ ⟶ C₂} {w₁ : i ≫ p = 0} {w₂ : j ≫ q = 0}
    (h₁ : A.IsConflation (ShortComplex.mk i p w₁))
    (h₂ : A.IsConflation (ShortComplex.mk j q w₂))
    (hb : i ≫ b = j) (hc : b ≫ q = p ≫ c) : IsPullback b p q c := by
  obtain ⟨P, l, r, sq, _⟩ := A.admissibleMono_pushout (A.admissibleMono_f h₁) j
  let t := sq.desc b (𝟙 D) (by simpa using hb)
  have lt : l ≫ t = b := sq.inl_desc ..
  have rt : r ≫ t = 𝟙 D := sq.inr_desc ..
  let s := sq.desc p 0 (by simp [w₁])
  have ls : l ≫ s = p := sq.inl_desc ..
  have rs : r ≫ s = 0 := sq.inr_desc ..
  let k := sq.desc 0 q (by simp [w₂])
  have lk : l ≫ k = 0 := sq.inl_desc ..
  have rk : r ≫ k = q := sq.inr_desc ..
  have hs := pushout_conflation A h₁ sq ls rs
  have hk := pushout_conflation A h₂ sq.flip rk lk
  let u := (CokernelCofork.IsColimit.desc' (A.gIsCokernel hs) (𝟙 P - t ≫ r)
    (by change r ≫ (𝟙 P - t ≫ r) = 0
        simp [Preadditive.comp_sub, ← Category.assoc, rt])).1
  have su : s ≫ u = 𝟙 P - t ≫ r :=
    (CokernelCofork.IsColimit.desc' (A.gIsCokernel hs) _ _).2
  have := A.epi_of_admissibleEpi (A.admissibleEpi_g hs)
  change Epi s at *
  have us : u ≫ s = 𝟙 C₁ := by
    apply (cancel_epi s).1
    rw [← Category.assoc, su, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, rs, comp_zero, sub_zero, Category.comp_id]
  have ut : u ≫ t = 0 := by
    apply (cancel_epi s).1
    rw [← Category.assoc, su, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, rt, Category.comp_id, sub_self, comp_zero]
  have uk : u ≫ k = -c := by
    apply (cancel_epi s).1
    rw [← Category.assoc, su, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, rk, Preadditive.comp_neg]
    have e : k = t ≫ q - s ≫ c := by
      apply sq.hom_ext
      · simp [Preadditive.comp_sub, reassoc_of% lt, reassoc_of% ls, lk, hc]
      · simp [Preadditive.comp_sub, reassoc_of% rt, reassoc_of% rs, rk]
    rw [e, sub_sub_cancel_left]
  have := A.mono_of_admissibleMono (A.admissibleMono_f hk)
  change Mono l at *
  refine IsPullback.mk' hc ?_ ?_
  · intro T x y hxb hxp
    apply (cancel_mono l).1
    have e (z : T ⟶ B) : z ≫ l = (z ≫ b) ≫ r + (z ≫ p) ≫ u := by
      have e : l = b ≫ r + p ≫ u := by
        calc
          l = l ≫ (t ≫ r + s ≫ u) := by rw [su, add_sub_cancel, Category.comp_id]
          _ = b ≫ r + p ≫ u := by simp [Preadditive.comp_add, ← Category.assoc, lt, ls]
      simpa only [Preadditive.comp_add, Category.assoc] using congrArg (z ≫ ·) e
    rw [e x, e y, hxb, hxp]
  · intro T x y hxy
    have e : (x ≫ r + y ≫ u) ≫ k = 0 := by
      simp [Preadditive.add_comp, Category.assoc, rk, uk, Preadditive.comp_neg, hxy]
    let lift := KernelFork.IsLimit.lift' (A.fIsKernel hk) _ e
    have hl : lift.1 ≫ l = x ≫ r + y ≫ u := lift.2
    refine ⟨lift.1, ?_, ?_⟩
    · rw [← lt, ← Category.assoc, hl, Preadditive.add_comp, Category.assoc,
        Category.assoc, rt, ut, Category.comp_id, comp_zero, add_zero]
    · calc
        lift.1 ≫ p = (lift.1 ≫ l) ≫ s := by simp only [Category.assoc, ls]
        _ = y := by simp [hl, Preadditive.add_comp, Category.assoc, rs, us]

/-- Quotients of two composable inflations give the third quotient conflation. -/
private theorem quotient_of_comp {X Y Z Q R T : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p : Y ⟶ Q} {q : Z ⟶ R} {r : Z ⟶ T} {i : Q ⟶ R} {j : R ⟶ T}
    (wf : f ≫ p = 0) (wfg : (f ≫ g) ≫ q = 0) (wg : g ≫ r = 0)
    (hf : A.IsConflation (ShortComplex.mk f p wf))
    (hfg : A.IsConflation (ShortComplex.mk (f ≫ g) q wfg))
    (hg : A.IsConflation (ShortComplex.mk g r wg))
    (hi : g ≫ q = p ≫ i) (hj : q ≫ j = r) :
    ∃ w : i ≫ j = 0, A.IsConflation (ShortComplex.mk i j w) := by
  have : Epi p := A.epi_of_admissibleEpi (A.admissibleEpi_g hf)
  have : Epi q := A.epi_of_admissibleEpi (A.admissibleEpi_g hfg)
  have w : i ≫ j = 0 := by
    apply (cancel_epi p).1
    rw [← Category.assoc, ← hi, Category.assoc, hj, wg, comp_zero]
  refine ⟨w, pushout_conflation A hg (IsPushout.mk' hi ?_ ?_) hj w⟩
  · intro W x y h₁ _
    exact (cancel_epi q).1 h₁
  · intro W x y hxy
    have e : (f ≫ g) ≫ x = 0 := by rw [Category.assoc, hxy, ← Category.assoc, wf, zero_comp]
    let d := CokernelCofork.IsColimit.desc' (A.gIsCokernel hfg) x e
    have hd : q ≫ d.1 = x := d.2
    refine ⟨d.1, hd, (cancel_epi p).1 ?_⟩
    rw [← Category.assoc, ← hi, Category.assoc, hd, hxy]

/-- The middle row of a commutative three-by-three diagram with conflation
columns and conflation outer rows is a conflation. This uses the pushout and
pullback argument of Bühler, *Exact Categories*, Corollary 3.6(ii). -/
private theorem extension_conflation {L M N : ShortComplex C} {a : L ⟶ M} {b : M ⟶ N}
    {w₁ : a.τ₁ ≫ b.τ₁ = 0} {w₂ : a.τ₂ ≫ b.τ₂ = 0} {w₃ : a.τ₃ ≫ b.τ₃ = 0}
    (hL : A.IsConflation L) (hN : A.IsConflation N)
    (h₁ : A.IsConflation (ShortComplex.mk _ _ w₁))
    (h₂ : A.IsConflation (ShortComplex.mk _ _ w₂))
    (h₃ : A.IsConflation (ShortComplex.mk _ _ w₃)) :
    A.IsConflation M := by
  obtain ⟨D, j, wj, hj⟩ := A.admissibleMono_comp
    (A.admissibleMono_f hL) (A.admissibleMono_f h₂)
  have : Epi L.g := A.epi_of_admissibleEpi (A.admissibleEpi_g hL)
  have : Epi j := A.epi_of_admissibleEpi (A.admissibleEpi_g hj)
  let k' := CokernelCofork.IsColimit.desc' (A.gIsCokernel hL) (a.τ₂ ≫ j)
    (by simpa only [Category.assoc] using wj)
  let k := k'.1
  have hk : L.g ≫ k = a.τ₂ ≫ j := k'.2
  have sq : IsPushout a.τ₂ L.g j k := by
    refine IsPushout.mk' hk.symm ?_ ?_
    · intro T x y h _
      exact (cancel_epi j).1 h
    · intro T x y h
      have e : (L.f ≫ a.τ₂) ≫ x = 0 := by
        rw [Category.assoc, h, ← Category.assoc, L.zero, zero_comp]
      let d := CokernelCofork.IsColimit.desc' (A.gIsCokernel hj) x e
      have hd : j ≫ d.1 = x := d.2
      refine ⟨d.1, hd, (cancel_epi L.g).1 ?_⟩
      rw [← Category.assoc, hk, Category.assoc, hd, h]
  let p := sq.desc b.τ₂ 0 (by simp [w₂])
  have jp : j ≫ p = b.τ₂ := sq.inl_desc ..
  have kp : k ≫ p = 0 := sq.inr_desc ..
  have hD := pushout_conflation A h₂ sq jp kp
  let d := sq.desc M.g a.τ₃ a.comm₂₃
  have jd : j ≫ d = M.g := sq.inl_desc ..
  have kd : k ≫ d = a.τ₃ := sq.inr_desc ..
  have db : d ≫ b.τ₃ = p ≫ N.g := by
    apply (cancel_epi j).1
    simpa only [← Category.assoc, jd, jp] using b.comm₂₃.symm
  have pb := (pullback_of_common_kernel A hD h₃ kd db).flip
  let t := pb.lift N.f 0 (by simp [N.zero])
  have tp : t ≫ p = N.f := pb.lift_fst ..
  have td : t ≫ d = 0 := pb.lift_snd ..
  have ht := pullback_conflation A hN pb tp td
  have ft : M.f ≫ j = b.τ₁ ≫ t := by
    apply pb.hom_ext
    · simpa only [Category.assoc, jp, tp] using b.comm₁₂.symm
    · simp [Category.assoc, jd, td, M.zero]
  have fj : a.τ₁ ≫ M.f = L.f ≫ a.τ₂ := a.comm₁₂
  have pb' := pullback_of_common_kernel A h₁ hj fj ft
  have hd : A.AdmissibleEpi d := A.admissibleEpi_g ht
  have hg : A.AdmissibleEpi M.g := jd ▸ A.admissibleEpi_comp
    (A.admissibleEpi_g hj) hd
  have : Mono t := A.mono_of_admissibleMono (A.admissibleMono_f ht)
  apply A.conflation_of_isKernel hg
  let liftD {T : C} (z : T ⟶ M.X₂) (hz : z ≫ M.g = 0) :
      { t' : T ⟶ N.X₁ // t' ≫ t = z ≫ j } :=
    KernelFork.IsLimit.lift' (A.fIsKernel ht) (z ≫ j) (by
      simpa only [Category.assoc, jd] using hz)
  refine KernelFork.IsLimit.ofι _ _ (fun z hz => pb'.lift z (liftD z hz).1 (liftD z hz).2.symm)
    (fun _ _ => pb'.lift_fst ..) ?_
  intro T z hz l hl
  apply pb'.hom_ext
  · rw [pb'.lift_fst]
    exact hl
  · apply (cancel_mono t).1
    rw [Category.assoc, ← ft, ← Category.assoc, hl, pb'.lift_snd]
    exact (liftD z hz).2.symm

/-- A conflation between zero objects has zero middle object. -/
private theorem isZero_middle {S : ShortComplex C} (hS : A.IsConflation S)
    (hl : IsZero S.X₁) (hr : IsZero S.X₃) : IsZero S.X₂ := by
  have hg : S.g = 0 := hr.eq_of_tgt _ _
  let f := KernelFork.ofι S.f S.zero
  have : IsIso f.ι := KernelFork.IsLimit.isIso_ι f (A.fIsKernel hS) hg
  exact hl.of_iso (asIso f.ι).symm

/-- Kernels of two composable deflations give the third kernel conflation. -/
private theorem kernel_of_comp {X Y Z K L M : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {i : K ⟶ X} {j : L ⟶ X} {k : M ⟶ Y}
    {p : K ⟶ L} {q : L ⟶ M}
    (wf : i ≫ f = 0) (wfg : j ≫ (f ≫ g) = 0) (wg : k ≫ g = 0)
    (hf : A.IsConflation (ShortComplex.mk i f wf))
    (hfg : A.IsConflation (ShortComplex.mk j (f ≫ g) wfg))
    (hg : A.IsConflation (ShortComplex.mk k g wg))
    (hp : p ≫ j = i) (hq : j ≫ f = q ≫ k) :
    ∃ w : p ≫ q = 0, A.IsConflation (ShortComplex.mk p q w) := by
  have : Mono k := A.mono_of_admissibleMono (A.admissibleMono_f hg)
  have : Mono j := A.mono_of_admissibleMono (A.admissibleMono_f hfg)
  have w : p ≫ q = 0 := by
    apply (cancel_mono k).1
    rw [Category.assoc, ← hq, ← Category.assoc, hp, wf, zero_comp]
  refine ⟨w, pullback_conflation A hf (IsPullback.mk' hq ?_ ?_) hp w⟩
  · intro T x y h₁ _
    exact (cancel_mono j).1 h₁
  · intro T x y hxy
    have e : x ≫ (f ≫ g) = 0 := by rw [← Category.assoc, hxy, Category.assoc, wg, comp_zero]
    let d := KernelFork.IsLimit.lift' (A.fIsKernel hfg) x e
    have hd : d.1 ≫ j = x := d.2
    refine ⟨d.1, hd, (cancel_mono k).1 ?_⟩
    rw [Category.assoc, ← hq, ← Category.assoc, hd, hxy]

end Diagrams



local instance diagramBiproducts {C J : Type*} [Category* C] [Category* J]
    [Preadditive C] [HasFiniteBiproducts C] : HasFiniteBiproducts (J ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

section Pointwise

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable {J : Type*} [Category* J] (A : ExactStructure C)


private def diagramConflation (S : ShortComplex (J ⥤ C)) : Prop :=
  ∀ p, A.IsConflation (S.map ((evaluation J C).obj p))

private theorem diagram_firstLeg {F G : J ⥤ C} (i : F ⟶ G)
    (h : ∀ p, A.AdmissibleMono (i.app p)) :
    ExactStructureData.IsFirstLeg (diagramConflation A) i := by
  let (p : J) : HasCokernel (i.app p) := by
    obtain ⟨Z, q, w, hq⟩ := h p
    exact ⟨⟨_, A.gIsCokernel hq⟩⟩
  let : HasCokernel i := hasCokernel_of_hasCokernel_app i
  refine ⟨_, cokernel.π i, cokernel.condition i, fun p => ?_⟩
  let := evaluation_preservesColimit_of_hasCokernel_app i p
  refine A.conflation_of_isCokernel (h p) ?_
  exact CokernelCofork.mapIsColimit _ (cokernelIsCokernel i) ((evaluation J C).obj p)

private theorem diagram_secondLeg {F G : J ⥤ C} (q : F ⟶ G)
    (h : ∀ p, A.AdmissibleEpi (q.app p)) :
    ExactStructureData.IsSecondLeg (diagramConflation A) q := by
  let (p : J) : HasKernel (q.app p) := by
    obtain ⟨K, i, w, hi⟩ := h p
    exact ⟨⟨_, A.fIsKernel hi⟩⟩
  let : HasKernel q := hasKernel_of_hasKernel_app q
  refine ⟨_, kernel.ι q, kernel.condition q, fun p => ?_⟩
  let := evaluation_preservesLimit_of_hasKernel_app q p
  refine A.conflation_of_isKernel (h p) ?_
  exact KernelFork.mapIsLimit _ (kernelIsKernel q) ((evaluation J C).obj p)

private theorem diagram_admissibleMono {F G : J ⥤ C} {i : F ⟶ G}
    (h : ExactStructureData.IsFirstLeg (diagramConflation A) i) (p : J) :
    A.AdmissibleMono (i.app p) := by
  obtain ⟨_, _, _, h⟩ := h
  exact A.admissibleMono_f (h p)

private theorem diagram_admissibleEpi {F G : J ⥤ C} {q : F ⟶ G}
    (h : ExactStructureData.IsSecondLeg (diagramConflation A) q) (p : J) :
    A.AdmissibleEpi (q.app p) := by
  obtain ⟨_, _, _, h⟩ := h
  exact A.admissibleEpi_g (h p)

private def pointwiseExact : ExactStructure (J ⥤ C) where
  IsConflation := diagramConflation A
  isKernel := by
    intro S h
    exact ⟨evaluationJointlyReflectsLimits _ fun p =>
      (KernelFork.isLimitMapConeEquiv _ ((evaluation J C).obj p)).2 (A.fIsKernel (h p))⟩
  isCokernel := by
    intro S h
    exact ⟨evaluationJointlyReflectsColimits _ fun p =>
      (CokernelCofork.isColimitMapCoconeEquiv _ ((evaluation J C).obj p)).2 (A.gIsCokernel (h p))⟩
  conflation_of_iso := fun {_ _} e h p =>
    A.conflation_of_iso (((evaluation J C).obj p).mapShortComplex.mapIso e) (h p)
  admissibleMono_id := fun X => diagram_firstLeg A _ fun p => A.admissibleMono_id (X.obj p)
  admissibleEpi_id := fun X => diagram_secondLeg A _ fun p => A.admissibleEpi_id (X.obj p)
  admissibleMono_comp := fun {_ _ _ _ _} hi hj => diagram_firstLeg A _ fun p =>
    A.admissibleMono_comp (diagram_admissibleMono A hi p) (diagram_admissibleMono A hj p)
  admissibleEpi_comp := fun {_ _ _ _ _} hi hj => diagram_secondLeg A _ fun p =>
    A.admissibleEpi_comp (diagram_admissibleEpi A hi p) (diagram_admissibleEpi A hj p)
  admissibleMono_pushout := by
    intro X Y X' i hi f
    let (p : J) : HasColimit ((span i f).flip.obj p) :=
      letI : HasColimit (span (i.app p) (f.app p)) :=
        A.hasPushout (diagram_admissibleMono A hi p) (f.app p)
      hasColimit_of_iso (show (span i f).flip.obj p ≅ span (i.app p) (f.app p) from
        diagramIsoSpan _)
    let sq : IsPushout i f (pushout.inl i f) (pushout.inr i f) := IsPushout.of_hasPushout i f
    refine ⟨_, _, _, sq, diagram_firstLeg A _ fun p => ?_⟩
    let := evaluation_preservesColimit (span i f) p
    exact A.admissibleMono_of_isPushout (diagram_admissibleMono A hi p) (sq.map ((evaluation J C).obj p))
  admissibleEpi_pullback := by
    intro Y Z Z' q hq f
    let (p : J) : HasLimit ((cospan q f).flip.obj p) :=
      letI : HasLimit (cospan (q.app p) (f.app p)) :=
        A.hasPullback (diagram_admissibleEpi A hq p) (f.app p)
      hasLimit_of_iso (show (cospan q f).flip.obj p ≅ cospan (q.app p) (f.app p) from
        diagramIsoCospan _).symm
    let sq : IsPullback (pullback.fst q f) (pullback.snd q f) q f := IsPullback.of_hasPullback q f
    refine ⟨_, _, _, sq, diagram_secondLeg A _ fun p => ?_⟩
    let := evaluation_preservesLimit (cospan q f) p
    exact A.admissibleEpi_of_isPullback (diagram_admissibleEpi A hq p) (sq.map ((evaluation J C).obj p))

end Pointwise


section Inherited

open Specs.RelativeFlags (ExtensionClosed)

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (A : ExactStructure C) (P : ObjectProperty C)

/-- Finite direct sums in the full extension-closed subcategory. -/
private theorem inherited_biproducts (hP : ExtensionClosed A P)
    (h0 : ∃ X, P X ∧ IsZero X) : HasFiniteBiproducts P.FullSubcategory := by
  obtain ⟨Z, hZ, hzero⟩ := h0
  let z : P.FullSubcategory := ⟨Z, hZ⟩
  have hz : IsZero z := IsZero.of_full_of_faithful_of_isZero P.ι z hzero
  let : HasZeroObject P.FullSubcategory := ⟨⟨z, hz⟩⟩
  let : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let {X Y : P.FullSubcategory} : HasLimit (pair X Y) := by
    let B : P.FullSubcategory :=
      ⟨X.obj ⊞ Y.obj, hP (A.biprod_isConflation X.obj Y.obj) X.property Y.property⟩
    let f : B ⟶ X := ⟨biprod.fst⟩
    let g : B ⟶ Y := ⟨biprod.snd⟩
    exact ⟨⟨BinaryFan.mk f g, isLimitOfReflectsOfMapIsLimit P.ι f g
      ((BinaryBiproduct.isBilimit X.obj Y.obj).isLimit)⟩⟩
  let : HasBinaryProducts P.FullSubcategory := hasBinaryProducts_of_hasLimit_pair P.FullSubcategory
  let : HasFiniteProducts P.FullSubcategory := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

private def inheritedConflation (S : ShortComplex P.FullSubcategory) : Prop :=
  A.IsConflation (S.map P.ι)

private theorem inherited_firstLeg {X Y : P.FullSubcategory} (i : X ⟶ Y)
    {Z : C} {p : Y.obj ⟶ Z} {w : i.hom ≫ p = 0}
    (h : A.IsConflation (ShortComplex.mk i.hom p w)) (hZ : P Z) :
    ExactStructureData.IsFirstLeg (inheritedConflation A P) i := by
  let Z' : P.FullSubcategory := ⟨Z, hZ⟩
  let p' : Y ⟶ Z' := ⟨p⟩
  exact ⟨Z', p', P.ι.map_injective w, h⟩

private theorem inherited_secondLeg {Y Z : P.FullSubcategory} (p : Y ⟶ Z)
    {X : C} {i : X ⟶ Y.obj} {w : i ≫ p.hom = 0}
    (h : A.IsConflation (ShortComplex.mk i p.hom w)) (hX : P X) :
    ExactStructureData.IsSecondLeg (inheritedConflation A P) p := by
  let X' : P.FullSubcategory := ⟨X, hX⟩
  let i' : X' ⟶ Y := ⟨i⟩
  exact ⟨X', i', P.ι.map_injective w, h⟩

private def inheritedExact [HasFiniteBiproducts P.FullSubcategory]
    (hP : ExtensionClosed A P) (h0 : ∃ X, P X ∧ IsZero X) :
    ExactStructure P.FullSubcategory where
  IsConflation := inheritedConflation A P
  isKernel := by
    intro S h
    exact ⟨isLimitOfReflects P.ι
      ((KernelFork.isLimitMapConeEquiv _ P.ι).2 (A.fIsKernel h))⟩
  isCokernel := by
    intro S h
    exact ⟨isColimitOfReflects P.ι
      ((CokernelCofork.isColimitMapCoconeEquiv _ P.ι).2 (A.gIsCokernel h))⟩
  conflation_of_iso := fun {_ _} e h => A.conflation_of_iso (P.ι.mapShortComplex.mapIso e) h
  admissibleMono_id := by
    intro X
    obtain ⟨Z, hZ, hz⟩ := h0
    have h : A.IsConflation (ShortComplex.mk (𝟙 X.obj) (0 : X.obj ⟶ Z) (by simp)) := by
      apply A.split_isConflation
      exact ⟨ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance) hz⟩
    exact inherited_firstLeg A P (𝟙 X) h hZ
  admissibleEpi_id := by
    intro X
    obtain ⟨Z, hZ, hz⟩ := h0
    have h : A.IsConflation (ShortComplex.mk (0 : Z ⟶ X.obj) (𝟙 X.obj) (by simp)) := by
      apply A.split_isConflation
      exact ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ hz (by dsimp; infer_instance)⟩
    exact inherited_secondLeg A P (𝟙 X) h hZ
  admissibleMono_comp := by
    intro X Y Z i j hi hj
    obtain ⟨Q, p, wp, hp⟩ := hi
    obtain ⟨T, r, wr, hr⟩ := hj
    change A.IsConflation ((ShortComplex.mk i p wp).map P.ι) at hp
    change A.IsConflation ((ShortComplex.mk j r wr).map P.ι) at hr
    obtain ⟨R, q, wq, hq⟩ := A.admissibleMono_comp (A.admissibleMono_f hp) (A.admissibleMono_f hr)
    have : Epi q := A.epi_of_admissibleEpi (A.admissibleEpi_g hq)
    let s := CokernelCofork.IsColimit.desc' (A.gIsCokernel hp) (j.hom ≫ q)
      (by change i.hom ≫ j.hom ≫ q = 0
          exact (Category.assoc _ _ _).symm.trans wq)
    let t := CokernelCofork.IsColimit.desc' (A.gIsCokernel hq) r.hom (by
      have e : j.hom ≫ r.hom = 0 := P.ι.congr_map wr
      change (i.hom ≫ j.hom) ≫ r.hom = 0
      rw [Category.assoc, e, comp_zero])
    have hs : j.hom ≫ q = p.hom ≫ s.1 := s.2.symm
    have ht : q ≫ t.1 = r.hom := t.2
    obtain ⟨_, h⟩ := quotient_of_comp A _ _ _ hp hq hr hs ht
    exact inherited_firstLeg A P (i ≫ j) hq (hP h Q.property T.property)
  admissibleEpi_comp := by
    intro X Y Z f g hf hg
    obtain ⟨K, i, wi, hi⟩ := hf
    obtain ⟨M, k, wk, hk⟩ := hg
    change A.IsConflation ((ShortComplex.mk i f wi).map P.ι) at hi
    change A.IsConflation ((ShortComplex.mk k g wk).map P.ι) at hk
    obtain ⟨L, j, wj, hj⟩ := A.admissibleEpi_comp (A.admissibleEpi_g hi) (A.admissibleEpi_g hk)
    let p := KernelFork.IsLimit.lift' (A.fIsKernel hj) i.hom (by
      change i.hom ≫ (f.hom ≫ g.hom) = 0
      have e : i.hom ≫ f.hom = 0 := P.ι.congr_map wi
      rw [← Category.assoc, e, zero_comp])
    let q := KernelFork.IsLimit.lift' (A.fIsKernel hk) (j ≫ f.hom)
      (by change (j ≫ f.hom) ≫ g.hom = 0
          exact (Category.assoc _ _ _).trans wj)
    have hp : p.1 ≫ j = i.hom := p.2
    have hq : j ≫ f.hom = q.1 ≫ k.hom := q.2.symm
    obtain ⟨_, h⟩ := kernel_of_comp A _ _ _ hi hj hk hp hq
    exact inherited_secondLeg A P (f ≫ g) hj (hP h K.property M.property)
  admissibleMono_pushout := by
    intro X Y X' i hi f
    obtain ⟨Q, p, wp, hp⟩ := hi
    change A.IsConflation ((ShortComplex.mk i p wp).map P.ι) at hp
    obtain ⟨B, j, i', sq, _⟩ := A.admissibleMono_pushout (A.admissibleMono_f hp) f.hom
    let p' := sq.desc p.hom 0 (by simpa using P.ι.congr_map wp)
    have jp : j ≫ p' = p.hom := sq.inl_desc ..
    have ip : i' ≫ p' = 0 := sq.inr_desc ..
    have h := pushout_conflation A hp sq jp ip
    let B' : P.FullSubcategory := ⟨B, hP h X'.property Q.property⟩
    refine ⟨B', ⟨j⟩, ⟨i'⟩, IsPushout.of_map_of_faithful P.ι sq, ?_⟩
    exact inherited_firstLeg A P (ObjectProperty.homMk i' : X' ⟶ B') h Q.property
  admissibleEpi_pullback := by
    intro Y Z Z' p hp f
    obtain ⟨K, i, wi, hi⟩ := hp
    change A.IsConflation ((ShortComplex.mk i p wi).map P.ι) at hi
    obtain ⟨B, q, p', sq, _⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g hi) f.hom
    let i' := sq.lift i.hom 0 (by simpa using P.ι.congr_map wi)
    have iq : i' ≫ q = i.hom := sq.lift_fst ..
    have ip : i' ≫ p' = 0 := sq.lift_snd ..
    have h := pullback_conflation A hi sq iq ip
    let B' : P.FullSubcategory := ⟨B, hP h K.property Z'.property⟩
    refine ⟨B', ⟨q⟩, ⟨p'⟩, IsPullback.of_map_of_faithful P.ι sq, ?_⟩
    exact inherited_secondLeg A P (ObjectProperty.homMk p' : B' ⟶ Z') h K.property

end Inherited

section Flags

open Specs.RelativeFlags (IsExactDiagram IsRelativeDiagram IsQuotientDiagram)

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

theorem diagram_extension_closed : Specs.RelativeFlags.DiagramExtensionClosed := by
  intro V _ _ _ A n S hS hl hr
  refine ⟨fun i => isZero_middle A (hS (diagonal i)) (hl.1 i) (hr.1 i), ?_⟩
  intro i j k h l
  let a := across h l
  let b := down h l
  obtain ⟨wl, hL⟩ := hl.2 i j k h l
  obtain ⟨wr, hR⟩ := hr.2 i j k h l
  have wm : S.X₂.map a ≫ S.X₂.map b = 0 := by
    rw [← S.X₂.map_comp]
    let c := diagonal j
    let f : interval i j h ⟶ c := down h le_rfl
    let g : c ⟶ interval j k l := across le_rfl l
    rw [Subsingleton.elim (a ≫ b) (f ≫ g), S.X₂.map_comp,
      (isZero_middle A (hS c) (hl.1 j) (hr.1 j)).eq_of_tgt (S.X₂.map f) 0, zero_comp]
  let L := ShortComplex.mk _ _ wl
  let M := ShortComplex.mk _ _ wm
  let N := ShortComplex.mk _ _ wr
  let f : L ⟶ M :=
    ShortComplex.homMk (S.f.app _) (S.f.app _) (S.f.app _) (S.f.naturality a).symm
      (S.f.naturality b).symm
  let g : M ⟶ N :=
    ShortComplex.homMk (S.g.app _) (S.g.app _) (S.g.app _) (S.g.naturality a).symm
      (S.g.naturality b).symm
  exact ⟨wm, extension_conflation A (a := f) (b := g) hL hR (hS _) (hS _) (hS _)⟩

theorem relative_extension_closed : Specs.RelativeFlags.RelativeExtensionClosed := by
  intro V _ _ _ A U n S hU hS hl hr
  exact ⟨diagram_extension_closed A S hS hl.1 hr.1,
    fun p h => hU (hS p) (hl.2 p h) (hr.2 p h)⟩

theorem quotient_extension_closed : Specs.RelativeFlags.QuotientExtensionClosed := by
  intro V _ _ _ A U n S hU hS hl hr
  exact ⟨diagram_extension_closed A S hS hl.1 hr.1,
    fun p => hU (hS p) (hl.2 p) (hr.2 p)⟩

abbrev restrict := @Specs.RelativeFlags.restrict
abbrev restrictQuotient := @Specs.RelativeFlags.restrictQuotient
abbrev initialZero := @Specs.RelativeFlags.initialZero

theorem quotient_commutes : Specs.RelativeFlags.QuotientCommutes := by
  intro V _ _ _ A U m n α
  rfl


open Specs.RelativeFlags (ExtensionClosed PointwiseConflation)

private theorem zero_exactDiagram (A : ExactStructure V) (n : ℕ) :
    IsExactDiagram A ((Functor.const (Ar n)).obj (0 : V)) := by
  refine ⟨fun _ => isZero_zero V, fun i j k h l => ?_⟩
  have w : (𝟙 (0 : V)) ≫ 𝟙 (0 : V) = 0 := (isZero_zero V).eq_of_src _ _
  exact ⟨w, A.split_isConflation
    ⟨ShortComplex.Splitting.ofIsZero _ (isZero_zero V) (isZero_zero V) (isZero_zero V)⟩⟩

private theorem zero_relative (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (h0 : U (0 : V)) : ∃ X, IsRelativeDiagram (n := n) A U X ∧ IsZero X :=
  ⟨(Functor.const (Ar (n + 1))).obj 0, ⟨zero_exactDiagram A _, fun _ _ => h0⟩,
    Functor.isZero _ (fun _ => isZero_zero V)⟩

private theorem zero_quotient (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (h0 : U (0 : V)) : ∃ X, IsQuotientDiagram (n := n) A U X ∧ IsZero X :=
  ⟨(Functor.const (Ar n)).obj 0, ⟨zero_exactDiagram A _, fun _ => h0⟩,
    Functor.isZero _ (fun _ => isZero_zero V)⟩

/-- The additive structure on relative flag diagrams. -/
theorem relativeBiproducts (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) : HasFiniteBiproducts (Relative A U n) :=
  inherited_biproducts (pointwiseExact A) _ (fun {S} h hl hr =>
    relative_extension_closed A U n S hU h hl hr) (zero_relative A U n h0)

/-- The additive structure on quotient diagrams. -/
theorem quotientBiproducts (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) : HasFiniteBiproducts (Quotient A U n) :=
  inherited_biproducts (pointwiseExact A) _ (fun {S} h hl hr =>
    quotient_extension_closed A U n S hU h hl hr) (zero_quotient A U n h0)

/-- The relative flag category has the exact structure inherited at all entries. -/
def relativeExact (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := relativeBiproducts A U n hU h0
    ExactStructure (Relative A U n) :=
  letI := relativeBiproducts A U n hU h0
  inheritedExact (pointwiseExact A) _ (fun {S} h hl hr =>
    relative_extension_closed A U n S hU h hl hr) (zero_relative A U n h0)

/-- The quotient flag category has the exact structure inherited at all entries. -/
def quotientExact (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := quotientBiproducts A U n hU h0
    ExactStructure (Quotient A U n) :=
  letI := quotientBiproducts A U n hU h0
  inheritedExact (pointwiseExact A) _ (fun {S} h hl hr =>
    quotient_extension_closed A U n S hU h hl hr) (zero_quotient A U n h0)

private theorem pointwise_iff {J : Type*} [Category* J] (A : ExactStructure V)
    (P : ObjectProperty (J ⥤ V)) (S : ShortComplex P.FullSubcategory) :
    diagramConflation A (S.map P.ι) ↔ PointwiseConflation A S := by
  constructor
  · intro h p
    exact ⟨((S.map P.ι).map ((evaluation J V).obj p)).zero, h p⟩
  · intro h p
    obtain ⟨w, hw⟩ := h p
    exact hw

/-- Evaluation at the initial term preserves the pointwise conflations. -/
theorem evaluate_exact (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := relativeBiproducts A U n hU h0
    (relativeExact A U n hU h0).IsExactFunctor A (evaluate A U n) := by
  refine ⟨⟨fun {_ _} _ _ => rfl⟩, ?_⟩
  intro S hS
  exact hS _

/-- Taking the quotient is exact because it evaluates on the subquotient intervals. -/
theorem quotient_exact (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := relativeBiproducts A U n hU h0
    letI := quotientBiproducts A U n hU h0
    (relativeExact A U n hU h0).IsExactFunctor (quotientExact A U n hU h0) (quotient A U n) := by
  refine ⟨⟨fun {_ _} _ _ => rfl⟩, ?_⟩
  intro S hS p
  exact hS (Specs.RelativeFlags.positiveIntervals n p)

/-- Inserting the zero stage preserves the pointwise conflations. -/
theorem initial_zero_exact (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := relativeBiproducts A U n hU h0
    letI := quotientBiproducts A U n hU h0
    (quotientExact A U n hU h0).IsExactFunctor (relativeExact A U n hU h0) (initialZero A U n) := by
  refine ⟨⟨fun {_ _} _ _ => rfl⟩, ?_⟩
  intro S hS p
  exact hS (arMap (Specs.RelativeFlags.collapse n) p)

theorem exact_structures_exist : Specs.RelativeFlags.ExactStructuresExist := by
  intro V _ _ _ A U n hU h0
  exact ⟨relativeBiproducts A U n hU h0, quotientBiproducts A U n hU h0,
    relativeExact A U n hU h0, quotientExact A U n hU h0,
    pointwise_iff A _, pointwise_iff A _, evaluate_exact A U n hU h0,
    quotient_exact A U n hU h0, initial_zero_exact A U n hU h0⟩

abbrev project := @Specs.RelativeFlags.project

theorem quotient_section : Specs.RelativeFlags.QuotientSection := by
  intro V _ _ _ A U n
  rfl

open Specs.RelativeFlags (constantActive stageObject stageMap constantDiagram)

private theorem constant_exactDiagram (A : ExactStructure V) (n : ℕ) (X : V) :
    IsExactDiagram A ((constantDiagram n).obj X) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h : constantActive (diagonal (n := n + 1) i) = false := by
      simp [constantActive]
    change IsZero (stageObject X (constantActive (diagonal i)))
    rw [h]
    exact isZero_zero V
  · intro i j k h l
    let a := constantActive (interval i j h)
    let b := constantActive (interval i k (h.trans l))
    let c := constantActive (interval j k l)
    change ∃ (w : stageMap (𝟙 X) a b ≫ stageMap (𝟙 X) b c = 0),
      A.IsConflation (ShortComplex.mk _ _ w)
    have hs : (a = false ∧ b = false ∧ c = false) ∨
        (a = true ∧ b = true ∧ c = false) ∨ (a = false ∧ b = true ∧ c = true) := by
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · by_cases hk : k = 0 <;> simp [a, b, c, constantActive, hi, hj, hk]
        · have hk : k ≠ 0 := fun hk => hj (le_antisymm (hk ▸ l) (Fin.zero_le _))
          simp [a, b, c, constantActive, hi, hj, hk]
      · have hj : j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ h) (Fin.zero_le _))
        simp [a, b, c, constantActive, hi, hj]
    rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> rw [ha, hb, hc]
    · exact ⟨zero_comp, A.split_isConflation
        ⟨ShortComplex.Splitting.ofIsZero _ (isZero_zero V) (isZero_zero V) (isZero_zero V)⟩⟩
    · exact ⟨comp_zero, A.split_isConflation
        ⟨ShortComplex.Splitting.ofIsIsoOfIsZero _ (show IsIso (𝟙 X) from inferInstance) (isZero_zero V)⟩⟩
    · exact ⟨zero_comp, A.split_isConflation
        ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero V) (show IsIso (𝟙 X) from inferInstance)⟩⟩

/-- Embed an ambient object as the constant flag. -/
def constant (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ) (h0 : U (0 : V)) :
    V ⥤ Relative A U n where
  obj X := ⟨(constantDiagram n).obj X, constant_exactDiagram A n X, by
    intro p hp
    change U (stageObject X (constantActive p))
    have h : constantActive p = false := by simp [constantActive, hp]
    rw [h]
    exact h0⟩
  map f := ⟨(constantDiagram n).map f⟩
  map_id X := by
    apply ObjectProperty.hom_ext
    exact (constantDiagram n).map_id X
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (constantDiagram n).map_comp f g


open Specs.RelativeFlags (firstStage clampIntervals le_clampIntervals stageInclude includeDiagram)

private theorem stageMap_add {X Y : V} (f g : X ⟶ Y) (a : Bool) :
    stageMap (f + g) a a = stageMap f a a + stageMap g a a := by
  cases a
  · exact (zero_add (0 : (0 : V) ⟶ 0)).symm
  · rfl

private theorem stageMap_conflation (A : ExactStructure V) {S : ShortComplex V}
    (hS : A.IsConflation S) (a : Bool) :
    ∃ w : stageMap S.f a a ≫ stageMap S.g a a = 0,
      A.IsConflation (ShortComplex.mk _ _ w) := by
  cases a
  · exact ⟨zero_comp, A.split_isConflation
      ⟨ShortComplex.Splitting.ofIsZero _ (isZero_zero V) (isZero_zero V) (isZero_zero V)⟩⟩
  · exact ⟨S.zero, hS⟩

/-- Constant flags preserve conflations. -/
theorem constant_exact (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := relativeBiproducts A U n hU h0
    A.IsExactFunctor (relativeExact A U n hU h0) (constant A U n h0) := by
  let := relativeBiproducts A U n hU h0
  refine ⟨⟨fun {X Y} f g => ?_⟩, ?_⟩
  · apply ObjectProperty.hom_ext
    ext p
    exact stageMap_add f g (constantActive p)
  · intro S hS p
    obtain ⟨w, h⟩ := stageMap_conflation A hS (constantActive p)
    exact h

/-- The inclusion from the constant flag on the initial stage. -/
def includeConstant (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ) (h0 : U (0 : V)) :
    evaluate A U n ⋙ constant A U n h0 ⟶ 𝟭 _ where
  app X := ⟨(includeDiagram A U n).app X⟩
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    exact (includeDiagram A U n).naturality f

private theorem constant_sequence_pointwise (A : ExactStructure V) (U : ObjectProperty V)
    (n : ℕ) (X : Relative A U n) (p : Ar (n + 1)) :
    ∃ w : ((includeDiagram A U n).app X).app p ≫ ((project A U n).app X).hom.app p = 0,
      A.IsConflation (ShortComplex.mk _ _ w) := by
  obtain ⟨⟨i, k⟩, h⟩ := p
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · let p := diagonal (n := n + 1) 0
      change ∃ w : (0 : (0 : V) ⟶ X.obj.obj p) ≫ X.obj.map
        (homOfLE (le_clampIntervals p)) = 0, A.IsConflation (ShortComplex.mk _ _ w)
      exact ⟨zero_comp, A.split_isConflation
        ⟨ShortComplex.Splitting.ofIsZero _ (isZero_zero V) (X.property.1.1 0)
          (X.property.1.1 (Fin.succ (0 : Fin (n + 1))))⟩⟩
    · exact X.property.1.2 0 (Fin.succ (0 : Fin (n + 1))) k.succ (Fin.zero_le _)
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
  · have hk : k ≠ 0 := fun e => Fin.succ_ne_zero i (le_antisymm (e ▸ h) (Fin.zero_le _))
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hk
    let p := interval i.succ k.succ h
    change ∃ w : (0 : (0 : V) ⟶ X.obj.obj p) ≫ X.obj.map (𝟙 p) = 0,
      A.IsConflation (ShortComplex.mk _ _ w)
    have e : X.obj.map (𝟙 p) = 𝟙 (X.obj.obj p) := X.obj.map_id p
    rw [e]
    exact ⟨zero_comp, A.split_isConflation
      ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero V) (by dsimp; infer_instance)⟩⟩

/-- The natural sequence of flags is a conflation at every flag. -/
theorem constant_sequence (A : ExactStructure V) (U : ObjectProperty V) (n : ℕ)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (X : Relative A U n) :
    letI := relativeBiproducts A U n hU h0
    ∃ w : (includeConstant A U n h0).app X ≫ (project A U n).app X = 0,
      (relativeExact A U n hU h0).IsConflation (ShortComplex.mk _ _ w) := by
  have h (p) := constant_sequence_pointwise A U n X p
  have w : (includeConstant A U n h0).app X ≫ (project A U n).app X = 0 := by
    apply ObjectProperty.hom_ext
    ext p
    exact (h p).choose
  exact ⟨w, fun p => (h p).choose_spec⟩


abbrev simplicialRelative := @Specs.RelativeFlags.simplicialRelative
abbrev simplicialQuotient := @Specs.RelativeFlags.simplicialQuotient
abbrev simplicialProjection := @Specs.RelativeFlags.simplicialProjection

theorem constant_package : Specs.RelativeFlags.ConstantPackage := by
  intro V _ _ _ A U n hU h0
  refine ⟨relativeBiproducts A U n hU h0, relativeExact A U n hU h0,
    constant A U n h0, includeConstant A U n h0, pointwise_iff A _, rfl,
    constant_exact A U n hU h0, fun _ => HEq.rfl, constant_sequence A U n hU h0, rfl, ?_, ?_⟩
  · intro X
    apply IsZero.of_full_of_faithful_of_isZero
      (show ObjectProperty (Ar n ⥤ V) from IsQuotientDiagram A U).ι
    refine Functor.isZero _ fun p => ?_
    change IsZero (stageObject X (constantActive (Specs.RelativeFlags.positiveIntervals n p)))
    have h : constantActive (Specs.RelativeFlags.positiveIntervals n p) = false := by
      change decide (p.val.1.succ = 0 ∧ p.val.2.succ ≠ 0) = false
      simp [Fin.succ_ne_zero]
    rw [h]
    exact isZero_zero V
  · intro X hX
    let := relativeBiproducts A U n hU h0
    let R := relativeExact A U n hU h0
    have : (initialZero A U n).Additive := ⟨fun {_ _} _ _ => rfl⟩
    have hz : IsZero ((quotient A U n ⋙ initialZero A U n).obj X) :=
      (initialZero A U n).map_isZero hX
    obtain ⟨w, hS⟩ := constant_sequence A U n hU h0 X
    exact KernelFork.IsLimit.isIso_ι (KernelFork.ofι _ w) (R.fIsKernel hS) (hz.eq_of_tgt _ _)

theorem initial_zero_evaluation : Specs.RelativeFlags.InitialZeroEvaluation := by
  intro V _ _ _ A U n X
  exact X.property.1.1 0

theorem relative_restriction_exact : Specs.RelativeFlags.RelativeRestrictionExact := by
  intro V _ _ _ A U m n α _ _ R T hR hT
  refine ⟨⟨fun {_ _} _ _ => rfl⟩, ?_⟩
  intro S hS
  apply (hT _).2
  intro p
  exact (hR S).1 hS (arMap (Specs.RelativeFlags.augmented α) p)

theorem quotient_restriction_exact : Specs.RelativeFlags.QuotientRestrictionExact := by
  intro V _ _ _ A U m n α _ _ R T hR hT
  refine ⟨⟨fun {_ _} _ _ => rfl⟩, ?_⟩
  intro S hS
  apply (hT _).2
  intro p
  exact (hR S).1 hS (arMap α p)


abbrev constantRestriction := @Specs.RelativeFlags.constantRestriction

/-- A horizontal operator fixes constant flags, by the canonical componentwise isomorphism. -/
def restrictConstantIso (A : ExactStructure V) (U : ObjectProperty V)
    {m n : SimplexCategory} (α : m ⟶ n) (h0 : U (0 : V)) :
    constant A U n.len h0 ⋙ restrict A U α ≅ constant A U m.len h0 :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ ((constantRestriction α).app X)) (by
      intro X Y f
      apply ObjectProperty.hom_ext
      exact (constantRestriction α).hom.naturality f)


abbrev liftQuotient := @Specs.RelativeFlags.liftQuotient

/-- Finite biproducts in the full extension-closed subcategory. -/
theorem subcategoryBiproducts (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) : HasFiniteBiproducts U.FullSubcategory :=
  inherited_biproducts A U hU ⟨0, h0, isZero_zero V⟩

/-- The inherited exact structure on the full subcategory. -/
def subcategoryExact (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := subcategoryBiproducts A U hU h0
    ExactStructure U.FullSubcategory :=
  letI := subcategoryBiproducts A U hU h0
  inheritedExact A U hU ⟨0, h0, isZero_zero V⟩

theorem inherited_quotients : Specs.RelativeFlags.InheritedQuotients := by
  intro V _ _ _ A U hU h0
  refine ⟨subcategoryBiproducts A U hU h0, subcategoryExact A U hU h0, fun _ => Iff.rfl, ?_⟩
  intro n X
  refine ⟨fun i => IsZero.of_full_of_faithful_of_isZero U.ι _ (X.property.1.1 i), ?_⟩
  intro i j k h l
  obtain ⟨w, hw⟩ := X.property.1.2 i j k h l
  exact ⟨U.ι.map_injective w, hw⟩


section Waldhausen

open KTheoryFoundations.Waldhausen (WaldhausenStructure)

omit [HasFiniteBiproducts V] in
private theorem zero_pushout_iff {B₁ B₂ B₃ Z : V} {f : B₁ ⟶ B₂} {g : B₂ ⟶ B₃}
    {a : B₁ ⟶ Z} {b : Z ⟶ B₃} (hZ : IsZero Z) (w : f ≫ g = 0) :
    IsPushout f a g b ↔ Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  have ha : a = 0 := hZ.eq_of_tgt _ _
  have hb : b = 0 := hZ.eq_of_src _ _
  constructor
  · intro sq
    let e {T : V} (t : B₂ ⟶ T) (ht : f ≫ t = 0) : f ≫ t = a ≫ (0 : Z ⟶ T) := by
      simpa only [comp_zero] using ht
    refine ⟨CokernelCofork.IsColimit.ofπ _ _ (fun t ht => sq.desc t 0 (e t ht))
      (fun t ht => sq.inl_desc t 0 (e t ht)) ?_⟩
    intro T t ht p hp
    apply sq.hom_ext
    · rw [sq.inl_desc]
      exact hp
    · exact hZ.eq_of_src _ _
  · rintro ⟨h⟩
    refine IsPushout.mk' (by rw [w, ha, zero_comp]) ?_ ?_
    · have : Epi g := epi_of_isColimit_cofork h
      intro T t t' e _
      exact (cancel_epi g).1 e
    · intro T t s e
      have ht : f ≫ t = 0 := by rw [e, ha, zero_comp]
      let d := CokernelCofork.IsColimit.desc' h t ht
      exact ⟨d.1, d.2, hZ.eq_of_src _ _⟩

theorem chosen_zero_flags : Specs.RelativeFlags.ChosenZeroFlags := by
  intro V _ _ _ A W n hW X hd
  let A : ExactStructure V := A
  have hz i : IsZero (X.obj (diagonal i)) := by rw [hd i]; exact W.zeroIsZero
  constructor
  · intro hX
    refine ⟨hd, ?_, ?_⟩
    · intro i j k h l
      obtain ⟨w, hw⟩ := hX.2 i j k h l
      rw [hW]
      exact A.admissibleMono_f hw
    · intro i j k h l
      obtain ⟨w, hw⟩ := hX.2 i j k h l
      exact (zero_pushout_iff (hz j) w).2 (A.isCokernel hw)
  · intro hX
    refine ⟨hz, fun i j k h l => ?_⟩
    have sq := hX.2.2 i j k h l
    have w : X.map (across h l) ≫ X.map (down h l) = 0 :=
      sq.w.trans (by rw [(hz j).eq_of_tgt (X.map (down h le_rfl)) 0, zero_comp])
    have hi := hX.2.1 i j k h l
    rw [hW] at hi
    exact ⟨w, A.conflation_of_isCokernel hi ((zero_pushout_iff (hz j) w).1 sq).some⟩

/-- An exact category as a Waldhausen category with isomorphisms as weak equivalences. -/
def exactWaldhausen (A : ExactStructure V) : WaldhausenStructure V where
  zero := 0
  zeroIsZero := isZero_zero V
  cofibrations := fun _ _ f => A.AdmissibleMono f
  weakEquivalences := MorphismProperty.isomorphisms V
  cofibrations_comp := ⟨fun _ _ h k => A.admissibleMono_comp h k⟩
  weakEquivalences_comp := inferInstance
  isomorphisms_le_cofibrations := by
    intro X Y f hf
    let : IsIso f := hf
    exact A.admissibleMono_of_iso (A.admissibleMono_id X) (Iso.refl X) (asIso f) (by simp)
  isomorphisms_le_weakEquivalences := le_rfl
  cofibration_from_zero := by
    intro X f
    have h : A.IsConflation (ShortComplex.mk f (𝟙 X) (by
      rw [(isZero_zero V).eq_of_src f 0, zero_comp])) :=
      A.split_isConflation ⟨ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero V) inferInstance⟩
    exact A.admissibleMono_f h
  hasPushout _ f h := A.hasPushout h f
  cofibration_of_isPushout sq hi := A.admissibleMono_of_isPushout hi sq
  gluing := by
    intro B X Y P B' X' Y' P' i f j k i' f' j' k' h h' a b x hb hx _ _ ha hi hf
    let : IsIso a := ha
    let : IsIso b := hi
    let : IsIso x := hf
    have sq : IsPushout i' f' (inv b ≫ j) (inv x ≫ k) :=
      h.of_iso (asIso a) (asIso b) (asIso x) (Iso.refl P) hb hx (by simp) (by simp)
    let e := sq.isoIsPushout _ _ h'
    have he₁ : j ≫ e.hom = b ≫ j' := by
      calc
        j ≫ e.hom = b ≫ (inv b ≫ j) ≫ e.hom := by simp
        _ = b ≫ j' := by
          rw [Category.assoc]
          simpa only [Category.assoc] using congrArg (b ≫ ·) (sq.inl_isoIsPushout_hom _ _ h')
    have he₂ : k ≫ e.hom = x ≫ k' := by
      calc
        k ≫ e.hom = x ≫ (inv x ≫ k) ≫ e.hom := by simp
        _ = x ≫ k' := by
          rw [Category.assoc]
          simpa only [Category.assoc] using congrArg (x ≫ ·) (sq.inr_isoIsPushout_hom _ _ h')
    have he (w : i ≫ (b ≫ j') = f ≫ (x ≫ k')) : h.desc (b ≫ j') (x ≫ k') w = e.hom := by
      apply h.hom_ext
      · rw [h.inl_desc, he₁]
      · rw [h.inr_desc, he₂]
    rw [he]
    exact e.isIso_hom

theorem exact_waldhausen_exists : Specs.RelativeFlags.ExactWaldhausenExists := by
  intro V _ _ _ A
  exact ⟨exactWaldhausen A, rfl, rfl⟩


open scoped Simplicial
open Opposite

private theorem exactDiagram_of_iso {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (A : ExactStructure D) {n : ℕ} {X Y : Ar n ⥤ D} (e : X ≅ Y)
    (hX : IsExactDiagram A X) : IsExactDiagram A Y := by
  refine ⟨fun i => (hX.1 i).of_iso ((e.app (diagonal i)).symm), ?_⟩
  intro i j k h l
  obtain ⟨w, hw⟩ := hX.2 i j k h l
  let f := across h l
  let g := down h l
  have h₁ := (e.hom.naturality f).symm
  have h₂ := (e.hom.naturality g).symm
  have w' : Y.map f ≫ Y.map g = 0 := by
    apply (cancel_epi (e.app _).hom).1
    change e.hom.app _ ≫ (Y.map f ≫ Y.map g) = e.hom.app _ ≫ 0
    rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, w, zero_comp, comp_zero]
  exact ⟨w', A.conflation_of_iso
    (ShortComplex.isoMk (e.app _) (e.app _) (e.app _) h₁ h₂) hw⟩

private def normalizationNaturalIso {D : Type*} [Category* D] (W : WaldhausenStructure D) :
    𝟭 D ≅ normalizeZeros W :=
  NatIso.ofComponents (normalizationIso W) (by
    intro X Y f
    simp [normalizeZeros])

private theorem lifted_exactDiagram (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) (X : Quotient A U n) :
    letI := subcategoryBiproducts A U hU h0
    IsExactDiagram (subcategoryExact A U hU h0) ((liftQuotient A U n).obj X) := by
  refine ⟨fun i => IsZero.of_full_of_faithful_of_isZero U.ι _ (X.property.1.1 i), ?_⟩
  intro i j k h l
  obtain ⟨w, hw⟩ := X.property.1.2 i j k h l
  exact ⟨U.ι.map_injective w, hw⟩

/-- The standard S-diagram, using the chosen zero at each diagonal. -/
def toStandardS (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    letI := subcategoryBiproducts A U hU h0
    Quotient A U n ⥤ S (exactWaldhausen (subcategoryExact A U hU h0)) n := by
  letI := subcategoryBiproducts A U hU h0
  let E := subcategoryExact A U hU h0
  let W := exactWaldhausen E
  let F := liftQuotient A U n ⋙ (Functor.whiskeringRight _ _ _).obj (normalizeZeros W)
  refine ObjectProperty.lift _ F fun X => ?_
  have hX := lifted_exactDiagram A U hU h0 n X
  apply (chosen_zero_flags E W n rfl _ ?_).1
  · exact exactDiagram_of_iso E
      (Functor.isoWhiskerLeft ((liftQuotient A U n).obj X) (normalizationNaturalIso W)) hX
  · intro i
    change normalizedObj W (((liftQuotient A U n).obj X).obj (diagonal i)) = W.zero
    exact ite_eq_left (hX.1 i)

/-- Forget the chosen-zero representatives in the standard S-construction. -/
def fromStandardS (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    letI := subcategoryBiproducts A U hU h0
    S (exactWaldhausen (subcategoryExact A U hU h0)) n ⥤ Quotient A U n := by
  letI := subcategoryBiproducts A U hU h0
  let E := subcategoryExact A U hU h0
  let W := exactWaldhausen E
  let F := (show ObjectProperty _ from IsSObject (n := n) W).ι ⋙
    (Functor.whiskeringRight _ _ _).obj U.ι
  refine ObjectProperty.lift _ F fun X => ?_
  have hX := (chosen_zero_flags E W n rfl X.obj X.property.1).2 X.property
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · change IsZero (X.obj.obj (diagonal i)).obj
    have eq := X.property.1 i
    rw [eq]
    change IsZero ((0 : U.FullSubcategory).obj)
    have zero : IsZero (⟨(0 : V), h0⟩ : U.FullSubcategory) :=
      IsZero.of_full_of_faithful_of_isZero U.ι _ (isZero_zero V)
    exact (isZero_zero V).of_iso (U.ι.mapIso (W.zeroIsZero.iso zero))
  · intro i j k h l
    obtain ⟨w, hw⟩ := hX.2 i j k h l
    exact ⟨U.ι.congr_map w, hw⟩
  · exact fun p => (X.obj.obj p).property

theorem toStandardS_isEquivalence (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    (toStandardS A U hU h0 n).IsEquivalence := by
  let := subcategoryBiproducts A U hU h0
  let W := exactWaldhausen (subcategoryExact A U hU h0)
  apply Functor.IsEquivalence.mk' (fromStandardS A U hU h0 n)
  · refine NatIso.ofComponents (fun X => ObjectProperty.isoMk _
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((liftQuotient A U n).obj X)
        (normalizationNaturalIso W)) U.ι)) ?_
    intro X Y f
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    let g : ((liftQuotient A U n).obj X).obj p ⟶ ((liftQuotient A U n).obj Y).obj p :=
      ⟨f.hom.app p⟩
    exact U.ι.congr_map ((normalizationNaturalIso W).hom.naturality g)
  · refine NatIso.ofComponents (fun X => ObjectProperty.isoMk _
      (Functor.isoWhiskerLeft X.obj (normalizationNaturalIso W).symm)) ?_
    intro X Y f
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact (normalizationNaturalIso W).inv.naturality (f.hom.app p)

/-- The standard simplicial quotient category with the chosen-zero S-model. -/
def standardProjection (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := subcategoryBiproducts A U hU h0
    simplicialQuotient A U ⟶ simplicialS (exactWaldhausen (subcategoryExact A U hU h0)) where
  app n := (toStandardS A U hU h0 n.unop.len).toCatHom
  naturality _ _ _ := rfl

/-- The zero object in the subcategory may be given by any ambient zero. -/
theorem contains_chosen_zero : Specs.RelativeFlags.ContainsChosenZero := by
  intro V _ _ _ A U hU ⟨Z, hZ, hz⟩
  let s := ShortComplex.mk (0 : Z ⟶ (0 : V)) (0 : (0 : V) ⟶ Z) zero_comp
  have hs : A.IsConflation s := ExactStructure.split_isConflation A
    ⟨ShortComplex.Splitting.ofIsZero s hz (isZero_zero V) hz⟩
  exact hU hs hZ hZ

theorem relative_presentation : Specs.RelativeFlags.RelativePresentation := by
  intro V _ _ _ A U W n hW F Q hQ
  let X := KTheoryFoundations.Waldhausen.FlagQuotients.extend Q
  have h := (chosen_zero_flags A W (n + 1) hW X.obj X.property.1).2 X.property
  exact ⟨⟨X.obj, h, hQ⟩, fun _ => rfl,
    ⟨(ObjectProperty.ι _).mapIso (KTheoryFoundations.Waldhausen.FlagQuotients.firstRowIso Q)⟩⟩

/-- Quotient by the initial stage, as a simplicial functor to the standard S-model. -/
def standardQuotientFunctor (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    letI := subcategoryBiproducts A U hU h0
    simplicialRelative A U ⟶ simplicialS (exactWaldhausen (subcategoryExact A U hU h0)) :=
  simplicialProjection A U ≫ standardProjection A U hU h0


/-- Pulling an inflation back along a deflation gives an inflation. -/
private theorem inflation_of_pullback {P X Y Z : V} (A : ExactStructure V)
    {f : P ⟶ Y} {g : P ⟶ X} {q : Y ⟶ Z} {i : X ⟶ Z}
    (sq : IsPullback f g q i) (hq : A.AdmissibleEpi q) (hi : A.AdmissibleMono i) :
    A.AdmissibleMono f := by
  obtain ⟨K, p, wi, h⟩ := hi
  have : Mono i := A.mono_of_admissibleMono (A.admissibleMono_f h)
  have : Mono f := by
    constructor
    intro T a b e
    apply sq.hom_ext e
    apply (cancel_mono i).1
    calc
      (a ≫ g) ≫ i = (a ≫ f) ≫ q := by simp only [Category.assoc, sq.w]
      _ = (b ≫ f) ≫ q := by rw [e]
      _ = (b ≫ g) ≫ i := by simp only [Category.assoc, sq.w]
  have w : f ≫ (q ≫ p) = 0 := by
    rw [← Category.assoc, sq.w, Category.assoc, wi, comp_zero]
  let S := ShortComplex.mk f (q ≫ p) w
  apply A.admissibleMono_f (S := S)
  apply A.conflation_of_isKernel (S := S) (A.admissibleEpi_comp hq (A.admissibleEpi_g h))
  refine KernelFork.IsLimit.ofι' f w fun {T} t ht => ?_
  let s := KernelFork.IsLimit.lift' (A.fIsKernel h) (t ≫ q)
    (by simpa only [Category.assoc] using ht)
  have hs : s.1 ≫ i = t ≫ q := s.2
  exact ⟨sq.lift t s.1 hs.symm, sq.lift_fst ..⟩

/-- A map of conflations with inflation on cokernels has an inflation
from the pushout of the square on the kernels. -/
private theorem latching_inflation (A : ExactStructure V) {L R : ShortComplex V}
    (hL : A.IsConflation L) (hR : A.IsConflation R) (f : L ⟶ R)
    (hf : A.AdmissibleMono f.τ₃) :
    ∃ (P : V) (j : L.X₂ ⟶ P) (i : R.X₁ ⟶ P) (sq : IsPushout L.f f.τ₁ j i),
      A.AdmissibleMono (sq.desc f.τ₂ R.f f.comm₁₂.symm) := by
  obtain ⟨P, j, i, sq, _⟩ := A.admissibleMono_pushout (A.admissibleMono_f hL) f.τ₁
  let p := sq.desc L.g 0 (by simp)
  have jp : j ≫ p = L.g := sq.inl_desc ..
  have ip : i ≫ p = 0 := sq.inr_desc ..
  have hP := pushout_conflation A hL sq jp ip
  let b := sq.desc f.τ₂ R.f f.comm₁₂.symm
  have jb : j ≫ b = f.τ₂ := sq.inl_desc ..
  have ib : i ≫ b = R.f := sq.inr_desc ..
  have e : b ≫ R.g = p ≫ f.τ₃ := by
    apply sq.hom_ext
    · simpa only [← Category.assoc, jb, jp] using f.comm₂₃
    · simp only [← Category.assoc, ib, ip, R.zero, zero_comp]
  exact ⟨P, j, i, sq, inflation_of_pullback A
    (pullback_of_common_kernel A hP hR ib e) (A.admissibleEpi_g hR) hf⟩

open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec in
theorem standard_cofibrations : Specs.RelativeFlags.StandardCofibrations := by
  intro V _ _ _ A W n hW X Y f
  let A : ExactStructure V := A
  refine ⟨fun h => (KTheoryFoundations.Waldhausen.relativeOnSubquotients W n h).1, ?_⟩
  intro hf
  refine ⟨fun j => hf (row j), fun i j h => ?_⟩
  have hX := (chosen_zero_flags A W n hW X.obj X.property.1).2 X.property
  have hY := (chosen_zero_flags A W n hW Y.obj Y.property.1).2 Y.property
  obtain ⟨wX, hLX⟩ := hX.2 0 i j (Fin.zero_le _) h.le
  obtain ⟨wY, hRY⟩ := hY.2 0 i j (Fin.zero_le _) h.le
  let m : ShortComplex.mk _ _ wX ⟶ ShortComplex.mk _ _ wY :=
    ShortComplex.homMk (f.hom.app _) (f.hom.app _) (f.hom.app _)
      (f.hom.naturality _).symm (f.hom.naturality _).symm
  have hmono : A.AdmissibleMono m.τ₃ := by
    have hmono := hf (interval i j h.le)
    rw [hW] at hmono
    exact hmono
  obtain ⟨P, a, b, sq, hab⟩ := latching_inflation A hLX hRY m hmono
  refine ⟨P, a, b, sq, ?_⟩
  rw [hW]
  exact hab


theorem restrict_constant (A : ExactStructure V) (U : ObjectProperty V)
    {m n : SimplexCategory} (α : m ⟶ n) (h0 : U (0 : V)) :
    constant A U n.len h0 ⋙ restrict A U α = constant A U m.len h0 := by
  let F := constant A U n.len h0 ⋙ restrict A U α
  let G := constant A U m.len h0
  let P : ObjectProperty (Ar (m.len + 1) ⥤ V) := IsRelativeDiagram A U
  have h (X : V) : F.obj X = G.obj X := by
    apply ObjectProperty.FullSubcategory.ext
    exact Functor.ext_of_iso ((constantRestriction α).app X)
      (fun p => congrArg (stageObject X) (Specs.RelativeFlags.constantActive_augmented α p))
      (fun _ => rfl)
  refine Functor.ext_of_iso (restrictConstantIso A U α h0) h ?_
  intro X
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  change ((constantRestriction α).hom.app X).app p = (P.ι.map (eqToHom (h X))).app p
  rw [eqToHom_map, eqToHom_app]
  rfl

theorem simplicial_constants : Specs.RelativeFlags.SimplicialConstants := by
  intro V _ _ _ A U h0
  exact ⟨fun n => constant A U n h0, fun _ => rfl, fun {_ _} α => restrict_constant A U α h0⟩


/-- Exactness of the comparison with the standard relative-cofibration model. -/
theorem toStandardS_exact (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ)
    [HasFiniteBiproducts (Quotient A U n)]
    (Q : ExactStructure (Quotient A U n))
    (hQ : ∀ S, Q.IsConflation S ↔ PointwiseConflation A S) :
    letI := subcategoryBiproducts A U hU h0
    let W := exactWaldhausen (subcategoryExact A U hU h0)
    ∀ (T : WaldhausenStructure (S W n)),
      KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.IsRelativeStructure W n T →
      _root_.Specs.KTheoryFoundations.Waldhausen.isExact (exactWaldhausen Q) T
        (toStandardS A U hU h0 n) := by
  let := subcategoryBiproducts A U hU h0
  let E := subcategoryExact A U hU h0
  let W := exactWaldhausen E
  let F := toStandardS A U hU h0 n
  have : F.IsEquivalence := toStandardS_isEquivalence A U hU h0 n
  change ∀ T : WaldhausenStructure (S W n),
    KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.IsRelativeStructure W n T →
    _root_.Specs.KTheoryFoundations.Waldhausen.isExact (exactWaldhausen Q) T F
  intro T hT
  refine ⟨F.map_isZero (isZero_zero _), ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hT.2.1]
    apply (standard_cofibrations E W n rfl _).2
    intro p
    change Q.AdmissibleMono f at hf
    obtain ⟨Z, g, z, hS⟩ := hf
    let K := liftQuotient A U n ⋙ (evaluation _ _).obj p
    have : K.Additive := ⟨fun {_ _} _ _ => rfl⟩
    have h : E.IsConflation ((ShortComplex.mk f g z).map K) := by
      obtain ⟨w, hw⟩ := (hQ _).1 hS p
      exact hw
    exact E.admissibleMono_of_iso (E.admissibleMono_f h)
      (normalizationIso W (K.obj X)) (normalizationIso W (K.obj Y))
      ((normalizationNaturalIso W).hom.naturality (K.map f)).symm
  · intro X Y f hf
    have : IsIso f := hf
    rw [hT.2.2]
    intro p
    change IsIso ((KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.eval W p).map (F.map f))
    infer_instance
  · intro X Y Z P i f j k hi sq
    exact sq.map F

theorem standard_quotient : Specs.RelativeFlags.StandardQuotient := by
  intro V _ _ _ A U hU h0
  let := subcategoryBiproducts A U hU h0
  refine ⟨subcategoryBiproducts A U hU h0, subcategoryExact A U hU h0, exactWaldhausen _,
    standardProjection A U hU h0, (fun _ => Iff.rfl), rfl, rfl,
    (fun n => toStandardS_isEquivalence A U hU h0 n.unop.len), ?_, ?_⟩
  · intro n X
    let W := exactWaldhausen (subcategoryExact A U hU h0)
    let D := (liftQuotient A U n.unop.len).obj X
    change Nonempty (D ≅ D ⋙ normalizeZeros W)
    exact ⟨Functor.isoWhiskerLeft D (normalizationNaturalIso W)⟩
  · intro n hB Q hQ T hT
    exact ⟨exactWaldhausen Q, rfl, rfl, toStandardS_exact A U hU h0 n.unop.len Q hQ T hT⟩


/-- An exact functor preserves the exact-category Waldhausen structures. -/
theorem waldhausen_exact_of_exact {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {A : ExactStructure V} {B : ExactStructure D} {F : V ⥤ D}
    (hF : A.IsExactFunctor B F) :
    _root_.Specs.KTheoryFoundations.Waldhausen.isExact (exactWaldhausen A) (exactWaldhausen B) F := by
  have := hF.additive
  refine ⟨F.map_isZero (isZero_zero V), fun {_ _} f hf => hF.map_admissibleMono hf, ?_, ?_⟩
  · intro X Y f hf
    have : IsIso f := hf
    exact F.map_isIso (f := f)
  · intro X Y Z P i f j k hi sq
    exact hF.map_admissible_pushout hi sq

/-- The simplicial quotient to the standard S-model is exact on each degree. -/
theorem standardQuotientFunctor_exact (A : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    letI := relativeBiproducts A U n hU h0
    letI := subcategoryBiproducts A U hU h0
    let W := exactWaldhausen (subcategoryExact A U hU h0)
    ∀ (T : WaldhausenStructure (S W n)),
      KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.IsRelativeStructure W n T →
      _root_.Specs.KTheoryFoundations.Waldhausen.isExact
        (exactWaldhausen (relativeExact A U n hU h0)) T
        ((standardQuotientFunctor A U hU h0).app (op ⦋n⦌)).toFunctor := by
  let := relativeBiproducts A U n hU h0
  let := quotientBiproducts A U n hU h0
  let := subcategoryBiproducts A U hU h0
  let W := exactWaldhausen (subcategoryExact A U hU h0)
  let R := relativeExact A U n hU h0
  let Q := quotientExact A U n hU h0
  change ∀ T : WaldhausenStructure (S W n),
    KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.IsRelativeStructure W n T →
    _root_.Specs.KTheoryFoundations.Waldhausen.isExact (exactWaldhausen R) T
      (quotient A U n ⋙ toStandardS A U hU h0 n)
  intro T hT
  exact exactComposite (waldhausen_exact_of_exact (quotient_exact A U n hU h0))
    (toStandardS_exact A U hU h0 n Q (pointwise_iff A _) T hT)

end Waldhausen


theorem successive_quotients : Specs.RelativeFlags.SuccessiveQuotients := by
  intro V _ _ _ A U n X hU h0 hX
  let A : ExactStructure V := A
  refine ⟨fun h i hi => h _ hi, ?_⟩
  intro hs
  have zero_mem (Z : V) (hZ : IsZero Z) : U Z := by
    let S := ShortComplex.mk (0 : (0 : V) ⟶ Z) (0 : Z ⟶ (0 : V)) zero_comp
    exact hU (A.split_isConflation
      ⟨ShortComplex.Splitting.ofIsZero S (isZero_zero V) hZ (isZero_zero V)⟩) h0 h0
  have step (d : ℕ) : ∀ (i k : Fin (n + 2)), i.val + d = k.val →
      ∀ (h : i ≤ k), i ≠ 0 → U (X.obj (interval i k h)) := by
    induction d with
    | zero =>
      intro i k e h hi
      have eq : i = k := Fin.ext e
      subst k
      exact zero_mem _ (hX.1 i)
    | succ d ih =>
      intro i k e h hi
      let j : Fin (n + 1) := ⟨i.val + d, by omega⟩
      have last (k' : Fin (n + 2)) (ek : j.succ = k') (h' : i ≤ k') :
          U (X.obj (interval i k' h')) := by
        subst k'
        have h₁ : i ≤ j.castSucc := by
          change i.val ≤ i.val + d
          omega
        have hj : j.castSucc ≠ 0 := fun e => hi (le_antisymm (e ▸ h₁) (Fin.zero_le _))
        obtain ⟨_, hc⟩ := hX.2 i j.castSucc j.succ h₁ j.castSucc_le_succ
        exact hU hc (ih i j.castSucc rfl h₁ hi) (hs j hj)
      exact last k (Fin.ext e) h
  rintro ⟨⟨i, k⟩, h⟩ hi
  change i ≤ k at h
  change i ≠ 0 at hi
  exact step (k.val - i.val) i k (Nat.add_sub_of_le h) h hi

end Flags

end KTheoryFoundations.RelativeFlags
