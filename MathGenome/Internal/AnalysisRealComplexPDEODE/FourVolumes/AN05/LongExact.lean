import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LongExact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Cohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace FourVolumes.AN05.Godement
variable {X : TopCat.{u}}
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

lemma germsMono (A : AbSheaf X) : Mono ((germs X).app A) := by
  apply (mono_iff_stalk_mono _).mpr
  intro x
  exact (AddCommGrpCat.mono_iff_injective _).mpr
    (stalkFunctor_map_injective_of_app_injective (germs_injective A) x)

private lemma postExact {D : Type*} [Category* D] [Abelian D] {A B E : D}
    (f : A ⟶ B) (g : cokernel f ⟶ E) [Mono g] :
    (ShortComplex.mk f (cokernel.π f ≫ g) (by simp)).Exact := by
  let φ : ShortComplex.mk _ _ (cokernel.condition f) ⟶
      ShortComplex.mk f (cokernel.π f ≫ g) (by simp) :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) g (by simp) (by simp)
  have : Epi φ.τ₁ := by change Epi (𝟙 A); infer_instance
  have : IsIso φ.τ₂ := by change IsIso (𝟙 B); infer_instance
  have : Mono φ.τ₃ := ‹Mono g›
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (ShortComplex.exact_cokernel f)

private lemma preExact {D : Type*} [Category* D] [Abelian D] {A B E F : D}
    (p : F ⟶ A) [Epi p] (f : A ⟶ B) (g : B ⟶ E) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) (v : (p ≫ f) ≫ g = 0) :
    (ShortComplex.mk _ _ v).Exact := by
  let φ : ShortComplex.mk _ _ v ⟶ ShortComplex.mk _ _ w :=
    ShortComplex.homMk p (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Epi φ.τ₁ := ‹Epi p›
  have : IsIso φ.τ₂ := by change IsIso (𝟙 B); infer_instance
  have : Mono φ.τ₃ := by change Mono (𝟙 E); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h

theorem augmented : augmentedType.{u} := by
  intro X A
  let e := germs X
  refine ⟨germsMono A, ?_, ?_⟩
  · rw [complex_d A 0]
    have := germsMono ((quotient e).obj A)
    exact ⟨_, postExact (e.app A) (e.app ((quotient e).obj A))⟩
  · intro n
    let B := (stage e n).obj A
    let D := (quotient e).obj B
    have := germsMono ((quotient e).obj D)
    let K := (complex X).obj A
    suffices ∀ w : K.d n (n+1) ≫ K.d (n+1) (n+2) = 0,
        (ShortComplex.mk _ _ w).Exact from this (K.d_comp_d _ _ _)
    dsimp only [K]
    rw [complex_d A n, complex_d A (n+1)]
    intro w
    exact preExact (cokernel.π (e.app B)) (e.app D) _ _
      (postExact (e.app D) (e.app ((quotient e).obj D))) w

instance globalLeft (X : TopCat.{u}) : PreservesFiniteLimits (globalSections X) := by
  exact inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op ⊤)))

lemma openShort (S : ShortComplex (AbSheaf X)) (h : stalkShort S) (U : Opens X) :
    (S.map (C X ⋙ onOpen U)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
  · intro b hb
    choose a ha using fun x : U =>
      (ShortComplex.ab_exact_iff _).mp (h x.val).exact (b x) (congrFun hb x)
    exact ⟨a, funext ha⟩
  · intro a b hab
    funext x
    exact (AddCommGrpCat.mono_iff_injective _).mp (h x.val).mono_f (congrFun hab x)
  · intro c
    choose b hb using fun x : U =>
      (AddCommGrpCat.epi_iff_surjective _).mp (h x.val).epi_g (c x)
    exact ⟨b, funext hb⟩

lemma stalkOfOpen (S : ShortComplex (AbSheaf X))
    (h : ∀ U : Opens X, (S.map (onOpen U)).ShortExact) : stalkShort S := by
  intro x
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
  · change ∀ b : ↥(stalk S.X₂.obj x), (stalkFunctor AddCommGrpCat x).map S.g.hom b = 0 →
      ∃ a, (stalkFunctor AddCommGrpCat x).map S.f.hom a = b
    intro b hb
    obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq S.X₂.obj b
    rw [stalkFunctor_map_germ_apply] at hb
    obtain ⟨W, hw, i, j, eq⟩ := germ_eq S.X₃.obj x hx hx _ 0
      (hb.trans (map_zero (germ S.X₃.obj U x hx).hom).symm)
    rw [← ConcreteCategory.comp_apply, ← S.g.hom.naturality,
      ConcreteCategory.comp_apply] at eq
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).mp (h W).exact
      (S.X₂.obj.map i.op s) (eq.trans (map_zero (S.X₃.obj.map j.op).hom))
    refine ⟨germ S.X₁.obj W x hw a, ?_⟩
    rw [stalkFunctor_map_germ_apply]
    change S.f.hom.app (op W) a = S.X₂.obj.map i.op s at ha
    rw [ha, germ_res_apply]
  · exact stalkFunctor_map_injective_of_app_injective
      (f := S.f.hom) (fun U => (AddCommGrpCat.mono_iff_injective _).mp (h U).mono_f) x
  · change Function.Surjective ((stalkFunctor AddCommGrpCat x).map S.g.hom)
    intro c
    obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq S.X₃.obj c
    obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (h U).epi_g s
    refine ⟨germ S.X₂.obj U x hx t, ?_⟩
    rw [stalkFunctor_map_germ_apply]
    exact congrArg _ ht

lemma sheafOfOpen (S : ShortComplex (AbSheaf X))
    (h : ∀ U : Opens X, (S.map (onOpen U)).ShortExact) : S.ShortExact := by
  have hs := stalkOfOpen S h
  refine ShortComplex.ShortExact.mk'
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr (fun x => (hs x).exact))
    ((mono_iff_stalk_mono _).mpr fun x => (hs x).mono_f) ?_
  constructor
  intro Z a b hab
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  have : Epi (S.g.hom.app U) := (h U.unop).epi_g
  apply (cancel_epi (S.g.hom.app U)).mp
  exact congrArg (fun f => f.hom.app U) hab

-- The bottom row of a diagram of abelian groups with short exact columns.
private lemma bottom {A B D : ShortComplex AddCommGrpCat.{u}} (i : A ⟶ B) (p : B ⟶ D)
    (ha : A.ShortExact) (hb : B.ShortExact)
    {w₁ : i.τ₁ ≫ p.τ₁ = 0} {w₂ : i.τ₂ ≫ p.τ₂ = 0} {w₃ : i.τ₃ ≫ p.τ₃ = 0}
    (h₁ : (ShortComplex.mk _ _ w₁).ShortExact)
    (h₂ : (ShortComplex.mk _ _ w₂).ShortExact)
    (h₃ : (ShortComplex.mk _ _ w₃).ShortExact) : D.ShortExact := by
  have fi (a : A.X₁) : B.f (i.τ₁ a) = i.τ₂ (A.f a) := ConcreteCategory.congr_hom i.comm₁₂ a
  have gi (a : A.X₂) : B.g (i.τ₂ a) = i.τ₃ (A.g a) := ConcreteCategory.congr_hom i.comm₂₃ a
  have fp (b : B.X₁) : D.f (p.τ₁ b) = p.τ₂ (B.f b) := ConcreteCategory.congr_hom p.comm₁₂ b
  have gp (b : B.X₂) : D.g (p.τ₂ b) = p.τ₃ (B.g b) := ConcreteCategory.congr_hom p.comm₂₃ b
  have z (b : B.X₁) : B.g (B.f b) = 0 := ConcreteCategory.congr_hom B.zero b
  have z₁ (a : A.X₁) : p.τ₁ (i.τ₁ a) = 0 := ConcreteCategory.congr_hom w₁ a
  have z₂ (a : A.X₂) : p.τ₂ (i.τ₂ a) = 0 := ConcreteCategory.congr_hom w₂ a
  have s₁ := (AddCommGrpCat.epi_iff_surjective p.τ₁).mp h₁.epi_g
  have s₂ := (AddCommGrpCat.epi_iff_surjective p.τ₂).mp h₂.epi_g
  have s₃ := (AddCommGrpCat.epi_iff_surjective p.τ₃).mp h₃.epi_g
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ((injective_iff_map_eq_zero D.f.hom).mpr ?_))
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
  · intro d hd
    obtain ⟨b, rfl⟩ := s₂ d
    rw [gp] at hd
    obtain ⟨a, ha'⟩ := (ShortComplex.ab_exact_iff _).mp h₃.exact (B.g b) hd
    change i.τ₃ a = B.g b at ha'
    obtain ⟨t, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp ha.epi_g a
    obtain ⟨c, hc⟩ := (ShortComplex.ab_exact_iff _).mp hb.exact (b - i.τ₂ t)
      (by change B.g.hom _ = _; rw [map_sub]; exact sub_eq_zero.mpr ((gi t).trans ha').symm)
    refine ⟨p.τ₁ c, ?_⟩
    rw [fp, hc]
    change p.τ₂.hom _ = _
    rw [map_sub, show p.τ₂.hom (i.τ₂ t) = 0 from z₂ t, sub_zero]
  · intro d hd
    obtain ⟨b, rfl⟩ := s₁ d
    change D.f (p.τ₁ b) = 0 at hd
    rw [fp] at hd
    obtain ⟨a, ha'⟩ := (ShortComplex.ab_exact_iff _).mp h₂.exact (B.f b) hd
    change i.τ₂ a = B.f b at ha'
    have eq : A.g a = 0 := by
      apply (AddCommGrpCat.mono_iff_injective i.τ₃).mp h₃.mono_f
      rw [← gi, ha', z]
      exact (map_zero i.τ₃.hom).symm
    obtain ⟨t, rfl⟩ := (ShortComplex.ab_exact_iff _).mp ha.exact a eq
    have ht := (AddCommGrpCat.mono_iff_injective B.f).mp hb.mono_f ((fi t).trans ha')
    rw [← ht, z₁]
  · intro d
    obtain ⟨b, rfl⟩ := s₃ d
    obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hb.epi_g b
    exact ⟨p.τ₂ c, gp c⟩

lemma quotientShort (S : ShortComplex (AbSheaf X)) (h : stalkShort S) :
    stalkShort (S.map (quotient (germs X))) := by
  intro x
  let e := germs X
  let F := atPoint x
  have col (A : AbSheaf X) :
      ((ShortComplex.mk _ _ (cokernel.condition (e.app A))).map F).ShortExact := by
    have hm : Mono (e.app A) := germsMono A
    have he : (ShortComplex.mk _ _ (cokernel.condition (e.app A))).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hm (by dsimp; infer_instance)
    exact he.map F
  exact bottom (F.mapShortComplex.map (S.mapNatTrans e))
    (F.mapShortComplex.map (S.mapNatTrans (projection e))) (h x)
    (stalkOfOpen (S.map (C X)) (openShort S h) x)
    (col S.X₁) (col S.X₂) (col S.X₃)

theorem stageShort (S : ShortComplex (AbSheaf X)) (h : stalkShort S) (n : ℕ) :
    stalkShort (S.map (stage (germs X) n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have step := quotientShort (S.map (stage (germs X) n)) ih
    simpa only [stage, ShortComplex.map_comp] using step

theorem degreewise : degreewiseType.{u} := by
  intro X S h n U
  have ho := openShort _ (stageShort S h n)
  exact ⟨sheafOfOpen _ ho, ho U⟩

private lemma sectionsCycles (A : AbSheaf X) :
    ∃ e : (globalSections X).obj A ≅ ((cochains X).obj A).cycles 0,
      e.hom ≫ ((cochains X).obj A).iCycles 0 = (globalSections X).map ((germs X).app A) := by
  obtain ⟨hm, ⟨w, he⟩, _⟩ := augmented A
  let S := ShortComplex.mk _ _ w
  let F := globalSections X
  have mono : Mono S.f := hm
  have mono' : Mono (S.map F).f := F.map_mono S.f
  have hex : (S.map F).Exact := he.map_of_mono_of_preservesKernel F hm (by infer_instance)
  let l := hex.fIsKernel
  let r := ((cochains X).obj A).cyclesIsKernel 0 1 (by simp)
  exact ⟨l.conePointUniqueUpToIso r, l.conePointUniqueUpToIso_hom_comp r .zero⟩

theorem zeroIso : zeroIsoType.{u} := by
  intro X
  choose e he using fun A : AbSheaf X => sectionsCycles A
  let K := cochains X
  refine ⟨NatIso.ofComponents (fun A => e A ≪≫ (K.obj A).isoHomologyπ₀) ?_⟩
  intro A B f
  change (globalSections X).map f ≫ (e B).hom ≫ (K.obj B).homologyπ 0 =
    ((e A).hom ≫ (K.obj A).homologyπ 0) ≫ HomologicalComplex.homologyMap (K.map f) 0
  rw [Category.assoc (e A).hom, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ (K.obj B).homologyπ 0)
  apply (cancel_mono ((K.obj B).iCycles 0)).mp
  rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc (e A).hom]
  dsimp only [K]
  rw [he, he]
  have t := (globalSections X).congr_map ((germs X).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at t
  exact t

theorem longExact : longExactType.{u} := by
  intro X S hs
  have h : (S.map (cochains X)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
      (degreewise S hs n ⊤).2
  refine ⟨h, ?_, fun q => ⟨h.homology_exact₂ q,
    (ShortComplex.ab_exact_iff_function_exact _).mp (h.homology_exact₃ q (q+1) rfl),
    (ShortComplex.ab_exact_iff_function_exact _).mp (h.homology_exact₁ q (q+1) rfl)⟩⟩
  have hm : Mono S.f := (mono_iff_stalk_mono _).mpr fun x => (hs x).mono_f
  obtain ⟨e⟩ := zeroIso X
  have : Mono ((globalSections X).map S.f) := (globalSections X).map_mono S.f
  exact mono_of_mono_fac (e.inv.naturality S.f)

end FourVolumes.AN05.Godement
