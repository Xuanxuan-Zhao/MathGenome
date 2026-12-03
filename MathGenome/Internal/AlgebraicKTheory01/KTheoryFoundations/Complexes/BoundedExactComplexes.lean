import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.Category
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import Mathlib.Algebra.Homology.CommSq
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace KTheoryFoundations.BoundedComplexes

/-- Bounded complexes, with optional interval and acyclicity conditions. -/
abbrev ComplexCategory {E : Type u} [Category.{v} E] [Preadditive E]
    {A : Type u'} [Category.{v'} A] [Abelian A] (i : E ⥤ A) [i.Additive]
    (window : Option (ℤ × ℤ)) (acyclic : Bool) :=
  Complexes i window acyclic

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A]
  {D : ExactStructure E} {i : E ⥤ A}
  {window : Option (ℤ × ℤ)} {acyclic : Bool}

section Support

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

theorem support_of_iso {K L : CochainComplex C ℤ} (e : K ≅ L)
    (h : support window K) : support window L := by
  have transfer (a b : ℤ) (hs : IsSupported a b K) : IsSupported a b L :=
    fun n hn => IsZero.of_iso (hs n hn) ((HomologicalComplex.eval C _ n).mapIso e).symm
  cases window with
  | none =>
    obtain ⟨a, b, hab⟩ := h
    exact ⟨a, b, transfer a b hab⟩
  | some ab => exact transfer ab.1 ab.2 h

theorem support_of_isZero {K : CochainComplex C ℤ} (h : IsZero K) : support window K := by
  have hz (a b : ℤ) : IsSupported a b K :=
    fun n _ => (HomologicalComplex.eval C _ n).map_isZero h
  cases window with
  | none => exact ⟨0, 0, hz 0 0⟩
  | some ab => exact hz ab.1 ab.2

end Support

variable [i.Additive]

omit [HasFiniteBiproducts E] in
private theorem support_map_iff [i.Full] [i.Faithful] (K : CochainComplex E ℤ) :
    support window ((ambient i).obj K) ↔ support window K := by
  have h (a b : ℤ) : IsSupported a b ((ambient i).obj K) ↔ IsSupported a b K :=
    ⟨fun hk n hn => IsZero.of_full_of_faithful_of_isZero i _ (hk n hn),
      fun hk n hn => i.map_isZero (hk n hn)⟩
  cases window with
  | none => exact exists_congr (fun a => exists_congr (h a))
  | some ab => exact h ab.1 ab.2

private theorem acyclic_of_iso {K L : CochainComplex A ℤ} (e : K ≅ L) (h : K.Acyclic) :
    L.Acyclic := fun n => (exactAt_iff_of_quasiIsoAt e.hom n).mp (h n)

instance : (objects i window acyclic).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, support_of_isZero (isZero_zero _),
    fun _ => HomologicalComplex.acyclic_of_isZero _ ((ambient i).map_isZero (isZero_zero _))⟩

instance [i.Full] [i.Faithful] : (inclusion i window acyclic).Full :=
  ((objects i window acyclic).fullyFaithfulι.comp (Functor.FullyFaithful.ofFullyFaithful (ambient i))).full
instance [i.Faithful] : (inclusion i window acyclic).Faithful := inferInstance

omit [HasFiniteBiproducts E] in
/-- The essential image of the functor on all complexes is detected on terms. -/
theorem ambient_essImage_iff [i.Full] [i.Faithful] (K : CochainComplex A ℤ) :
    (ambient i).essImage K ↔ ∀ n, i.essImage (K.X n) := by
  constructor
  · rintro ⟨L, ⟨e⟩⟩ n
    exact ⟨L.X n, ⟨(HomologicalComplex.eval A _ n).mapIso e⟩⟩
  · intro h
    let fi := Functor.FullyFaithful.ofFullyFaithful (F := i)
    let e (n : ℤ) := (h n).getIso
    let L : CochainComplex E ℤ :=
      { X := fun n => (h n).witness
        d := fun n m => fi.preimage ((e n).hom ≫ K.d n m ≫ (e m).inv)
        shape := by
          intro n m hnm
          apply i.map_injective
          rw [fi.map_preimage, i.map_zero, K.shape _ _ hnm]
          simp
        d_comp_d' := by
          intro n m l _ _
          apply i.map_injective
          simp [Functor.map_comp, fi.map_preimage, e] }
    refine ⟨L, ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩⟩
    intro n m _
    change (e n).hom ≫ K.d n m = i.map (fi.preimage _) ≫ (e m).hom
    rw [fi.map_preimage]
    simp

omit [HasFiniteBiproducts E] in
/-- A complex in the degreewise image lifts with its support and acyclicity. -/
theorem inclusion_essImage_iff [i.Full] [i.Faithful] (K : CochainComplex A ℤ) :
    (inclusion i window acyclic).essImage K ↔
      (∀ n, i.essImage (K.X n)) ∧ support window K ∧ (acyclic = true → K.Acyclic) := by
  constructor
  · rintro ⟨L, ⟨e⟩⟩
    exact ⟨(ambient_essImage_iff K).mp ⟨L.obj, ⟨e⟩⟩,
      support_of_iso e ((support_map_iff L.obj).mpr L.property.1),
      fun h => acyclic_of_iso e (L.property.2 h)⟩
  · rintro ⟨ht, hs, ha⟩
    obtain ⟨L, ⟨e⟩⟩ := (ambient_essImage_iff K).mpr ht
    exact ⟨⟨L, (support_map_iff L).mp (support_of_iso e.symm hs),
      fun h => acyclic_of_iso e.symm (ha h)⟩, ⟨e⟩⟩

/-- The prescribed degreewise conflations are detected by ambient short exactness. -/
theorem conflation_iff (h : Embedding D i) (S : ShortComplex (ComplexCategory i window acyclic)) :
    conflations D S ↔ (S.map (inclusion i window acyclic)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  exact forall_congr' (fun n => h.exact_iff _)


private theorem support_of_terms {K L M : CochainComplex A ℤ}
    (h : ∀ n, IsZero (K.X n) → IsZero (L.X n) → IsZero (M.X n))
    (hK : support window K) (hL : support window L) : support window M := by
  cases window with
  | some ab => exact fun n hn => h n (hK n hn) (hL n hn)
  | none =>
    obtain ⟨a, b, h₁⟩ := hK
    obtain ⟨c, d, h₂⟩ := hL
    refine ⟨min a c, max b d, fun n hn => h n (h₁ n ?_) (h₂ n ?_)⟩
    · exact hn.imp (fun h => lt_of_lt_of_le h (min_le_left _ _))
        (fun h => lt_of_le_of_lt (le_max_left _ _) h)
    · exact hn.imp (fun h => lt_of_lt_of_le h (min_le_right _ _))
        (fun h => lt_of_le_of_lt (le_max_right _ _) h)

private theorem quasiIso_of_acyclic {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (hK : K.Acyclic) (hL : L.Acyclic) : QuasiIso f :=
  ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap f n).mpr
    ((hK n).isZero_homology.isIso (hL n).isZero_homology _)⟩

private theorem quasiIso_f_of_acyclic {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (hQ : S.X₃.Acyclic) : QuasiIso S.f := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap S.f n).mpr ?_⟩
  have hm : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n - 1) n (by simp [ComplexShape.up_Rel])).mono_g
      ((hQ (n - 1)).isZero_homology.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f ((hQ n).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable [i.Full] [i.Faithful]

local notation "G" => inclusion i window acyclic

private theorem image_extension (h : Embedding D i) {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (h₁ : (G).essImage S.X₁) (h₃ : (G).essImage S.X₃) :
    (G).essImage S.X₂ := by
  obtain ⟨ht₁, hs₁, ha₁⟩ := (inclusion_essImage_iff S.X₁).mp h₁
  obtain ⟨ht₃, hs₃, ha₃⟩ := (inclusion_essImage_iff S.X₃).mp h₃
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS
  let _ := h.extensionClosed
  exact (inclusion_essImage_iff S.X₂).mpr
    ⟨fun n => i.essImage.prop_X₂_of_shortExact (hd n) (ht₁ n) (ht₃ n),
      support_of_terms (fun n => (hd n).exact.isZero_of_both_isZero) hs₁ hs₃,
      fun ha => hS.acyclic_X₂ (ha₁ ha) (ha₃ ha)⟩

omit [HasFiniteBiproducts E] in
private theorem image_right {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (h₁ : (G).essImage S.X₁) (h₂ : (G).essImage S.X₂)
    (ht₃ : ∀ n, i.essImage (S.X₃.X n)) : (G).essImage S.X₃ := by
  obtain ⟨_, hs₁, ha₁⟩ := (inclusion_essImage_iff S.X₁).mp h₁
  obtain ⟨_, hs₂, ha₂⟩ := (inclusion_essImage_iff S.X₂).mp h₂
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS
  refine (inclusion_essImage_iff S.X₃).mpr ⟨ht₃, support_of_terms ?_ hs₁ hs₂,
    fun ha => hS.acyclic_X₃ (quasiIso_of_acyclic S.f (ha₁ ha) (ha₂ ha))⟩
  intro n _ hz
  have := (hd n).epi_g
  exact IsZero.of_epi_eq_zero ((S.map (HomologicalComplex.eval A _ n)).g) (hz.eq_of_src _ _)

omit [HasFiniteBiproducts E] in
private theorem image_left {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (h₂ : (G).essImage S.X₂) (h₃ : (G).essImage S.X₃)
    (ht₁ : ∀ n, i.essImage (S.X₁.X n)) : (G).essImage S.X₁ := by
  obtain ⟨_, hs₂, ha₂⟩ := (inclusion_essImage_iff S.X₂).mp h₂
  obtain ⟨_, hs₃, ha₃⟩ := (inclusion_essImage_iff S.X₃).mp h₃
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS
  refine (inclusion_essImage_iff S.X₁).mpr ⟨ht₁, support_of_terms ?_ hs₂ hs₃,
    fun ha => hS.acyclic_X₁ (quasiIso_of_acyclic S.g (ha₂ ha) (ha₃ ha))⟩
  intro n hz _
  have := (hd n).mono_f
  exact IsZero.of_mono_eq_zero ((S.map (HomologicalComplex.eval A _ n)).f)
    (hz.eq_of_tgt _ _)

section Lift

variable {C B : Type*} [Category* C] [Preadditive C] [Category* B] [Abelian B]
  {F : C ⥤ B} [F.Additive] [F.Full] [F.Faithful]

private theorem lift_right {P : ShortComplex C → Prop}
    (hP : ∀ T, P T ↔ (T.map F).ShortExact) {X Y : C} (f : X ⟶ Y)
    {Z : B} {g : F.obj Y ⟶ Z} {wfg : F.map f ≫ g = 0}
    (h : (ShortComplex.mk (F.map f) g wfg).ShortExact) (hZ : F.essImage Z) :
    ExactStructureData.IsFirstLeg P f := by
  obtain ⟨W, ⟨e⟩⟩ := hZ
  let gg := F.preimage (g ≫ e.inv)
  have hh : f ≫ gg = 0 := F.map_injective (by simp [gg, ← Category.assoc, wfg])
  refine ⟨W, gg, hh, (hP _).mpr (ShortComplex.shortExact_of_iso ?_ h)⟩
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp [gg])

private theorem lift_left {P : ShortComplex C → Prop}
    (hP : ∀ T, P T ↔ (T.map F).ShortExact) {Y Z : C} (g : Y ⟶ Z)
    {X : B} {f : X ⟶ F.obj Y} {wfg : f ≫ F.map g = 0}
    (h : (ShortComplex.mk f (F.map g) wfg).ShortExact) (hX : F.essImage X) :
    ExactStructureData.IsSecondLeg P g := by
  obtain ⟨W, ⟨e⟩⟩ := hX
  let ff := F.preimage (e.hom ≫ f)
  have hh : ff ≫ g = 0 := F.map_injective (by simp [ff, Category.assoc, wfg])
  refine ⟨W, ff, hh, (hP _).mpr (ShortComplex.shortExact_of_iso ?_ h)⟩
  exact ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) (by simp [ff]) (by simp)

private theorem shortExact_of_mono_cokernel {B : Type*} [Category* B] [Abelian B]
    {X Y : B} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact := by
  have hh := (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).exact_and_epi_g_iff_g_is_cokernel.mpr ⟨cokernelIsCokernel f⟩
  exact ShortComplex.ShortExact.mk' hh.1 inferInstance hh.2

private theorem shortExact_of_epi_kernel {B : Type*} [Category* B] [Abelian B]
    {X Y : B} (g : X ⟶ Y) [Epi g] :
    (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact := by
  have hh := (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).exact_and_mono_f_iff_f_is_kernel.mpr ⟨kernelIsKernel g⟩
  exact ShortComplex.ShortExact.mk' hh.1 hh.2 inferInstance

end Lift


omit [HasFiniteBiproducts E] [i.Full] [i.Faithful] in
private theorem mem_image_obj (X : ComplexCategory i window acyclic) : (G).essImage ((G).obj X) :=
  ⟨X, ⟨Iso.refl _⟩⟩

/-- Degreewise admissible monomorphisms have a quotient in the same category. -/
theorem cofibrations_iff (h : Embedding D i) {X Y : ComplexCategory i window acyclic} (f : X ⟶ Y) :
    cofibrations D f ↔ ExactStructureData.IsFirstLeg (conflations D) f := by
  constructor
  · intro hf
    have hm : Mono ((G).map f) := HomologicalComplex.mono_of_mono_f _ fun n => by
      obtain ⟨Q, q, hq, hc⟩ := hf n
      exact ((h.exact_iff (ShortComplex.mk _ q hq)).mp hc).mono_f
    let S := ShortComplex.mk ((G).map f) (cokernel.π ((G).map f)) (cokernel.condition _)
    have hS : S.ShortExact := shortExact_of_mono_cokernel _
    have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS
    apply lift_right (conflation_iff h) f hS
    refine image_right hS (mem_image_obj X) (mem_image_obj Y) (fun n => ?_)
    obtain ⟨Q, q, hq, hc⟩ := hf n
    have hQ := (h.exact_iff (ShortComplex.mk _ q hq)).mp hc
    exact ⟨Q, ⟨IsColimit.coconePointUniqueUpToIso hQ.gIsCokernel (hd n).gIsCokernel⟩⟩
  · rintro ⟨Q, q, hq, hc⟩ n
    exact D.admissibleMono_f (hc n)

/-- Degreewise admissible epimorphisms have a kernel in the same category. -/
theorem deflations_iff (h : Embedding D i) {X Y : ComplexCategory i window acyclic} (f : X ⟶ Y) :
    deflations D f ↔ ExactStructureData.IsSecondLeg (conflations D) f := by
  constructor
  · intro hf
    have he : Epi ((G).map f) := HomologicalComplex.epi_of_epi_f _ fun n => by
      obtain ⟨K, k, hk, hc⟩ := hf n
      exact ((h.exact_iff (ShortComplex.mk k _ hk)).mp hc).epi_g
    let S := ShortComplex.mk (kernel.ι ((G).map f)) ((G).map f) (kernel.condition _)
    have hS : S.ShortExact := shortExact_of_epi_kernel _
    have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS
    apply lift_left (conflation_iff h) f hS
    refine image_left hS (mem_image_obj X) (mem_image_obj Y) (fun n => ?_)
    obtain ⟨K, k, hk, hc⟩ := hf n
    have hK := (h.exact_iff (ShortComplex.mk k _ hk)).mp hc
    exact ⟨K, ⟨IsLimit.conePointUniqueUpToIso hK.fIsKernel (hd n).fIsKernel⟩⟩
  · rintro ⟨K, k, hk, hc⟩ n
    exact D.admissibleEpi_g (hc n)

omit [i.Full] [i.Faithful] in
private theorem cofibrations_comp {X Y Z : ComplexCategory i window acyclic}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : cofibrations D f) (hg : cofibrations D g) :
    cofibrations D (f ≫ g) := fun n => D.admissibleMono_comp (hf n) (hg n)

omit [i.Full] [i.Faithful] in
private theorem deflations_comp {X Y Z : ComplexCategory i window acyclic}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : deflations D f) (hg : deflations D g) :
    deflations D (f ≫ g) := fun n => D.admissibleEpi_comp (hf n) (hg n)

omit [i.Full] [i.Faithful] in
private theorem cofibrations_of_iso {X Y : ComplexCategory i window acyclic}
    (f : X ⟶ Y) [IsIso f] : cofibrations D f := by
  intro n
  let F := (objects i window acyclic).ι ⋙ HomologicalComplex.eval E (ComplexShape.up ℤ) n
  exact D.admissibleMono_of_iso (D.admissibleMono_id (F.obj X))
    (Iso.refl _) (F.mapIso (asIso f)) (by change 𝟙 _ ≫ F.map f = 𝟙 _ ≫ F.map f; rfl)

private theorem cofibrations_from_zero (h : Embedding D i)
    {X Y : ComplexCategory i window acyclic} (hX : IsZero X) (f : X ⟶ Y) :
    cofibrations D f := by
  have hZ := (G).map_isZero hX
  let S := ShortComplex.mk ((G).map f) (𝟙 ((G).obj Y)) (by simpa using hZ.eq_of_src ((G).map f) 0)
  have hS : S.ShortExact := ShortComplex.Splitting.shortExact
    { r := 0
      s := 𝟙 _
      f_r := hZ.eq_of_src _ _
      s_g := by simp [S]
      id := by simp [S] }
  exact (cofibrations_iff h f).mpr (lift_right (conflation_iff h) f hS (mem_image_obj Y))

/-- An admissible pushout exists in the specified complex category and is an
ambient pushout. Its new leg is a degreewise admissible monomorphism. -/
theorem exists_pushout (h : Embedding D i) {U V X : ComplexCategory i window acyclic}
    {j : U ⟶ V} (hj : cofibrations D j) (f : U ⟶ X) :
    ∃ (P : ComplexCategory i window acyclic) (a : V ⟶ P) (b : X ⟶ P),
      IsPushout ((G).map j) ((G).map f) ((G).map a) ((G).map b) ∧ cofibrations D b := by
  obtain ⟨Q, q, hz, hq⟩ := (cofibrations_iff h j).mp hj
  let S := (ShortComplex.mk j q hz).map (G)
  let T := S.push ((G).map f)
  have hT : T.ShortExact := ((conflation_iff h _).mp hq).push ((G).map f)
  obtain ⟨P, ⟨e⟩⟩ := image_extension h hT (mem_image_obj X) (mem_image_obj Q)
  let a := (G).preimage (pushout.inl S.f ((G).map f) ≫ e.inv)
  let b := (G).preimage (T.f ≫ e.inv)
  have hb : (G).map b = T.f ≫ e.inv := (G).map_preimage _
  have ha : (G).map a = pushout.inl S.f ((G).map f) ≫ e.inv := (G).map_preimage _
  refine ⟨P, a, b, ?_, (cofibrations_iff h b).mpr ?_⟩
  · exact (IsPushout.of_hasPushout S.f ((G).map f)).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) e.symm (by simp [S]) (by simp)
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.id_comp] using ha.symm)
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.id_comp, T, ShortComplex.push_f]
        using hb.symm)
  · have hz' : (G).map b ≫ (e.hom ≫ T.g) = 0 := by rw [hb]; simpa only [Category.assoc, Iso.inv_hom_id_assoc] using T.zero
    have hT' : (ShortComplex.mk ((G).map b) (e.hom ≫ T.g) hz').ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := T) (Iso.refl _) e.symm (Iso.refl _)
          (by simpa only [Iso.refl_hom, Category.id_comp, Iso.symm_hom] using hb)
          (by simp)) hT
    exact lift_right (conflation_iff h) b hT' (mem_image_obj Q)

/-- An admissible pullback exists in the specified complex category and is an
ambient pullback. Its new leg is a degreewise admissible epimorphism. -/
theorem exists_pullback (h : Embedding D i) {U V X : ComplexCategory i window acyclic}
    {q : U ⟶ V} (hq : deflations D q) (f : X ⟶ V) :
    ∃ (P : ComplexCategory i window acyclic) (a : P ⟶ U) (b : P ⟶ X),
      IsPullback ((G).map a) ((G).map b) ((G).map q) ((G).map f) ∧ deflations D b := by
  obtain ⟨K, k, hz, hk⟩ := (deflations_iff h q).mp hq
  let S := (ShortComplex.mk k q hz).map (G)
  let T := S.pull ((G).map f)
  have hT : T.ShortExact := ((conflation_iff h _).mp hk).pull ((G).map f)
  obtain ⟨P, ⟨e⟩⟩ := image_extension h hT (mem_image_obj K) (mem_image_obj X)
  let a : P ⟶ U := (G).preimage (e.hom ≫ pullback.snd ((G).map f) S.g)
  let b : P ⟶ X := (G).preimage (e.hom ≫ T.g)
  have ha : (G).map a = e.hom ≫ pullback.snd ((G).map f) S.g := (G).map_preimage _
  have hb : (G).map b = e.hom ≫ T.g := (G).map_preimage _
  refine ⟨P, a, b, ?_, (deflations_iff h b).mpr ?_⟩
  · exact ((IsPullback.of_hasPullback ((G).map f) S.g).flip).of_iso e.symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ha, Iso.inv_hom_id_assoc])
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, hb, Iso.inv_hom_id_assoc,
        T, ShortComplex.pull_g])
      (by simp [S]) (by simp)
  · have hz' : (T.f ≫ e.inv) ≫ (G).map b = 0 := by rw [hb]; simpa only [Category.assoc, Iso.inv_hom_id_assoc] using T.zero
    have hT' : (ShortComplex.mk (T.f ≫ e.inv) ((G).map b) hz').ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := T) (Iso.refl _) e.symm (Iso.refl _)
          (by simp) (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, hb,
            Iso.inv_hom_id_assoc])) hT
    exact lift_left (conflation_iff h) b hT' (mem_image_obj K)


private theorem mapped_pushout_and_cofibration (h : Embedding D i)
    {U V X P : ComplexCategory i window acyclic} {j : U ⟶ V} {f : U ⟶ X}
    {a : V ⟶ P} {b : X ⟶ P} (hs : IsPushout j f a b) (hj : cofibrations D j) :
    IsPushout ((G).map j) ((G).map f) ((G).map a) ((G).map b) ∧ cofibrations D b := by
  obtain ⟨Q, a', b', hs', hb'⟩ := exists_pushout h hj f
  let e := (hs'.of_map_of_faithful (G)).isoIsPushout V X hs
  have ha : a' ≫ e.hom = a :=
    (hs'.of_map_of_faithful (G)).inl_isoIsPushout_hom _ _ hs
  have hb : b' ≫ e.hom = b :=
    (hs'.of_map_of_faithful (G)).inr_isoIsPushout_hom _ _ hs
  refine ⟨hs'.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ((G).mapIso e)
    (by simp) (by simp) ?_ ?_, ?_⟩
  · simpa only [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp]
      using (G).congr_map ha
  · simpa only [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp]
      using (G).congr_map hb
  · rw [← hb]
    exact cofibrations_comp hb' (cofibrations_of_iso e.hom)

/-- Pushouts along cofibrations are preserved by the embedding. -/
theorem map_pushout (h : Embedding D i)
    {U V X P : ComplexCategory i window acyclic} {j : U ⟶ V} {f : U ⟶ X}
    {a : V ⟶ P} {b : X ⟶ P} (hs : IsPushout j f a b) (hj : cofibrations D j) :
    IsPushout ((G).map j) ((G).map f) ((G).map a) ((G).map b) :=
  (mapped_pushout_and_cofibration h hs hj).1

private theorem hasPushout_of_cofibration (h : Embedding D i)
    {U V X : ComplexCategory i window acyclic} {j : U ⟶ V} (hj : cofibrations D j) (f : U ⟶ X) :
    HasPushout j f := by
  obtain ⟨P, a, b, sq, _⟩ := exists_pushout h hj f
  exact (sq.of_map_of_faithful (G)).hasPushout

/-- The complex categories have finite biproducts. -/
theorem hasFiniteBiproducts (h : Embedding D i) :
    HasFiniteBiproducts (ComplexCategory i window acyclic) := by
  let _ : HasBinaryCoproducts (ComplexCategory i window acyclic) := by
    constructor
    intro F
    let X := F.obj ⟨WalkingPair.left⟩
    let Y := F.obj ⟨WalkingPair.right⟩
    let _ := hasPushout_of_cofibration h
      (cofibrations_from_zero h (isZero_zero _) (0 : 0 ⟶ X)) (0 : 0 ⟶ Y)
    have sq := IsPushout.of_hasPushout (0 : 0 ⟶ X) (0 : 0 ⟶ Y)
    let _ : HasBinaryCoproduct X Y := ⟨⟨_, isCoproductOfIsInitialIsPushout _ _ _ _
      HasZeroObject.zeroIsInitial sq.isColimit⟩⟩
    exact hasColimit_of_iso (diagramIsoPair F)
  let _ := hasFiniteCoproducts_of_has_binary_and_initial (C := ComplexCategory i window acyclic)
  exact HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The exact structure given by degreewise conflations. -/
noncomputable def exactStructure (h : Embedding D i) :
    letI := hasFiniteBiproducts (window := window) (acyclic := acyclic) h
    ExactStructure (ComplexCategory i window acyclic) := by
  letI := hasFiniteBiproducts (window := window) (acyclic := acyclic) h
  refine
    { IsConflation := conflations D
      isKernel := fun {S} hs => ?_
      isCokernel := fun {S} hs => ?_
      conflation_of_iso := fun {S T} e hs => ?_
      admissibleMono_id := fun X => (cofibrations_iff h _).mp (cofibrations_of_iso (𝟙 X))
      admissibleEpi_id := fun X => (deflations_iff h _).mp (fun n => D.admissibleEpi_id (X.obj.X n))
      admissibleMono_comp := fun {_ _ _ f g} hf hg => (cofibrations_iff h _).mp
        (cofibrations_comp ((cofibrations_iff h f).mpr hf) ((cofibrations_iff h g).mpr hg))
      admissibleEpi_comp := fun {_ _ _ f g} hf hg => (deflations_iff h _).mp
        (deflations_comp ((deflations_iff h f).mpr hf) ((deflations_iff h g).mpr hg))
      admissibleMono_pushout := fun {_ _ _ j} hj f => ?_
      admissibleEpi_pullback := fun {_ _ _ q} hq f => ?_ }
  · refine ⟨isLimitOfReflects (G) ((isLimitMapConeForkEquiv' (G) S.zero).symm ?_)⟩
    exact ((conflation_iff h S).mp hs).fIsKernel
  · refine ⟨isColimitOfReflects (G) ((isColimitMapCoconeCoforkEquiv' (G) S.zero).symm ?_)⟩
    exact ((conflation_iff h S).mp hs).gIsCokernel
  · exact (conflation_iff h T).mpr (ShortComplex.shortExact_of_iso
      ((G).mapShortComplex.mapIso e) ((conflation_iff h S).mp hs))
  · obtain ⟨P, a, b, sq, hb⟩ := exists_pushout h ((cofibrations_iff h j).mpr hj) f
    exact ⟨P, a, b, sq.of_map_of_faithful (G), (cofibrations_iff h b).mp hb⟩
  · obtain ⟨P, a, b, sq, hb⟩ := exists_pullback h ((deflations_iff h q).mpr hq) f
    exact ⟨P, a, b, sq.of_map_of_faithful (G), (deflations_iff h b).mp hb⟩

private theorem quasiIso_biprod_map {K L K' L' : CochainComplex A ℤ} {f : K ⟶ K'} {g : L ⟶ L'}
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (biprod.map f g) := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  let H := HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n
  let _ : H.Additive := inferInstanceAs
    ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).Additive)
  let _ : PreservesFiniteBiproducts H := H.preservesFiniteBiproductsOfAdditive
  let _ : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have hf' : IsIso (H.map f) := (quasiIsoAt_iff_isIso_homologyMap f n).mp inferInstance
  have hg' : IsIso (H.map g) := (quasiIsoAt_iff_isIso_homologyMap g n).mp inferInstance
  have hh : H.map (biprod.map f g) ≫ (H.mapBiprod K' L').hom =
      (H.mapBiprod K L).hom ≫ biprod.map (H.map f) (H.map g) := by
    apply biprod.hom_ext <;> simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, biprod.lift_snd,
      biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← H.map_comp]
  change IsIso (H.map (biprod.map f g))
  have : IsIso (biprod.map (H.map f) (H.map g)) :=
    (biprod.mapIso (asIso (H.map f)) (asIso (H.map g))).isIso_hom
  have : IsIso (H.map (biprod.map f g) ≫ (H.mapBiprod K' L').hom) := hh ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (H.mapBiprod K' L').hom

private theorem shortExact_of_pushout {U V X P : CochainComplex A ℤ}
    {i : U ⟶ V} {f : U ⟶ X} {j : V ⟶ P} {k : X ⟶ P} (sq : IsPushout i f j k) [Mono i] :
    sq.shortComplex.ShortExact := by
  have h := sq.shortComplex.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨sq.isColimitCokernelCofork⟩
  have hm : Mono (biprod.lift i (-f)) := mono_of_mono_fac (biprod.lift_fst i (-f))
  exact ShortComplex.ShortExact.mk' h.1 hm h.2

/-- The gluing axiom for ambient quasi-isomorphisms. -/
theorem quasiIso_of_pushout_comparison
    {U V X P U' V' X' P' : CochainComplex A ℤ}
    {i : U ⟶ V} {f : U ⟶ X} {j : V ⟶ P} {k : X ⟶ P}
    {i' : U' ⟶ V'} {f' : U' ⟶ X'} {j' : V' ⟶ P'} {k' : X' ⟶ P'}
    (sq : IsPushout i f j k) (sq' : IsPushout i' f' j' k') [Mono i] [Mono i']
    {a : U ⟶ U'} {b : V ⟶ V'} {x : X ⟶ X'} {p : P ⟶ P'}
    (hb : i ≫ b = a ≫ i') (hx : f ≫ x = a ≫ f')
    (hj : j ≫ p = b ≫ j') (hk : k ≫ p = x ≫ k')
    (ha : QuasiIso a) (hv : QuasiIso b) (hw : QuasiIso x) : QuasiIso p := by
  let φ : sq.shortComplex ⟶ sq'.shortComplex :=
    { τ₁ := a
      τ₂ := biprod.map b x
      τ₃ := p
      comm₁₂ := by
        dsimp [CommSq.shortComplex]
        apply biprod.hom_ext
        · simpa using hb.symm
        · simpa using congrArg Neg.neg hx.symm
      comm₂₃ := by
        dsimp [CommSq.shortComplex]
        apply biprod.hom_ext'
        · simpa using hj.symm
        · simpa using hk.symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (shortExact_of_pushout sq) (shortExact_of_pushout sq') ha (quasiIso_biprod_map hv hw)

private theorem iso_gluing
    {C : Type*} [Category* C] {U V X P U' V' X' P' : C}
    {i : U ⟶ V} {f : U ⟶ X} {j : V ⟶ P} {k : X ⟶ P}
    {i' : U' ⟶ V'} {f' : U' ⟶ X'} {j' : V' ⟶ P'} {k' : X' ⟶ P'}
    (sq : IsPushout i f j k) (sq' : IsPushout i' f' j' k')
    {a : U ⟶ U'} {b : V ⟶ V'} {x : X ⟶ X'} {p : P ⟶ P'}
    [IsIso a] [IsIso b] [IsIso x]
    (hb : i ≫ b = a ≫ i') (hx : f ≫ x = a ≫ f')
    (hj : j ≫ p = b ≫ j') (hk : k ≫ p = x ≫ k') : IsIso p := by
  have s : IsPushout i f (b ≫ j') (x ≫ k') :=
    sq'.of_iso' (asIso a) (asIso b) (asIso x) (Iso.refl _) hb.symm hx.symm (by simp) (by simp)
  have eq : p = (sq.isoIsPushout V X s).hom := by
    apply sq.hom_ext
    · rw [hj, sq.inl_isoIsPushout_hom]
    · rw [hk, sq.inr_isoIsPushout_hom]
  rw [eq]
  infer_instance

private theorem mono_map_cofibration (h : Embedding D i)
    {X Y : ComplexCategory i window acyclic} {f : X ⟶ Y} (hf : cofibrations D f) :
    Mono ((G).map f) := by
  obtain ⟨Q, q, hz, hs⟩ := (cofibrations_iff h f).mp hf
  exact ((conflation_iff h (ShortComplex.mk f q hz)).mp hs).mono_f

/-- The Waldhausen structure with isomorphisms as weak equivalences. -/
noncomputable def waldhausenIso (h : Embedding D i) :
    Waldhausen.WaldhausenCategory (ComplexCategory i window acyclic) where
  zero := 0
  zeroIsZero := isZero_zero _
  cofibrations := cofibrations D
  weakEquivalences := v
  cofibrations_comp := ⟨fun _ _ => cofibrations_comp⟩
  weakEquivalences_comp := inferInstanceAs (MorphismProperty.isomorphisms _).IsStableUnderComposition
  isomorphisms_le_cofibrations := fun _ _ f hf => by
    have : IsIso f := hf
    exact cofibrations_of_iso f
  isomorphisms_le_weakEquivalences := le_rfl
  cofibration_from_zero := fun _ f => cofibrations_from_zero h (isZero_zero _) f
  hasPushout := fun _ f hj => hasPushout_of_cofibration h hj f
  cofibration_of_isPushout := fun sq hj => (mapped_pushout_and_cofibration h sq hj).2
  gluing := fun sq sq' _ _ _ hb hx _ _ ha hv hw => by
    have : IsIso _ := ha
    have : IsIso _ := hv
    have : IsIso _ := hw
    exact iso_gluing sq sq' hb hx (sq.inl_desc _ _ _) (sq.inr_desc _ _ _)

/-- The Waldhausen structure with ambient quasi-isomorphisms as weak equivalences. -/
noncomputable def waldhausenQuasiIso (h : Embedding D i) :
    Waldhausen.WaldhausenCategory (ComplexCategory i window acyclic) :=
  { waldhausenIso h with
    weakEquivalences := w
    weakEquivalences_comp := ⟨fun f g hf hg => by
      change QuasiIso ((G).map f) at hf
      change QuasiIso ((G).map g) at hg
      change QuasiIso ((G).map (f ≫ g))
      rw [Functor.map_comp]
      infer_instance⟩
    isomorphisms_le_weakEquivalences := fun _ _ f hf => by
      have : IsIso f := hf
      change QuasiIso ((G).map f)
      infer_instance
    gluing := fun sq sq' _ _ _ hb hx hi hi' ha hv hw => by
      have hm := mono_map_cofibration h hi
      have hm' := mono_map_cofibration h hi'
      apply quasiIso_of_pushout_comparison (map_pushout h sq hi) (map_pushout h sq' hi')
        _ _ _ _ ha hv hw
      · simpa only [Functor.map_comp] using (G).congr_map hb
      · simpa only [Functor.map_comp] using (G).congr_map hx
      · rw [← Functor.map_comp, ← Functor.map_comp, sq.inl_desc]
      · rw [← Functor.map_comp, ← Functor.map_comp, sq.inr_desc] }


private theorem pushout_of_cokernel {C : Type*} [Category* C] [HasZeroMorphisms C]
    {U V Q Z : C} {f : U ⟶ V} {q : V ⟶ Q} {hz : f ≫ q = 0}
    (hQ : IsColimit (CokernelCofork.ofπ q hz)) (hZ : IsZero Z)
    (a : U ⟶ Z) (b : Z ⟶ Q) : IsPushout f a q b := by
  have hz' (s : PushoutCocone f a) : f ≫ s.inl = 0 :=
    s.condition.trans ((congrArg (fun t : U ⟶ Z => t ≫ s.inr) (hZ.eq_of_tgt a 0)).trans zero_comp)
  let lift (s : PushoutCocone f a) := CokernelCofork.IsColimit.desc' hQ s.inl (hz' s)
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (hz.trans (show a ≫ b = 0 by rw [hZ.eq_of_tgt a 0, zero_comp]).symm) (fun s => (lift s).val)
    (fun s => (lift s).property) (fun _ => hZ.eq_of_src _ _)
    (fun s m hm _ => Cofork.IsColimit.hom_ext hQ (hm.trans (lift s).property.symm)))

private noncomputable def cokernel_of_pushout {C : Type*} [Category* C] [HasZeroMorphisms C]
    {U V Q Z : C} {f : U ⟶ V} {q : V ⟶ Q} {a : U ⟶ Z} {b : Z ⟶ Q}
    (sq : IsPushout f a q b) (hZ : IsZero Z) {hz : f ≫ q = 0} :
    IsColimit (CokernelCofork.ofπ q hz) := by
  refine CokernelCofork.IsColimit.ofπ q hz
    (fun g hg => sq.desc g 0 (by simpa using hg)) (fun g hg => sq.inl_desc g 0 _) ?_
  intro Y g hg k hk
  exact sq.hom_ext (hk.trans (sq.inl_desc g 0 _).symm) (hZ.eq_of_src _ _)

/-- Cofibration sequences in either weak equivalence structure are the degreewise
conflations. -/
theorem cofibrationSequence_iff (h : Embedding D i)
    (W : Waldhausen.WaldhausenStructure (ComplexCategory i window acyclic))
    (hW : W.cofibrations = cofibrations D)
    {U V Q : ComplexCategory i window acyclic} {f : U ⟶ V} {q : V ⟶ Q}
    (hz : f ≫ q = 0) :
    Waldhausen.IsCofibrationSequence W f q ↔
    conflations D (ShortComplex.mk f q hz) := by
  constructor
  · rintro ⟨hf, sq⟩
    rw [hW] at hf
    let S := (ShortComplex.mk f q hz).map (G)
    have hm := mono_map_cofibration h hf
    have hQ := S.exact_and_epi_g_iff_g_is_cokernel.mpr
      ⟨cokernel_of_pushout (map_pushout h sq hf) ((G).map_isZero W.zeroIsZero)⟩
    exact (conflation_iff h _).mpr (ShortComplex.ShortExact.mk' hQ.1 hm hQ.2)
  · intro hs
    let S := ShortComplex.mk f q hz
    have hf : cofibrations D f := (cofibrations_iff h f).mpr ⟨Q, q, hz, hs⟩
    have hQ : IsColimit (CokernelCofork.ofπ q hz) :=
      isColimitOfReflects (G) ((isColimitMapCoconeCoforkEquiv' (G) hz).symm
        ((conflation_iff h S).mp hs).gIsCokernel)
    exact ⟨hW.symm ▸ hf, pushout_of_cokernel hQ W.zeroIsZero _ _⟩

/-- A cofibration is an ambient quasi-isomorphism exactly when its quotient
in a cofibration sequence has zero ambient cohomology. -/
theorem quasiIso_iff_acyclic_quotient (h : Embedding D i)
    (W : Waldhausen.WaldhausenStructure (ComplexCategory i window acyclic))
    (hW : W.cofibrations = cofibrations D)
    {U V Q : ComplexCategory i window acyclic} {f : U ⟶ V} {q : V ⟶ Q}
    (hsq : Waldhausen.IsCofibrationSequence W f q) :
    w f ↔ ((G).obj Q).Acyclic := by
  have hz : f ≫ q = 0 := hsq.2.w.trans
    (by
      rw [W.zeroIsZero.eq_of_src (W.zeroIsZero.to_ Q) 0, comp_zero])
  have hs := (conflation_iff h _).mp ((cofibrationSequence_iff h W hW hz).mp hsq)
  exact ⟨hs.acyclic_X₃, quasiIso_f_of_acyclic hs⟩

omit [HasFiniteBiproducts E] [i.Full] [i.Faithful] in
/-- Every chain map of ambient acyclic complexes is an ambient quasi-isomorphism. -/
theorem weakEquivalence_of_acyclic {X Y : ComplexCategory i window true} (f : X ⟶ Y) :
    w f :=
  quasiIso_of_acyclic _ (X.property.2 rfl) (Y.property.2 rfl)

omit [i.Full] [i.Faithful] in
/-- In the embedding of the paper, termwise ambient epimorphisms are deflations. -/
theorem deflations_iff_epi (h : Embedding D i)
    {X Y : ComplexCategory i window acyclic} (f : X ⟶ Y) :
    deflations D f ↔ ∀ n : ℤ, Epi (((G).map f).f n) := by
  constructor
  · intro hf n
    obtain ⟨K, k, hk, hc⟩ := hf n
    exact ((h.exact_iff (ShortComplex.mk k _ hk)).mp hc).epi_g
  · exact fun hf n => h.admissibleEpi_of_epi _ (hf n)


instance single_additive (n : ℤ) (hn : containsDegree window n) :
    (single i window n hn).Additive where
  map_add {X Y} f g := by
    apply (objects i window false).ι.map_injective
    exact (HomologicalComplex.single E (ComplexShape.up ℤ) n).map_add

instance evaluation_additive (n : ℤ) : (evaluation i window acyclic n).Additive :=
  inferInstanceAs (((objects i window acyclic).ι ⋙
    HomologicalComplex.eval E (ComplexShape.up ℤ) n).Additive)

omit [i.Full] [i.Faithful] in
theorem single_conflation (h : Embedding D i) (n : ℤ) (hn : containsDegree window n)
    {S : ShortComplex E} (hS : D.IsConflation S) :
    conflations D (S.map (single i window n hn)) := by
  intro m
  let F := HomologicalComplex.single E (ComplexShape.up ℤ) n ⋙
    HomologicalComplex.eval E (ComplexShape.up ℤ) m
  change D.IsConflation (S.map F)
  by_cases hm : m = n
  · subst m
    exact D.conflation_of_iso
      (S.mapNatIso (HomologicalComplex.singleCompEvalIsoSelf E (ComplexShape.up ℤ) n).symm) hS
  · apply (h.exact_iff (S.map F)).mpr
    have hz (X : E) : IsZero (i.obj (F.obj X)) :=
      i.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n X m hm)
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂))
      ((hz S.X₁).mono _) ((hz S.X₃).epi _)

omit [i.Full] [i.Faithful] in
/-- Single-degree embeddings are exact for the degreewise exact structure. -/
theorem single_isExact (h : Embedding D i) (n : ℤ) (hn : containsDegree window n)
    [HasFiniteBiproducts (ComplexCategory i window false)]
    (e : ExactStructure (ComplexCategory i window false)) (he : e.IsConflation = conflations D) :
    D.IsExactFunctor e (single i window n hn) :=
  ⟨inferInstance, fun {_S} hs => he.symm ▸ single_conflation h n hn hs⟩

omit [i.Full] [i.Faithful] in
/-- Term evaluation is exact for the degreewise exact structure. -/
theorem evaluation_isExact (n : ℤ) [HasFiniteBiproducts (ComplexCategory i window acyclic)]
    (e : ExactStructure (ComplexCategory i window acyclic)) (he : e.IsConflation = conflations D) :
    e.IsExactFunctor D (evaluation i window acyclic n) :=
  ⟨inferInstance, fun {S} hs => (he ▸ hs : conflations D S) n⟩

omit [i.Full] [i.Faithful] in
/-- Single-degree embeddings preserve pushouts of arbitrary spans that have a pushout. -/
theorem single_map_pushout (n : ℤ) (hn : containsDegree window n)
    {U V X P : E} {f : U ⟶ V} {g : U ⟶ X} {j : V ⟶ P} {k : X ⟶ P}
    (sq : IsPushout f g j k) :
    IsPushout ((single i window n hn).map f) ((single i window n hn).map g)
      ((single i window n hn).map j) ((single i window n hn).map k) := by
  refine IsPushout.of_map_of_faithful (objects i window false).ι ?_
  exact (HomologicalComplex.single E (ComplexShape.up ℤ) n).map_isPushout sq


/-- The degree embedding is Waldhausen exact from the admissible mono and
isomorphism model of the original exact category. -/
theorem single_isWaldhausenExact (h : Embedding D i) (n : ℤ) (hn : containsDegree window n)
    (W : Waldhausen.WaldhausenStructure E)
    (hC : W.cofibrations = fun _ _ f => D.AdmissibleMono f)
    (hV : W.weakEquivalences = MorphismProperty.isomorphisms E)
    (V : Waldhausen.WaldhausenStructure (ComplexCategory i window false))
    (hVcof : V.cofibrations = cofibrations D) :
    Waldhausen.IsExact W V (single i window n hn) := by
  let F := single i window n hn
  refine ⟨F.map_isZero W.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hC] at hf
    obtain ⟨Z, q, hz, hc⟩ := hf
    rw [hVcof]
    exact (cofibrations_iff h (F.map f)).mpr
      ⟨F.obj Z, F.map q, (ShortComplex.mk f q hz |>.map F).zero, single_conflation h n hn hc⟩
  · intro X Y f hf
    rw [hV] at hf
    have : IsIso f := hf
    exact V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro U V X P j f a b _ hs
    exact single_map_pushout n hn hs

omit [i.Full] [i.Faithful] in
/-- Ambient acyclicity is extension closed for the degreewise exact structure. -/
theorem acyclic_of_conflation (h : Embedding D i)
    (S : ShortComplex (ComplexCategory i window acyclic)) (hS : conflations D S)
    (h₁ : ((G).obj S.X₁).Acyclic) (h₃ : ((G).obj S.X₃).Acyclic) :
    ((G).obj S.X₂).Acyclic :=
  ((conflation_iff h S).mp hS).acyclic_X₂ h₁ h₃

end KTheoryFoundations.BoundedComplexes

namespace KTheoryFoundations.BoundedComplexes

open Specs.C10Complexes

theorem structures : Structures := by
  intro E _ _ _ A _ _ D i h window acyclic
  let _ := h.additive
  let _ := h.full
  let _ := h.faithful
  exact ⟨hasFiniteBiproducts h, exactStructure h, waldhausenIso h, waldhausenQuasiIso h,
    rfl, rfl, rfl, rfl, rfl⟩

theorem compareConflations : Conflations := by
  intro E _ _ _ A _ _ D i h window acyclic
  let _ := h.additive
  exact conflation_iff h

theorem admissibleLegs : AdmissibleLegs := by
  intro E _ _ _ A _ _ D i h window acyclic X Y f
  let _ := h.additive
  let _ := h.full
  let _ := h.faithful
  exact ⟨cofibrations_iff h f, deflations_iff h f, deflations_iff_epi h f⟩

theorem pushoutsAndPullbacks : PushoutsAndPullbacks := by
  intro E _ _ _ A _ _ D i h window acyclic
  let _ := h.additive
  let _ := h.full
  let _ := h.faithful
  exact ⟨fun f hf => exists_pushout h hf f, fun f hf => exists_pullback h hf f⟩

theorem quotientCriterion : QuotientCriterion := by
  intro E _ _ _ A _ _ D i h window acyclic W hW X Y Q f q hsq
  let _ := h.additive
  let _ := h.full
  let _ := h.faithful
  exact quasiIso_iff_acyclic_quotient h W hW hsq

theorem singleAndEvaluation : SingleAndEvaluation := by
  intro E _ _ _ A _ _ D i h window bip e he n hn
  let _ := h.additive
  let _ := bip
  let _ := h.full
  let _ := h.faithful
  exact ⟨single_isExact h n hn e he, evaluation_isExact n e he⟩

theorem singleWaldhausenExact : SingleWaldhausenExact := by
  intro E _ _ _ A _ _ D i h window n hn W hC hV V hVcof
  let _ := h.additive
  let _ := h.full
  let _ := h.faithful
  exact single_isWaldhausenExact h n hn W hC hV V hVcof

theorem acyclicComplexes : AcyclicComplexes := by
  intro E _ _ _ A _ _ D i h window
  let _ := h.additive
  refine ⟨fun f => weakEquivalence_of_acyclic f, ?_⟩
  intro S hS _F h₁ h₃ n
  exact (acyclic_of_conflation h S hS
    (fun m => (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (h₁ m))
    (fun m => (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (h₃ m)) n).isZero_homology

end KTheoryFoundations.BoundedComplexes
