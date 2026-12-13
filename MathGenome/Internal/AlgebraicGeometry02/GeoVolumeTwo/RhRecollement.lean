import Mathlib.Algebra.Category.ModuleCat.Projective
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhRecollement
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
namespace GeoVolumeTwo.RhRecollement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {K : X} {I : U} {A : V} (s : A ⟶ atZero.obj (push.obj I)) {n : ℤ}

def unpack (z : Cochain K (glue I A s) n) : DataAt K I A n :=
  let a := z.comp (Cochain.ofHom (mappingCocone.fst (diff I A s))) (add_zero n)
  let b := z.comp (mappingCocone.snd (diff I A s)) (show n + -1 = n-1 by omega)
  (Cochain.mk fun p q h => (oj.homEquiv _ _).symm
      (a.v p q h ≫ (biprod.fst : push.obj I ⊞ sky.obj A ⟶ _).f q),
   Cochain.mk fun p q h => (pt.homEquiv _ _).symm
      (a.v p q h ≫ (biprod.snd : push.obj I ⊞ sky.obj A ⟶ _).f q),
   Cochain.mk fun p q h => (pt.homEquiv _ _).symm (b.v p q h))

lemma unpack_pack (t : DataAt K I A n) : unpack s (pack K I A s n t) = t := by
  simp only [unpack, pack, mappingCocone.liftCochain_comp_fst, mappingCocone.liftCochain_comp_snd]
  refine Prod.ext (Cochain.ext _ _ ?_) (Prod.ext (Cochain.ext _ _ ?_) (Cochain.ext _ _ ?_))
  · intro p q h
    simp [Recollement.pair, Preadditive.add_comp, Category.assoc]
  · intro p q h
    simp [Recollement.pair, Preadditive.add_comp, Category.assoc]
  · intro p q h
    simp [witness]

private lemma sum_components (M N : X) (q : ℤ) :
    (biprod.fst : M ⊞ N ⟶ M).f q ≫ (biprod.inl : M ⟶ M ⊞ N).f q +
    (biprod.snd : M ⊞ N ⟶ N).f q ≫ (biprod.inr : N ⟶ M ⊞ N).f q = 𝟙 _ := by
  rw [← comp_f, ← comp_f, ← add_f_apply, biprod.total, id_f]

lemma pack_unpack (z : Cochain K (glue I A s) n) : pack K I A s n (unpack s z) = z := by
  apply Cochain.ext
  intro p q h
  have expand (f : K.X p ⟶ (glue I A s).X q) :
      f = (f ≫ (mappingCocone.fst (diff I A s)).f q) ≫
          (mappingCocone.inl (diff I A s)).v q q (add_zero q) +
        (f ≫ (mappingCocone.snd (diff I A s)).v q (q + -1) rfl) ≫
          (mappingCocone.inr (diff I A s)).1.v (q + -1) q (by omega) := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, mappingCocone.id_X, Category.comp_id]
  refine (expand _).trans (Eq.trans ?_ (expand (z.v p q h)).symm)
  simp only [pack, mappingCocone.liftCochain_v_fst_f, mappingCocone.liftCochain_v_snd_v,
    Recollement.pair, witness, unpack, Cochain.mk_v, Equiv.apply_symm_apply,
    Cochain.comp_v (n₁ := n) (n₂ := -1) _ _ _ p q _ h rfl,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rw [Category.assoc _ ((biprod.fst : push.obj I ⊞ sky.obj A ⟶ _).f q), Category.assoc _ ((biprod.snd : push.obj I ⊞ sky.obj A ⟶ _).f q),
    ← Preadditive.comp_add, sum_components, Category.comp_id]
end

theorem mappings : Specs.GeoVolumeTwo.RhRecollement.mappings := by
  intro K I A s n
  exact ⟨⟨Function.LeftInverse.injective (unpack_pack s),
    Function.RightInverse.surjective (pack_unpack s)⟩,
    fun t => mappingCocone.δ_liftCochain _ _ _ _ _ rfl⟩


open DerivedCategory

theorem represent {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K L : CochainComplex C ℤ} [L.IsKInjective] (f : Q.obj K ⟶ Q.obj L) :
    ∃ g : K ⟶ L, Q.map g = f := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e := quotientCompQhIso C
  obtain ⟨a,ha⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) L).surjective
    (e.hom.app K ≫ f ≫ e.inv.app L)
  obtain ⟨g,rfl⟩ := q.map_surjective a
  refine ⟨g, ?_⟩
  have h : Qh.map (q.map g) ≫ e.hom.app L = e.hom.app K ≫ Q.map g := e.hom.naturality g
  rw [ha, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  exact (cancel_epi (e.hom.app K)).mp h.symm

theorem vector_injective (M : Vec) : Injective M where
  factors g f h := by
    obtain ⟨r,hr⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp h))
    refine ⟨ModuleCat.ofHom r ≫ g, ?_⟩
    have e : f ≫ ModuleCat.ofHom r = 𝟙 _ := ModuleCat.hom_ext hr
    rw [← Category.assoc, e, Category.id_comp]

lemma double_injective {Y Z : Vec} (d : Y ⟶ Z) : CochainComplex.IsKInjective (double d step) := by
  have : CochainComplex.IsStrictlyGE (double d step) (-1) := by
    rw [isStrictlyGE_iff]
    intro i hi
    exact isZero_double_X _ _ _ (by omega) (by omega)
  have : ∀ n, Injective ((double d step).X n) := fun _ => vector_injective _
  exact isKInjective_of_injective _ (-1)

def hIso (A : V) (n : ℤ) : HV (Q.obj A) n ≅ A.homology n :=
  (homologyFunctorFactors Vec n).app A

lemma hZero (A : V) (n : ℤ) (h : IsZero (A.X n)) : IsZero (A.homology n) :=
  IsZero.of_epi (A.homologyπ n) (IsZero.of_mono (A.iCycles n) h)

lemma monoNegative {A C : V} (s : A ⟶ C)
    (h : ∀ n, n < 0 → IsZero (HV (Q.obj (mappingCocone s)) n)) (n : ℤ) (hn : n < 0) :
    Mono ((DerivedCategory.homologyFunctor Vec n).map (Q.map s)) :=
  (HomologySequence.mono_homologyMap_mor₂_iff _ (mappingCocone_triangle_distinguished s) n).mpr
    ((h n hn).eq_of_src _ _)

lemma vecProjective (M : Vec) : Projective M := by
  change Projective (ModuleCat.of ℂ M)
  infer_instance
attribute [local instance] vecProjective

def reps (A : V) (n : ℤ) : A.homology n ⟶ A.cycles n :=
  Projective.factorThru (𝟙 _) (A.homologyπ n)

def inc (A : V) (n : ℤ) := reps A n ≫ A.iCycles n

def fromH (A : V) : double (0 : A.homology (-1) ⟶ A.homology 0) step ⟶ A :=
  mkHomFromDouble step (by decide) (inc A (-1)) (inc A 0)
    (by simp [inc]) (by intros; simp [inc])

lemma zeroDiff {Y Z : Vec} (i j : ℤ) : (double (0 : Y ⟶ Z) step).d i j = 0 := by
  by_cases hi : i = -1
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [double_d _ step (by decide)]
    exact double_d_eq_zero₁ _ _ _ _ hj
  exact double_d_eq_zero₀ _ _ _ _ hi

lemma isoAt {A B : V} (a : B ⟶ A) (n : ℤ) (e : B.X n ≅ A.homology n)
    (hf : a.f n = e.hom ≫ inc A n) (hz : ∀ i j, B.d i j = 0) :
    QuasiIsoAt a n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hi := B.isIso_iCycles n _ rfl (hz _ _)
  have hp := B.isIso_homologyπ _ n rfl (hz _ _)
  have h : cyclesMap a n = B.iCycles n ≫ e.hom ≫ reps A n := by
    apply (cancel_mono (A.iCycles n)).mp
    rw [cyclesMap_i, hf]
    simp [inc]
  have hh : B.homologyπ n ≫ homologyMap a n = B.iCycles n ≫ e.hom := by
    rw [homologyπ_naturality, h]
    simp [reps]
  have : IsIso (B.homologyπ n ≫ homologyMap a n) := by rw [hh]; infer_instance
  exact IsIso.of_isIso_comp_left (B.homologyπ n) _

lemma fromH_quasi (A : V) (h : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (HV (Q.obj A) n)) :
    QuasiIso (fromH A) := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = -1
  · subst n
    exact isoAt _ _ (doubleXIso₀ _ step) (by simp [fromH]) zeroDiff
  by_cases hn' : n = 0
  · subst n
    exact isoAt _ _ (doubleXIso₁ _ step (by decide)) (by simp [fromH]) zeroDiff
  rw [quasiIsoAt_iff_exactAt _ _ ((exactAt_iff_isZero_homology _ _).mpr
    (hZero _ _ (isZero_double_X _ _ _ hn hn'))), exactAt_iff_isZero_homology]
  exact (h n hn hn').of_iso (hIso A n).symm

lemma monoAt {Y Z : Vec} {B : V} (b : double (0 : Y ⟶ Z) step ⟶ B)
    (h : Mono ((DerivedCategory.homologyFunctor Vec (-1)).map (Q.map b))) :
    Mono (b.f (-1)) := by
  let D : V := double (0 : Y ⟶ Z) step
  have hi := D.isIso_iCycles (-1) _ rfl (zeroDiff _ _)
  have hp := D.isIso_homologyπ _ (-1) rfl (zeroDiff _ _)
  have hm : Mono (homologyMap b (-1)) := by
    have eq := DerivedCategory.homologyFunctorFactors_hom_naturality b (-1)
    rw [← IsIso.inv_comp_eq] at eq
    rw [← eq]
    infer_instance
  have hc : Mono (cyclesMap b (-1)) := mono_of_mono_fac (homologyπ_naturality b (-1)).symm
  have hm' : Mono (D.iCycles (-1) ≫ b.f (-1)) := by
    rw [← cyclesMap_i b]
    infer_instance
  have eq : inv (D.iCycles (-1)) ≫ (D.iCycles (-1) ≫ b.f (-1)) = b.f (-1) := by simp
  exact eq ▸ (inferInstance : Mono (inv (D.iCycles (-1)) ≫ (D.iCycles (-1) ≫ b.f (-1))))

theorem twoTerm : Specs.GeoVolumeTwo.RhRecollement.twoTerm := by
  intro A C s W T e fin pos neg
  have van : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (HV (Q.obj A) n) := by
    intro n h k
    by_cases hn : 0 < n
    · exact pos n hn
    have := monoNegative s neg n (by omega)
    apply IsZero.of_mono ((DerivedCategory.homologyFunctor Vec n).map (Q.map s))
    exact (hZero _ n (isZero_double_X _ _ _ h k)).of_iso
      (((DerivedCategory.homologyFunctor Vec n).mapIso e) ≪≫ hIso (cell T) n)
  have fd (n : ℤ) : FiniteDimensional ℂ (A.homology n) := by
    have := fin n
    exact FiniteDimensional.of_surjective (hIso A n).hom.hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have ha := fromH_quasi A van
  have : CochainComplex.IsKInjective (cell T) := double_injective _
  obtain ⟨b,hb⟩ := represent (Q.map (fromH A ≫ s) ≫ e.hom)
  refine ⟨_,_,fd (-1),fd 0,0,fromH A,b,ha,hb.symm,?_⟩
  have hm : Mono (b.f (-1)) := by
    apply monoAt
    rw [hb, Q.map_comp, Functor.map_comp, Functor.map_comp]
    have := monoNegative s neg (-1) (by decide)
    infer_instance
  intro x _ hx
  have h := (ModuleCat.mono_iff_injective (b.f (-1))).mp hm (hx.trans (map_zero _).symm)
  exact (ModuleCat.mono_iff_injective (doubleXIso₀ _ step).inv).mp inferInstance
    (h.trans (map_zero _).symm)


open Opposite TopologicalSpace

instance stalkLim {T : TopCat.{0}} (x : T) : PreservesFiniteLimits (stalk x) := by
  unfold stalk
  infer_instance
instance stalkColim {T : TopCat.{0}} (x : T) : PreservesFiniteColimits (stalk x) := by
  unfold stalk
  infer_instance

def supported (F : Sh Line) : Submodule ℂ (Sec F ⊤) where
  carrier := {s | ∀ U : Opens Line, origin ∉ U → restrict F (show U ≤ ⊤ from le_top) s = 0}
  zero_mem' := by intro U h; exact map_zero _
  add_mem' := by intro x y hx hy U h; rw [map_add, hx U h, hy U h, add_zero]
  smul_mem' := by intro a x hx U h; rw [map_smul, hx U h, smul_zero]

def supp : Sh Line ⥤ Vec where
  obj F := ModuleCat.of ℂ (supported F)
  map {F G} f := ModuleCat.ofHom (((f.hom.app (op ⊤)).hom.comp (supported F).subtype).codRestrict
    (supported G) (by
      intro x U h
      change restrict G (show U ≤ ⊤ from le_top) (f.hom.app (op ⊤) x.val) = 0
      rw [← ConcreteCategory.comp_apply, ← f.hom.naturality, ConcreteCategory.comp_apply]
      exact (congrArg (f.hom.app (op U)) (x.property U h)).trans (map_zero _)))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

instance : supp.Additive := ⟨by intros; ext x; rfl⟩

abbrev suppC := supp.mapHomologicalComplex (ComplexShape.up ℤ)

lemma costalkRep {P : D Line} {A : DV} (h : HasCostalk origin P A) :
    ∃ I : X, I.IsKInjective ∧ Nonempty (Q.obj I ≅ P) ∧ Nonempty (Q.obj (suppC.obj I) ≅ A) := by
  obtain ⟨I,hi,hp,C,⟨hc⟩,e,inj,im,comm⟩ := h
  let f (n : ℤ) := (e n).codRestrict (supported (I.X n))
    (fun x => (im n _).mp ⟨x,rfl⟩)
  have bij (n : ℤ) : Function.Bijective (f n) := by
    constructor
    · intro x y h
      exact inj n (congrArg Subtype.val h)
    intro y
    obtain ⟨x,hx⟩ := (im n y.val).mpr y.property
    exact ⟨x,Subtype.ext hx⟩
  let g : C ≅ suppC.obj I := Hom.isoOfComponents
    (fun n => (LinearEquiv.ofBijective (f n) (bij n)).toModuleIso) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (comm i j x).symm)
  exact ⟨I,hi,hp,⟨Q.mapIso g.symm ≪≫ hc⟩⟩

theorem uniqueness : Specs.GeoVolumeTwo.RhRecollement.uniqueness := by
  intro P A B
  constructor
  · rintro ⟨K,⟨k⟩,⟨a⟩⟩ ⟨L,⟨l⟩,⟨b⟩⟩
    exact ⟨a.symm ≪≫ (S.mapDerivedCategoryFactors.app K).symm ≪≫
      S.mapDerivedCategory.mapIso (k ≪≫ l.symm) ≪≫ S.mapDerivedCategoryFactors.app L ≪≫ b⟩
  intro h k
  obtain ⟨I,hi,⟨i⟩,⟨a⟩⟩ := costalkRep h
  obtain ⟨J,hj,⟨j⟩,⟨b⟩⟩ := costalkRep k
  obtain ⟨f,hf⟩ := represent (i ≪≫ j.symm).hom
  have hq : QuasiIso f := (isIso_Q_map_iff_quasiIso _ f).mp (by rw [hf]; infer_instance)
  have : QuasiIso (suppC.map f) := homotopyEquivalences_le_quasiIso _ _ _
    (supp.homotopyEquivalences_mapHomologicalComplex_map f
      ((CochainComplex.IsKInjective.quasiIso_iff f).mp hq))
  exact ⟨a.symm ≪≫ asIso (Q.map (suppC.map f)) ≪≫ b⟩

section
variable (K : V) (hk : K.Acyclic)
include hk in
lemma splitCycles (i j : ℤ) (h : i+1 = j) :
    ∃ t : K.cycles j ⟶ K.X i, t ≫ K.toCycles i j = 𝟙 _ := by
  have ep : Epi (K.toCycles i j) := by
    have e : (ComplexShape.up ℤ).prev j = i := by simp; omega
    subst i
    exact ((K.exactAt_iff _).mp (hk j)).epi_toCycles
  exact ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩

def sectionC (i j : ℤ) (h : i+1 = j) := (splitCycles K hk i j h).choose

def projC (i : ℤ) : K.X i ⟶ K.cycles i :=
  K.liftCycles (𝟙 _ - K.toCycles i (i+1) ≫ sectionC K hk i (i+1) rfl) (i+1) (by simp)
    (by
      rw [Preadditive.sub_comp, Category.id_comp, ← K.toCycles_i i (i+1), Category.assoc,
        ← Category.assoc (sectionC _ _ _ _ _), sectionC, (splitCycles K hk i (i+1) rfl).choose_spec,
        Category.id_comp, sub_self])

lemma projC_left (i : ℤ) : K.iCycles i ≫ projC K hk i = 𝟙 _ := by
  apply (cancel_mono (K.iCycles i)).mp
  have hz : K.iCycles i ≫ K.toCycles i (i+1) = 0 := by
    rw [← cancel_mono (K.iCycles (i+1))]
    simp
  unfold projC
  rw [Category.assoc, liftCycles_i, Preadditive.comp_sub, ← Category.assoc, hz, zero_comp, sub_zero, Category.comp_id, Category.id_comp]

def contraction : Cochain K K (-1) :=
  Cochain.mk fun i j h => projC K hk i ≫ sectionC K hk j i (by omega)

def contract : Homotopy (𝟙 K) 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨contraction K hk, by
    apply Cochain.ext₀
    intro p
    rw [Cochain.ofHom_zero, add_zero, δ_v (-1) 0 (by decide) _ p p (add_zero p) (p-1) (p+1) rfl rfl]
    simp only [Cochain.ofHom_v, id_f, Int.negOnePow_zero,
      one_smul, contraction, Cochain.mk_v]
    have left : sectionC K hk (p-1) p (by omega) ≫ K.d (p-1) p = K.iCycles p := by
      rw [← K.toCycles_i, ← Category.assoc, sectionC, (splitCycles K hk _ _ _).choose_spec, Category.id_comp]; omega
    rw [Category.assoc, left, ← K.toCycles_i p (p+1), Category.assoc,
      ← Category.assoc (K.iCycles (p+1)), projC_left, Category.id_comp]
    simp [projC]⟩
end

lemma allVec (A : V) : A.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    have h := (contract K hK).compRight f
    simp only [Category.id_comp, zero_comp] at h
    exact ⟨h⟩

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
local notation "mc" => Functor.mapHomologicalComplex
def transpose {K : CochainComplex C ℤ} {I : CochainComplex D ℤ}
    (f : (mc F (.up ℤ)).obj K ⟶ I) : K ⟶ (mc G (.up ℤ)).obj I where
  f n := adj.homEquiv _ _ (f.f n)
  comm' i j _ := by
    change _ ≫ G.map _ = _
    rw [← adj.homEquiv_naturality_right, f.comm]
    exact adj.homEquiv_naturality_left _ _

include adj in
lemma rightKI [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (I : CochainComplex D ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((mc G (.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hk := by
    let L := mc F (.up ℤ)
    let R := mc G (.up ℤ)
    let g : L.obj K ⟶ I :=
      { f := fun n => (adj.homEquiv _ _).symm (f.f n)
        comm' := by
          intro i j _
          change _ = F.map _ ≫ _
          rw [← adj.homEquiv_naturality_left_symm, ← f.comm]
          exact (adj.homEquiv_naturality_right_symm _ _).symm }
    have hl : (L.obj K).Acyclic := fun i => ((K.exactAt_iff i).mp (hk i)).map F
    let η : K ⟶ R.obj (L.obj K) := transpose adj (𝟙 (L.obj K))
    have he : η ≫ R.map g = f := by
      ext n
      change adj.homEquiv _ _ (𝟙 _) ≫ G.map ((adj.homEquiv _ _).symm _) = _
      rw [← adj.homEquiv_naturality_right, Category.id_comp, Equiv.apply_symm_apply]
    have h := (G.mapHomotopy (IsKInjective.homotopyZero g hl)).compLeft η
    rw [he, Functor.map_zero, comp_zero] at h
    exact ⟨h⟩

lemma sumKI (A B : CochainComplex C ℤ) [A.IsKInjective] [B.IsKInjective] :
    CochainComplex.IsKInjective (A ⊞ B) where
  nonempty_homotopy_zero {K} f h := by
    have t := ((IsKInjective.homotopyZero (f ≫ biprod.fst) h).compRight
      (biprod.inl : A ⟶ A ⊞ B)).add ((IsKInjective.homotopyZero (f ≫ biprod.snd) h).compRight
        (biprod.inr : B ⟶ A ⊞ B))
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
      Category.comp_id, zero_comp, zero_comp, add_zero] at t
    exact ⟨t⟩

lemma fiberKI {A B : CochainComplex C ℤ} [A.IsKInjective] [B.IsKInjective] (f : A ⟶ B) :
    (mappingCocone f).IsKInjective := by
  have : (mappingCone f).IsKInjective := by
    rw [isKInjective_iff_rightOrthogonal]
    exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₃
      _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (IsKInjective.rightOrthogonal A) (IsKInjective.rightOrthogonal B)
  unfold mappingCocone
  infer_instance
end

theorem openEmb : Topology.IsOpenEmbedding RH.j :=
  (isOpen_ne_fun (continuous_id : Continuous (id : ℂ → ℂ)) (continuous_const (y := (0 : ℂ)))).isOpenEmbedding_subtypeVal

lemma pullLimitsAux {Y Z : TopCat.{0}} {f : Y ⟶ Z} (h : Topology.IsOpenEmbedding f) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback Vec f) := by
  have := h.functor_isContinuous
  have adj := CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous h.functor Vec
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)
  have hlim : PreservesLimitsOfSize.{0,0} (h.sheafPullback Vec) := adj.rightAdjoint_preservesLimits
  have hf : PreservesFiniteLimits (h.sheafPullback Vec) := hlim.preservesFiniteLimits
  exact preservesFiniteLimits_of_natIso (h.sheafPullbackIso Vec).symm

instance pullLim : PreservesFiniteLimits openPull := pullLimitsAux openEmb

instance pullAdd : openPull.Additive := oj.left_adjoint_additive

lemma glueKI (I : U) [I.IsKInjective] (A : V) (s : A ⟶ atZero.obj (push.obj I)) :
    (glue I A s).IsKInjective := by
  have h : CochainComplex.IsKInjective (push.obj I) := rightKI oj I
  have h' (B : V) : CochainComplex.IsKInjective (sky.obj B) := by
    have := allVec B
    exact rightKI pt B
  have := sumKI (push.obj I) (sky.obj A)
  exact fiberKI (diff I A s)


open scoped Classical
lemma skyOff (M : Vec) (U : Opens Line) (h : origin ∉ U) :
    IsZero ((Zp.obj M).obj.obj (op U)) := by
  change IsZero (if origin ∈ U then M else terminal Vec)
  rw [ite_eq_right h]
  exact terminalIsTerminal.isZero

def topSky (M : Vec) : (Zp.obj M).obj.obj (op ⊤) ≅ M :=
  eqToIso (ite_eq_left (show origin ∈ (⊤ : Opens Line) from trivial))

def suppSky (M : Vec) : supp.obj (Zp.obj M) ≅ M :=
  let l : supp.obj (Zp.obj M) ⟶ (Zp.obj M).obj.obj (op ⊤) :=
    ModuleCat.ofHom (supported (Zp.obj M)).subtype
  have : IsIso l := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨Subtype.val_injective, fun x => ⟨⟨x,?_⟩,rfl⟩⟩
    intro U h
    rw [(skyOff M U h).eq_of_tgt (restrict (Zp.obj M) _) 0]
    rfl
  asIso l ≪≫ topSky M

lemma suppSky_nat {M N : Vec} (f : M ⟶ N) :
    supp.map (Zp.map f) ≫ (suppSky N).hom = (suppSky M).hom ≫ f := by
  have h : (Zp.map f).hom.app (op ⊤) ≫ (topSky N).hom = (topSky M).hom ≫ f := by
    change (SkyscraperPresheafFunctor.map' origin f).app (op ⊤) ≫ _ = _
    rw [SkyscraperPresheafFunctor.map'_app, dite_eq_left (show origin ∈ (⊤ : Opens Line) from trivial)]
    simp [topSky]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom h (x : supported (Zp.obj M)).val

def supportSkyIso (A : V) : suppC.obj (sky.obj A) ≅ A :=
  Hom.isoOfComponents (fun i => suppSky (A.X i)) (fun i j _ => (suppSky_nat (A.d i j)).symm)

lemma supportSky_nat {A B : V} (f : A ⟶ B) :
    suppC.map (sky.map f) ≫ (supportSkyIso B).hom = (supportSkyIso A).hom ≫ f := by
  ext i : 1
  exact suppSky_nat (f.f i)

def punctured : Opens Line := ⟨{z | z ≠ origin}, isOpen_ne_fun continuous_id continuous_const⟩

lemma supportPush (M : Sh OpenLine) : IsZero (supp.obj (J.obj M)) := by
  have he : IsIso ((Opens.map RH.j).map (homOfLE (show punctured ≤ ⊤ from le_top))) := by
    have eq : (Opens.map RH.j).obj punctured = (Opens.map RH.j).obj ⊤ := by
      ext x
      exact iff_of_true x.property trivial
    rw [Subsingleton.elim ((Opens.map RH.j).map _) (eqToHom eq)]
    infer_instance
  have hm : Mono (restrict (J.obj M) (show punctured ≤ ⊤ from le_top)) := by
    change Mono (M.obj.map ((Opens.map RH.j).map (homOfLE (show punctured ≤ ⊤ from le_top))).op)
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((ModuleCat.mono_iff_injective _).mp hm
    (((x : supported (J.obj M)).property punctured (fun h => h rfl)).trans (map_zero _).symm))

lemma suppPushZero (I : U) : IsZero (suppC.obj (push.obj I)) := by
  rw [IsZero.iff_id_eq_zero]
  ext n : 1
  exact (supportPush (I.X n)).eq_of_src _ _

def coneCongr {A B C D : V} (f : A ⟶ B) (g : C ⟶ D) (a : A ≅ C) (b : B ≅ D)
    (h : f ≫ b.hom = a.hom ≫ g) : mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g a.hom b.hom h
  inv := mappingCone.map g f a.inv b.inv (by rw [← cancel_epi a.hom, ← reassoc_of% h]; simp)
  hom_inv_id := by rw [← mappingCone.map_comp]; simp [mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp [mappingCone.map_id]

def supportBiprod (I : U) (A : V) :
    suppC.obj (push.obj I ⊞ sky.obj A) ≅ suppC.obj (sky.obj A) where
  hom := suppC.map biprod.snd
  inv := suppC.map biprod.inr
  inv_hom_id := by simp [← Functor.map_comp]
  hom_inv_id := by
    have h := congrArg suppC.map (biprod.total (X := push.obj I) (Y := sky.obj A))
    rw [Functor.map_add, suppC.map_id, Functor.map_comp,
      (suppPushZero I).eq_of_tgt (suppC.map biprod.fst) 0, zero_comp, zero_add,
      Functor.map_comp] at h
    exact h

def supportGlue (I : U) (A : V) (s : A ⟶ atZero.obj (push.obj I)) :
    suppC.obj (glue I A s) ≅ mappingCocone s := by
  let e := supportBiprod I A ≪≫ supportSkyIso A
  let b := -(supportSkyIso (atZero.obj (push.obj I)))
  have h : suppC.map (diff I A s) ≫ b.hom = e.hom ≫ s := by
    apply (cancel_epi (supportBiprod I A).inv).mp
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc (supportBiprod I A).hom, Iso.inv_hom_id_assoc]
    change suppC.map biprod.inr ≫ _ = _
    rw [← Functor.map_comp_assoc, diff, biprod.inr_desc, Functor.map_neg]
    simp [b, supportSky_nat]
  exact (suppC.commShiftIso (-1 : ℤ)).app (mappingCone (diff I A s)) ≪≫
    (CategoryTheory.shiftFunctor V (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso _ supp ≪≫ coneCongr _ s e b h)

lemma supportedCostalk (I : X) (h : I.IsKInjective) (B : DV) (e : Q.obj (suppC.obj I) ≅ B) :
    HasCostalk origin (Q.obj I) B := by
  refine ⟨I,h,⟨Iso.refl _⟩,suppC.obj I,⟨e⟩,fun i => (supported (I.X i)).subtype,
    fun i => Subtype.val_injective,?_,fun _ _ _ => rfl⟩
  intro i x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem costalk : Specs.GeoVolumeTwo.RhRecollement.costalk := by
  intro I hi A s
  have h := glueKI I A s
  exact ⟨h,supportedCostalk _ h _ (Q.mapIso (supportGlue I A s))⟩


def naiveAux {Y Z : TopCat.{0}} {f : Y ⟶ Z} (h : Topology.IsOpenEmbedding f) :
    h.sheafPullback Vec ⊣ TopCat.Sheaf.pushforward Vec f := by
  have := h.functor_isContinuous
  exact h.isOpenMap.adjunction.sheafPushforwardContinuous (E := Vec) _ _

abbrev naive : openEmb.sheafPullback Vec ⊣ J := naiveAux openEmb

lemma counitIso (M : Sh OpenLine) : IsIso (oj.counit.app M) := by
  have : IsIso (naive.counit.app M) := by
    have hi := (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology OpenLine) Vec).reflectsIsomorphisms
    rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf (Opens.grothendieckTopology OpenLine) Vec)]
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro W
    change IsIso (M.obj.map (openEmb.isOpenMap.adjunction.unit.app W.unop).op)
    have e : (Opens.map RH.j).obj (openEmb.functor.obj W.unop) = W.unop := by
      ext x
      change RH.j x ∈ RH.j '' (W.unop : Set OpenLine) ↔ _
      constructor
      · rintro ⟨y,hy,he⟩; exact openEmb.injective he ▸ hy
      · exact fun hx => ⟨x,hx,rfl⟩
    have : IsIso (openEmb.isOpenMap.adjunction.unit.app W.unop) := by
      rw [Subsingleton.elim (openEmb.isOpenMap.adjunction.unit.app W.unop) (eqToHom e.symm)]
      infer_instance
    infer_instance
  rw [← Adjunction.leftAdjointUniq_hom_app_counit oj naive]
  infer_instance

lemma skyResZero (M : Vec) : IsZero (openPull.obj (Zp.obj M)) := by
  apply IsZero.of_iso _ ((openEmb.sheafPullbackIso Vec).app _)
  rw [IsZero.iff_id_eq_zero]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply (skyOff M (openEmb.functor.obj W.unop) ?_).eq_of_src
  rintro ⟨x,_,hx⟩
  exact x.property hx


section
variable {D : Type*} [Category* D] [Abelian D] (F : Sh Line ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev hF (n : ℤ) := HomologicalComplex.homologyFunctor (Sh Line) (ComplexShape.up ℤ) n ⋙ F

lemma hFiso {K L : X} (g : K ⟶ L) (n : ℤ)
    (hg : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    IsIso ((hF F n).map g) := by
  let a := (K.sc n).mapHomologyIso F
  let b := (L.sc n).mapHomologyIso F
  have eq : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) n ≫ b.hom =
      a.hom ≫ (hF F n).map g :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor _ _ n).map g) F
  rw [← IsIso.inv_comp_eq] at eq
  rw [← eq]
  infer_instance

lemma fiberMono {K L : X} (g : K ⟶ L) (n : ℤ) (epi : Epi ((hF F (n-1)).map g)) :
    Mono ((hF F n).map (mappingCocone.fst g)) := by
  let T := mappingCocone.triangle g
  have ht := mappingCocone_triangle_distinguished g
  apply ((homologyMap_exact₁_of_distTriang T ht (n-1) n).map F).mono_g
  change F.map (homologyδOfTriangle T (n-1) n (by omega)) = 0
  apply (cancel_epi ((hF F (n-1)).map g)).mp
  change F.map (homologyMap T.mor₂ (n-1)) ≫ _ = _
  rw [← F.map_comp, homologyMap_homologyδOfTriangle T ht (n-1) n (by omega), F.map_zero, comp_zero]

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma fiberZero {K L : X} (g : K ⟶ L) (n : ℤ) :
    (hF F n).map (mappingCocone.fst g) ≫ (hF F n).map g = 0 := by
  change F.map _ ≫ F.map _ = 0
  rw [← F.map_comp]
  exact (congrArg F.map (homologyMap_comp_eq_zero_of_distTriang _
    (mappingCocone_triangle_distinguished g) n)).trans (F.map_zero _ _)
end

section
variable {D : Type*} [Category* D] [Abelian D] (F : Sh Line ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma projectionCriterion {A B C P R : X}
    (p : B ⟶ A) (i : A ⟶ B) (q : B ⟶ C) (j : C ⟶ B)
    (total : p ≫ i + q ≫ j = 𝟙 B) (g : B ⟶ R) (f : P ⟶ mappingCocone g)
    (hg : ∀ n, IsIso ((hF F n).map (j ≫ g)))
    (n : ℤ) (hf : IsIso ((hF F n).map (f ≫ mappingCocone.fst g ≫ p))) :
    IsIso ((hF F n).map f) := by
  let H := hF F n
  have he : Epi ((hF F (n-1)).map g) := epi_of_epi_fac
    ((hF F (n-1)).map_comp j g).symm
  have hm := fiberMono F g n he
  let a := mappingCocone.fst g
  have mp : Mono (H.map a ≫ H.map p) := by
    apply Preadditive.mono_of_cancel_zero
    intro Y y hy
    have eq : y ≫ H.map a = ((y ≫ H.map a) ≫ H.map q) ≫ H.map j := by
      have ht := congrArg H.map total
      rw [H.map_add, H.map_comp, H.map_comp, H.map_id] at ht
      have hy' : (y ≫ H.map a) ≫ H.map p = 0 := by rw [Category.assoc, hy]
      calc
        _ = (y ≫ H.map a) ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = _ := by rw [← ht, Preadditive.comp_add, ← Category.assoc, hy', zero_comp,
                      zero_add, Category.assoc _ (H.map q)]
    have z : (y ≫ H.map a) ≫ H.map q = 0 := by
      apply (cancel_mono (H.map (j ≫ g))).mp
      rw [zero_comp, H.map_comp, ← Category.assoc, ← eq, Category.assoc, fiberZero F g]
      simp
    apply (cancel_mono (H.map a)).mp
    rw [eq, z, zero_comp, zero_comp]
  rw [Functor.map_comp, Functor.map_comp] at hf
  have : Epi (H.map a ≫ H.map p) := epi_of_epi_fac
    (rfl : H.map f ≫ (H.map a ≫ H.map p) = _)
  have := isIso_of_mono_of_epi (H.map a ≫ H.map p)
  exact IsIso.of_isIso_comp_right _ (H.map a ≫ H.map p)
end

lemma joint {M N : Sh Line} (f : M ⟶ N) (h : IsIso (openPull.map f)) (k : IsIso (S.map f)) :
    IsIso f := by
  have hn : IsIso ((openEmb.sheafPullback Vec).map f) := by
    have eq := (openEmb.sheafPullbackIso Vec).hom.naturality f
    rw [← IsIso.inv_comp_eq] at eq
    rw [← eq]
    infer_instance
  have loc (W : Opens Line) (hw : W ≤ punctured) : IsIso (f.hom.app (op W)) := by
    have eq : openEmb.functor.obj ((Opens.map RH.j).obj W) = W := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hw hx⟩,hx,rfl⟩
    rw [← eq]
    exact ((sheafToPresheaf (Opens.grothendieckTopology OpenLine) Vec) ⋙
      (evaluation _ _).obj (op ((Opens.map RH.j).obj W))).map_isIso
        ((openEmb.sheafPullback Vec).map f)
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x
  by_cases hx : x = origin
  · subst x; exact k
  have hp : x ∈ punctured := hx
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    obtain ⟨U,hu,mu,u,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq (X := Line) M.obj a hp
    obtain ⟨W,hw,mw,w,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq (X := Line) M.obj b hp
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
    obtain ⟨Y,my,i,j,he⟩ := TopCat.Presheaf.germ_eq (X := Line) N.obj x mu mw _ _ hab
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← f.hom.naturality,
      ← f.hom.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
    have eq := (ConcreteCategory.isIso_iff_bijective _).mp (loc Y (i.le.trans hu)) |>.1 he
    exact (TopCat.Presheaf.germ_res_apply (X := Line) M.obj i x my u).symm.trans
      ((congrArg (TopCat.Presheaf.germ (X := Line) M.obj Y x my) eq).trans (TopCat.Presheaf.germ_res_apply (X := Line) M.obj j x my w))
  · intro y
    obtain ⟨W,hw,mw,w,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq (X := Line) N.obj y hp
    obtain ⟨a,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (loc W hw)).2 w
    exact ⟨TopCat.Presheaf.germ (X := Line) M.obj W x mw a, TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _⟩

lemma unitIso (K : X) : IsIso (atZero.map (unit K)) := by
  have h (n : ℤ) : IsIso ((atZero.map (unit K)).f n) := by
    change IsIso (S.map (pt.unit.app (K.X n)))
    have : IsIso (pt.counit.app (S.obj (K.X n))) :=
      (skyscraperPresheafStalkOfSpecializes origin (S.obj (K.X n)) specializes_rfl).isIso_hom
    have : IsIso (S.map (pt.unit.app (K.X n)) ≫ pt.counit.app _) := by
      erw [pt.left_triangle_components (K.X n)]; infer_instance
    exact IsIso.of_isIso_comp_right _ (pt.counit.app _)
  exact Hom.isIso_of_components _

lemma restrictedTranspose {K : X} {I : U} (v : res.obj K ⟶ I) (hv : QuasiIso v) :
    QuasiIso (res.map (transpose oj v)) := by
  let c : res.obj (push.obj I) ⟶ I :=
    { f := fun n => oj.counit.app (I.X n)
      comm' := by intro i j _; exact (oj.counit.naturality (I.d i j)).symm }
  have h (n : ℤ) : IsIso (c.f n) := counitIso _
  have : IsIso c := Hom.isIso_of_components _
  have e : res.map (transpose oj v) ≫ c = v := by
    ext n : 1
    exact (oj.homEquiv _ _).symm_apply_apply (v.f n)
  rw [← isIso_Q_map_iff_quasiIso]
  have : IsIso (Q.map (res.map (transpose oj v)) ≫ Q.map c) := by
    rw [← Q.map_comp, e]; infer_instance
  exact IsIso.of_isIso_comp_right _ (Q.map c)

lemma resSkyIso {A B : V} (g : sky.obj A ⟶ sky.obj B) : IsIso (res.map g) := by
  have h (n : ℤ) : IsIso ((res.map g).f n) :=
    ⟨⟨0,(skyResZero (A.X n)).eq_of_src _ _,(skyResZero (B.X n)).eq_of_src _ _⟩⟩
  exact Hom.isIso_of_components _

theorem recoverQuasi {K : X} {I : U} (v : res.obj K ⟶ I) (hv : QuasiIso v)
    (f : K ⟶ glue I (atZero.obj K) (atZero.map (transpose oj v)))
    (hf : f ≫ mappingCocone.fst _ = biprod.lift (transpose oj v) (unit K)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply joint
  · apply projectionCriterion openPull biprod.fst biprod.inl biprod.snd biprod.inr
      biprod.total _ f _ n
    · rw [← Category.assoc, hf, biprod.lift_fst]
      exact hFiso openPull _ _ (restrictedTranspose v hv)
    · intro m
      rw [diff, biprod.inr_desc]
      apply hFiso
      have := resSkyIso (-sky.map (atZero.map (transpose oj v)))
      infer_instance
  · apply projectionCriterion S biprod.snd biprod.inr biprod.fst biprod.inl
      (by rw [add_comm, biprod.total]) _ f _ n
    · rw [← Category.assoc, hf, biprod.lift_snd]
      have := unitIso K
      exact hFiso S _ _ (by infer_instance)
    · intro m
      rw [diff, biprod.inl_desc]
      have := unitIso (push.obj I)
      exact hFiso S _ _ (by infer_instance)

theorem recovery : Specs.GeoVolumeTwo.RhRecollement.recovery := by
  rintro P L ⟨_,K,⟨k⟩,⟨e⟩⟩ R
  have := R.inj
  have := R.exact
  obtain ⟨v,hv⟩ := represent (e.hom ≫ Q.map R.aug)
  have qv : QuasiIso v := (isIso_Q_map_iff_quasiIso _ _).mp (by rw [hv]; infer_instance)
  let u := transpose oj v
  let g := diff R.I (atZero.obj K) (atZero.map u)
  let a := biprod.lift u (unit K)
  have z : a ≫ g = 0 := by
    have nat : u ≫ unit (push.obj R.I) = unit K ≫ sky.map (atZero.map u) := by
      ext n : 1
      exact pt.unit.naturality (u.f n)
    unfold a g diff
    rw [biprod.lift_desc, nat, Preadditive.comp_neg, add_neg_cancel]
  let f := mappingCocone.lift g a 0 (by simp [z])
  have hf : f ≫ mappingCocone.fst g = a := mappingCocone.lift_fst _ _ _ _
  exact ⟨K,k,u,v,qv,fun _ => rfl,f,recoverQuasi v qv f hf,hf⟩

/-- Transport the point bounds from the representatives in the definition of
perversity to the representatives constructed by recovery. -/
theorem perverseBounds {P : D Line} (hp : Perverse P) {K : X} (k : Q.obj K ≅ P)
    {I : U} (hi : I.IsKInjective) (u : K ⟶ push.obj I)
    (f : K ⟶ glue I (atZero.obj K) (atZero.map u)) (hf : QuasiIso f) :
    (∀ n, FiniteDimensional ℂ (HV (Q.obj (atZero.obj K)) n)) ∧
    (∀ n, 0 < n → IsZero (HV (Q.obj (atZero.obj K)) n)) ∧
    (∀ n, n < 0 → IsZero (HV (Q.obj (mappingCocone (atZero.map u))) n)) := by
  obtain ⟨_,_,⟨A,hA,fin,pos⟩,⟨B,hB,_,neg⟩⟩ := hp
  have ha : HasStalk origin P (Q.obj (atZero.obj K)) := ⟨K,⟨k⟩,⟨Iso.refl _⟩⟩
  have hb : HasCostalk origin P (Q.obj (mappingCocone (atZero.map u))) := by
    obtain ⟨L,l,⟨e⟩,rest⟩ := (costalk I hi _ (atZero.map u)).2
    exact ⟨L,l,⟨e ≪≫ (asIso (Q.map f)).symm ≪≫ k⟩,rest⟩
  obtain ⟨a⟩ := (uniqueness P _ _).1 ha hA
  obtain ⟨b⟩ := (uniqueness P _ _).2 hb hB
  refine ⟨?_,fun n hn => (pos n hn).of_iso ((DerivedCategory.homologyFunctor Vec n).mapIso a),
    fun n hn => (neg n hn).of_iso ((DerivedCategory.homologyFunctor Vec n).mapIso b)⟩
  intro n
  have := fin n
  let e := (DerivedCategory.homologyFunctor Vec n).mapIso a
  exact FiniteDimensional.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)

/-- The three coordinates of the mapping complex are additive, including
the degree-shifted coordinate for the compatibility homotopy. -/
def coordinates (K : X) (I : U) (A : V) (s : A ⟶ atZero.obj (push.obj I)) (n : ℤ) :
    Cochain K (glue I A s) n ≃+ DataAt K I A n where
  toFun := unpack s
  invFun := pack K I A s n
  left_inv := pack_unpack s
  right_inv := unpack_pack s
  map_add' z w := by
    refine Prod.ext (Cochain.ext _ _ ?_) (Prod.ext (Cochain.ext _ _ ?_) (Cochain.ext _ _ ?_))
    all_goals
      intro p q h
      simp [unpack, Cochain.add_comp, Preadditive.add_comp]

end GeoVolumeTwo.RhRecollement
