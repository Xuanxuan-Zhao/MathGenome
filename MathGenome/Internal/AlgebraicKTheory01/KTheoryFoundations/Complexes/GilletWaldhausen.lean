import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.GilletWaldhausen
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedComplexHomotopy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedComplexLocalization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.IsomorphismAcyclicCycles
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.IsomorphismComplexTerms
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenWaldhausenComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullbackHomotopy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SpectrumDetection
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject Topology unitInterval

universe u v u' v'

namespace KTheoryFoundations.BoundedComplexes

open Specs.GilletWaldhausen Waldhausen.ConnectiveSpectrumSpec

noncomputable section

private theorem finiteProjective_of_epi_split {R : Type u} [Ring R]
    {P Q : ModuleCat.{v} R} [Module.Finite R Q] [Module.Projective R Q]
    (s : P ⟶ Q) (r : Q ⟶ P) (h : s ≫ r = 𝟙 P) :
    Module.Finite R P ∧ Module.Projective R P := by
  have hr : r.hom ∘ s.hom = id := funext fun x => DFunLike.congr_fun
    (ModuleCat.hom_ext_iff.mp h) x
  exact ⟨Module.Finite.of_surjective r.hom (fun x => ⟨s x, congrFun hr x⟩),
    Module.Projective.of_split s.hom r.hom (ModuleCat.hom_ext_iff.mp h)⟩

private theorem projectiveEmbedding_essImage (R : Type u) [Ring R] :
    (projectiveEmbedding.{u,v} R).essImage = Specs.IsFiniteProjective.{u, max u v} R := by
  rw [show projectiveEmbedding.{u,v} R =
    SmallFiniteProjective.comparison.{u,v} R ⋙ Specs.inclusion R from rfl,
    Functor.essImage_comp_of_essSurj]
  ext P
  constructor
  · rintro ⟨Q, ⟨e⟩⟩
    have : Module.Finite Rᵐᵒᵖ ((Specs.inclusion R).obj Q) := Q.property.1
    have : Module.Projective Rᵐᵒᵖ ((Specs.inclusion R).obj Q) := Q.property.2
    exact finiteProjective_of_epi_split e.inv e.hom e.inv_hom_id
  · intro hP
    exact ⟨⟨P, hP⟩, ⟨Iso.refl P⟩⟩

private theorem finiteProjective_extensionClosed (R : Type u) [Ring R] :
    (Specs.IsFiniteProjective.{u, v} R).IsClosedUnderExtensions := by
  constructor
  intro S hS h₁ h₃
  have : Module.Finite Rᵐᵒᵖ S.X₁ := h₁.1
  have : Module.Finite Rᵐᵒᵖ S.X₃ := h₃.1
  have : Module.Projective Rᵐᵒᵖ S.X₁ := h₁.2
  have : Module.Projective Rᵐᵒᵖ S.X₃ := h₃.2
  let e := hS.splittingOfProjective.isoBinaryBiproduct ≪≫ ModuleCat.biprodIsoProd S.X₁ S.X₃
  exact finiteProjective_of_epi_split e.hom e.inv e.hom_inv_id

private theorem projectiveEmbedding_isEmbedding (R : Type u) [Ring R]
    [HasFiniteBiproducts (SmallFiniteProjective R)]
    (D : ExactStructureData (SmallFiniteProjective R))
    (hD : ∀ S : ShortComplex (SmallFiniteProjective R), D.IsConflation S ↔
      (S.map (projectiveEmbedding.{u,v} R)).ShortExact) :
    Embedding D (projectiveEmbedding.{u,v} R) := by
  let i := projectiveEmbedding.{u,v} R
  have : i.Full := inferInstanceAs
    ((SmallFiniteProjective.comparison.{u,v} R ⋙ Specs.inclusion R).Full)
  have : i.Faithful := inferInstanceAs
    ((SmallFiniteProjective.comparison.{u,v} R ⋙ Specs.inclusion R).Faithful)
  have : i.Additive := inferInstanceAs
    ((SmallFiniteProjective.comparison.{u,v} R ⋙ Specs.inclusion R).Additive)
  have hi : i.essImage = Specs.IsFiniteProjective R := projectiveEmbedding_essImage R
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, hD, ?_⟩
  · rw [hi]
    exact finiteProjective_extensionClosed R
  · intro X Y f hf
    have : Epi (i.map f) := hf
    let S := ShortComplex.kernelSequence (i.map f)
    have hS : S.ShortExact := {
      exact := ShortComplex.kernelSequence_exact (i.map f)
      epi_g := hf }
    have hX : Specs.IsFiniteProjective R (i.obj X) := by
      rw [← hi]
      exact i.obj_mem_essImage X
    have hY : Specs.IsFiniteProjective R (i.obj Y) := by
      rw [← hi]
      exact i.obj_mem_essImage Y
    have : Module.Finite Rᵐᵒᵖ S.X₂ := hX.1
    have : Module.Projective Rᵐᵒᵖ S.X₂ := hX.2
    have : Module.Projective Rᵐᵒᵖ S.X₃ := hY.2
    let split := hS.splittingOfProjective
    have hK : i.essImage S.X₁ :=
      hi.symm ▸ finiteProjective_of_epi_split S.f split.r split.f_r
    obtain ⟨P, ⟨e⟩⟩ := hK
    let g : P ⟶ X := i.preimage (e.hom ≫ S.f)
    have hg : i.map g = e.hom ≫ S.f := i.map_preimage _
    have hz : g ≫ f = 0 := by
      apply i.map_injective
      rw [i.map_comp, i.map_zero, hg]
      change (e.hom ≫ S.f) ≫ S.g = 0
      rw [Category.assoc, S.zero, comp_zero]
    refine ⟨P, g, hz, (hD _).mpr ?_⟩
    let T := (ShortComplex.mk g f hz).map i
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S) (S₂ := T) e.symm (Iso.refl _) (Iso.refl _)
        (by change e.inv ≫ i.map g = S.f ≫ 𝟙 S.X₂
            rw [hg]
            change e.inv ≫ (e.hom ≫ S.f) = S.f ≫ 𝟙 S.X₂
            rw [e.inv_hom_id_assoc, Category.comp_id])
        (by simp [T, S, ShortComplex.kernelSequence]))
      hS

private def preimageHomotopy {E A : Type*} [Category* E] [Category* A]
    [Preadditive E] [Abelian A] (i : E ⥤ A) [i.Additive] [i.Full] [i.Faithful]
    {K L : CochainComplex E ℤ} {f g : K ⟶ L}
    (H : Homotopy ((ambient i).map f) ((ambient i).map g)) : Homotopy f g where
  hom m n := i.preimage (H.hom m n)
  zero m n h := by
    apply i.map_injective
    rw [i.map_preimage, i.map_zero, H.zero _ _ h]
  comm j := by
    apply i.map_injective
    let n := (ComplexShape.up ℤ).next j
    let m := (ComplexShape.up ℤ).prev j
    change i.map (f.f j) = i.map
      (K.d j n ≫ i.preimage (H.hom n j) + i.preimage (H.hom j m) ≫ L.d m j + g.f j)
    rw [i.map_add, i.map_add, i.map_comp, i.map_comp, i.map_preimage, i.map_preimage]
    exact H.comm j

private theorem homotopyEquivalences_ambient_iff {E A : Type*} [Category* E] [Category* A]
    [Preadditive E] [Abelian A] (i : E ⥤ A) [i.Additive] [i.Full] [i.Faithful]
    {K L : CochainComplex E ℤ} (f : K ⟶ L) :
    HomologicalComplex.homotopyEquivalences _ _ ((ambient i).map f) ↔
      HomologicalComplex.homotopyEquivalences _ _ f := by
  constructor
  · rintro ⟨e, he⟩
    let g : L ⟶ K := (ambient i).preimage e.inv
    have hg : (ambient i).map g = e.inv := (ambient i).map_preimage _
    refine ⟨⟨f, g, preimageHomotopy i ?_, preimageHomotopy i ?_⟩, rfl⟩
    · rw [(ambient i).map_comp, (ambient i).map_id, ← he, hg]
      exact e.homotopyHomInvId
    · rw [(ambient i).map_comp, (ambient i).map_id, ← he, hg]
      exact e.homotopyInvHomId
  · exact i.homotopyEquivalences_mapHomologicalComplex_map f

private theorem isKProjective_of_bounded {E : Type*} [Category* E] [Preadditive E]
    {A : Type*} [Category* A] [Abelian A] (i : E ⥤ A) [i.Additive]
    (K : CochainComplex E ℤ) (hK : IsBounded K)
    (hp : ∀ X : E, Projective (i.obj X)) :
    ((ambient i).obj K).IsKProjective := by
  obtain ⟨a, b, hab⟩ := hK
  let L := (ambient i).obj K
  let (j : ℤ) : Projective (L.X j) := hp (K.X j)
  let : L.IsStrictlyLE b := (L.isStrictlyLE_iff b).2
    (fun j hj => i.map_isZero (hab j (Or.inr hj)))
  exact L.isKProjective_of_projective b

private theorem boundedProjectiveComplexes.{a,b} : ProjectiveComplexes.{a,b} := by
  intro R _
  dsimp only
  obtain ⟨e, bip, otherBip, D, _, hD, _, _, _⟩ :=
    SmallFiniteProjective.exactModel.{a,b} R
  let := bip
  let i := projectiveEmbedding.{a,b} R
  have h : Embedding D i := projectiveEmbedding_isEmbedding R D (fun S => (hD S).2)
  let := h.additive
  let := h.full
  let := h.faithful
  have hp (X : SmallFiniteProjective R) : Projective (i.obj X) := by
    have : Module.Projective Rᵐᵒᵖ (i.obj X) :=
      ((SmallFiniteProjective.comparison.{a,b} R).obj X).property.2
    infer_instance
  refine ⟨bip, D, h, fun S => (hD S).1, ?_, ?_⟩
  · intro X
    let L := (ambient i).obj X.obj
    have : L.IsKProjective := isKProjective_of_bounded i X.obj X.property.1 hp
    have ha : L.Acyclic := X.property.2 rfl
    obtain ⟨H⟩ := CochainComplex.IsKProjective.nonempty_homotopy_zero (𝟙 L) ha
    refine ⟨preimageHomotopy i ?_⟩
    rw [(ambient i).map_id, (ambient i).map_zero]
    exact H
  · intro X Y f
    have : ((ambient i).obj X.obj).IsKProjective :=
      isKProjective_of_bounded i X.obj X.property.1 hp
    have : ((ambient i).obj Y.obj).IsKProjective :=
      isKProjective_of_bounded i Y.obj Y.property.1 hp
    exact (CochainComplex.IsKProjective.quasiIso_iff ((ambient i).map f.hom)).trans
      (homotopyEquivalences_ambient_iff i f.hom)

/-- Exact functors preserve ambient acyclicity of bounded cochain complexes. -/
private theorem map_ambient_acyclic
    {E E' : Type u} [Category.{u} E] [Category.{u} E']
    [Preadditive E] [Preadditive E'] [HasFiniteBiproducts E] [HasFiniteBiproducts E']
    {A B : Type u'} [Category.{v'} A] [Category.{v'} B] [Abelian A] [Abelian B]
    {D : ExactStructureData E} {D' : ExactStructureData E'}
    {i : E ⥤ A} {i' : E' ⥤ B} [i.Additive] [i'.Additive]
    (h : Embedding D i) (h' : Embedding D' i') {F : E ⥤ E'}
    (hF : Specs.C01.isExactFunctorValue D D' F)
    {K : CochainComplex E ℤ} (hBounded : IsBounded K) (hAcyclic : ((ambient i).obj K).Acyclic) :
    letI := hF.choose
    ((ambient i').obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).Acyclic := by
  let := hF.choose
  let := h.faithful
  obtain ⟨a, b, hab⟩ := hBounded
  let X : IntervalAcyclic i (min a b) b := ⟨K,
    fun j hj => hab j (hj.imp (fun hj => hj.trans_le (min_le_left a b)) id), fun _ => hAcyclic⟩
  obtain ⟨Z, hZ⟩ := exactCycles h (min a b) b (min_le_right a b)
  have cycleData (j : ℤ) := hZ.2.2 X j
  choose s p hz hs using cycleData
  have differential (j : ℤ) : K.d j (j + 1) = p j ≫ s (j + 1) := by
    apply i.map_injective
    rw [i.map_comp, (hs j).2.2, (hs (j + 1)).2.1]
    let K' := (ambient i).obj X.obj
    let e : i.obj ((Z.cycle (j + 1)).obj X) ≅ K'.cycles (j + 1) := (Z.ambientIso (j + 1)).app X
    change K'.d j (j + 1) = (K'.toCycles j (j + 1) ≫ e.inv) ≫ e.hom ≫ K'.iCycles (j + 1)
    rw [Category.assoc, e.inv_hom_id_assoc, HomologicalComplex.toCycles_i]
  let L := (ambient i').obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  let T (j : ℤ) : ShortComplex B := ((ShortComplex.mk (s j) (p j) (hz j)).map F).map i'
  have shortExact (j : ℤ) : (T j).ShortExact :=
    (h'.exact_iff _).mp (hF.choose_spec (hs j).1)
  have mapDifferential (j : ℤ) : L.d j (j + 1) = (T j).g ≫ (T (j + 1)).f := by
    change i'.map (F.map (K.d j (j + 1))) = _
    rw [differential, F.map_comp, i'.map_comp]
    rfl
  intro n
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, j + 1 = n := ⟨n - 1, by omega⟩
  have rel (k : ℤ) : (ComplexShape.up ℤ).Rel k (k + 1) := rfl
  apply (L.exactAt_iff' j (j + 1) (j + 1 + 1)
    ((ComplexShape.up ℤ).prev_eq' (rel j)) ((ComplexShape.up ℤ).next_eq' (rel (j + 1)))).mpr
  -- Compare the image cycle row with the actual differentials.
  let U : ShortComplex B := ShortComplex.mk ((T j).g ≫ (T (j + 1)).f) (T (j + 1)).g
    (by rw [Category.assoc, (T (j + 1)).zero, comp_zero])
  let toCycle : U ⟶ T (j + 1) := ShortComplex.homMk (T j).g (𝟙 _) (𝟙 _)
    (by simp [U]) (by simp [U])
  let toComplex : U ⟶ L.sc' j (j + 1) (j + 1 + 1) :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (T (j + 1 + 1)).f
      (by
        rw [Category.id_comp, Category.comp_id]
        exact mapDifferential j)
      (by
        rw [Category.id_comp]
        exact mapDifferential (j + 1))
  let : Epi toCycle.τ₁ := (shortExact j).epi_g
  let : IsIso toCycle.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  let : Mono toCycle.τ₃ := inferInstanceAs (Mono (𝟙 _))
  let : Epi toComplex.τ₁ := inferInstanceAs (Epi (𝟙 _))
  let : IsIso toComplex.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  let : Mono toComplex.τ₃ := (shortExact (j + 1 + 1)).mono_f
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono toComplex).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono toCycle).mpr (shortExact (j + 1)).exact)

private theorem mappingCone_acyclic_iff {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (CochainComplex.mappingCone f).Acyclic ↔ QuasiIso f := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic,
    ← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).symm

private theorem isBounded_mappingCone {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : IsBounded K) (hL : IsBounded L) : IsBounded (CochainComplex.mappingCone f) := by
  obtain ⟨a, b, hab⟩ := hK
  obtain ⟨c, d, hcd⟩ := hL
  refine ⟨min (a - 1) c, max (b - 1) d, fun j hj => ?_⟩
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨hab (j + 1) (by omega), hcd j (by omega)⟩

/-- Exact functors send bounded ambient quasi-isomorphisms to ambient quasi-isomorphisms. -/
theorem mapBounded_preservesWeakEquivalences : ExactFunctorPreservesWeakEquivalences.{u,u',v'} := by
  intro E E' _ _ _ _ _ _ A B _ _ _ _ D D' i i' h h' F hF
  let := h.additive
  let := h'.additive
  let := hF.choose
  let : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  let : HasBinaryBiproducts E' := hasBinaryBiproducts_of_finite_biproducts E'
  intro X Y f hf
  change QuasiIso ((ambient i).map f.hom) at hf
  change QuasiIso ((ambient i').map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom))
  have hBounded := isBounded_mappingCone f.hom X.property.1 Y.property.1
  have hAcyclic : ((ambient i).obj (CochainComplex.mappingCone f.hom)).Acyclic := fun j =>
    ((mappingCone_acyclic_iff _).mpr hf j).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom i).symm
  have hImage := map_ambient_acyclic h h' hF hBounded hAcyclic
  have e := (ambient i').mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom F) ≪≫
    CochainComplex.mappingCone.mapHomologicalComplexIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) i'
  exact (mappingCone_acyclic_iff _).mp (fun j => (hImage j).of_iso e)

open private exactWaldhausenFunctor
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenWaldhausenFlagComparison

private theorem mapBounded_isExact
    {E E' : Type u} [Category.{u} E] [Category.{u} E']
    [Preadditive E] [Preadditive E'] [HasFiniteBiproducts E] [HasFiniteBiproducts E']
    {A B : Type u'} [Category.{v'} A] [Category.{v'} B] [Abelian A] [Abelian B]
    {D : ExactStructureData E} {D' : ExactStructureData E'}
    {i : E ⥤ A} {i' : E' ⥤ B} [i.Additive] [i'.Additive]
    (h : Embedding D i) (h' : Embedding D' i') {F : E ⥤ E'}
    (hF : Specs.C01.isExactFunctorValue D D' F)
    {V : Waldhausen.WaldhausenStructure (Bounded i)}
    {V' : Waldhausen.WaldhausenStructure (Bounded i')}
    (hv : V.cofibrations = cofibrations D) (hv' : V'.cofibrations = cofibrations D')
    (hw : V.weakEquivalences = w) (hw' : V'.weakEquivalences = w) :
    letI := hF.choose
    Waldhausen.IsExact V V' (mapBounded i i' F) := by
  let := hF.choose
  let := h.full
  let := h.faithful
  let := h'.full
  let := h'.faithful
  let G := mapBounded i i' F
  have : G.Additive := by unfold G mapBounded; infer_instance
  let := hasFiniteBiproducts (window := none) (acyclic := false) h
  let := hasFiniteBiproducts (window := none) (acyclic := false) h'
  let DX := exactStructure (window := none) (acyclic := false) h
  let DY := exactStructure (window := none) (acyclic := false) h'
  have hG : DX.IsExactFunctor DY G := by
    refine ⟨inferInstance, ?_⟩
    intro T hT j
    exact hF.choose_spec (hT j)
  refine ⟨G.map_isZero V.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hv] at hf
    rw [hv']
    exact (cofibrations_iff h' _).mpr
      (hG.map_admissibleMono ((cofibrations_iff h _).mp hf))
  · intro X Y f hf
    rw [hw] at hf
    rw [hw']
    exact mapBounded_preservesWeakEquivalences h h' hF f hf
  · intro X Y Z P f g j k hf hs
    rw [hv] at hf
    exact hG.map_admissible_pushout ((cofibrations_iff h _).mp hf) hs

private theorem degreeZero_natural [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws S) : NaturalDegreeZero.{u,u',v'} S := by
  intro E E' _ _ _ _ _ _ A B _ _ _ _ D D' i i' h h' F hF
  dsimp only
  intro W W' V V' hW hW' hV hV' hw hw'
  let := h.additive
  let := h'.additive
  let := hF.choose
  let := h.full
  let := h.faithful
  let := h'.full
  let := h'.faithful
  let G := mapBounded i i' F
  have hs := exactWaldhausenFunctor hW hW' hF
  have ht := mapBounded_isExact h h' hF hV hV' hw hw'
  have h₀ := single_isWaldhausenExact (window := none) h 0 trivial W hW.2.1 hW.2.2 V hV
  have h₀' := single_isWaldhausenExact (window := none) h' 0 trivial W' hW'.2.1 hW'.2.2 V' hV'
  refine ⟨hs, ht, h₀, h₀', ?_⟩
  let C := WaldhausenCat.of W
  let C' := WaldhausenCat.of W'
  let T := WaldhausenCat.of V
  let T' := WaldhausenCat.of V'
  rw [← @laws.2.1 C T T' _ _ h₀ ht, ← @laws.2.1 C C' T' _ _ hs h₀']
  refine @laws.2.2.1 C T' _ _ _ _ ?_
  exact ((objects i' none false).fullyFaithfulι.whiskeringRight E).preimageIso
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0)

section Localization

open TopologyModelSpec
open Specs.BoundedComplexLocalization (ComplexSquare LocalizationSquare squareComparison)
open Specs.C10BoundedHomotopy (addGroupMap)
open private PointedRealization PointedRealization.groupMap
  pointedRealization pointedRealization_eq_of_relativeModels
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedComplexHomotopy

/-- The localization square supplies exactness on the actual positive level maps.
The level realizations with their basepoints agree for the two relative models. -/
private theorem localization_homotopy_exact [M : RelativeSModels.{u}]
    {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} [i.Additive]
    {Q : ComplexSquare i D} {M' : RelativeSModels.{u}}
    (S' : @WaldhausenSpectrumStructure.{u} M') (hQ : LocalizationSquare (M := M') Q S')
    (r n : ℕ) :
    (@addGroupMap M r n _ _ Q.top).range = (@addGroupMap M r n _ _ Q.right).ker ∧
      (Function.Injective (@addGroupMap M r n _ _ Q.top) →
        Function.Surjective (@addGroupMap M r (n + 1) _ _ Q.right)) := by
  let exactAt (P : PointedRealization.{u}) : Prop :=
    (PointedRealization.groupMap P n Q.top).range = (PointedRealization.groupMap P n Q.right).ker ∧
      (Function.Injective (PointedRealization.groupMap P n Q.top) →
        Function.Surjective (PointedRealization.groupMap P (n + 1) Q.right))
  change exactAt (@pointedRealization M r)
  rw [pointedRealization_eq_of_relativeModels M M' r]
  let := M'
  obtain ⟨eq, hContract, hWeak, _⟩ := hQ
  let a := (waldhausenSpectrumMap S' Q.top).level (r + 1)
  let b := (waldhausenSpectrumMap S' Q.left).level (r + 1)
  let f := (waldhausenSpectrumMap S' Q.right).level (r + 1)
  let g := (waldhausenSpectrumMap S' Q.bottom).level (r + 1)
  let hEq (p : spectrumSpace (WaldhausenCat.of Q.acyclicIso) (r + 1)) :
      f.map (a.map p) = g.map (b.map p) :=
    congrArg (fun k => (OmegaSpectrum.Hom.level k (r + 1)).map p) eq
  let c := squareComparison a.map b.map f.map g.map hEq
  let x := spectrumBasepoint (WaldhausenCat.of Q.boundedIso) (r + 1)
  let t := spectrumBasepoint (WaldhausenCat.of Q.acyclicQuasiIso) (r + 1)
  let y := spectrumBasepoint (WaldhausenCat.of Q.boundedQuasiIso) (r + 1)
  let p := spectrumBasepoint (WaldhausenCat.of Q.acyclicIso) (r + 1)
  let q : PathPullbackSpec.subspace (TopCat.ofHom f.map) (TopCat.ofHom g.map) :=
    ⟨(x, t, ContinuousMap.const I y), f.point.symm, g.point.symm⟩
  have hPoint : c p = q := by
    apply Subtype.ext
    change (a.map p, b.map p, ContinuousMap.const I (f.map (a.map p))) =
      (x, t, ContinuousMap.const I y)
    exact Prod.ext a.point (Prod.ext b.point
      (congrArg (ContinuousMap.const I) ((congrArg f.map a.point).trans f.point)))
  let cBased : BasedMap p q := ⟨c, hPoint⟩
  let _ : ContractibleSpace ((waldhausenSpectrum S' (WaldhausenCat.of Q.acyclicQuasiIso)).space (r + 1)) :=
    hContract (r + 1)
  have hExact := Topology.pathPullbackHomotopyExact a f g cBased (hWeak (r + 1)) rfl (n + 1)
  exact ⟨congrArg Subgroup.toAddSubgroup hExact.1, hExact.2⟩

/-- In term coordinates the localization quotient identifies the single
complex with the degree-zero section of the Euler sum. -/
private theorem degreeZero_bijective_of_localization
    {P X Y G : Type*} [AddCommGroup P] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G]
    (a : P →+ X) (f : X →+ Y) (s : G →+ X) (e : X ≃+ (ℤ →₀ G))
    (hKer : a.range = f.ker) (hSurj : Function.Surjective f)
    (hInc : (e.toAddMonoidHom.comp a).range = (cycleIncidence G).range)
    (hZero : ∀ x, e (s x) = Finsupp.single 0 x) :
    Function.Bijective (fun x => f (s x)) := by
  let g := f.comp e.symm.toAddMonoidHom
  have hg : g.ker = (cycleIncidence G).range := by
    rw [← hInc]
    ext y
    change e.symm y ∈ f.ker ↔ ∃ z, e (a z) = y
    rw [← hKer]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (congrArg e hz).trans (e.apply_symm_apply y)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (e.symm_apply_apply _).symm.trans (congrArg e.symm hz)⟩
  have hb := degreeZero_bijective_of_euler_presentation G g (hSurj.comp e.symm.surjective) hg
  have h : (fun x => g (Finsupp.single 0 x)) = fun x => f (s x) := by
    funext x
    change f (e.symm (Finsupp.single 0 x)) = f (s x)
    rw [← hZero x, e.symm_apply_apply]
  exact h ▸ hb

set_option maxHeartbeats 800000 in
/-- The degree-zero map is a connective spectrum equivalence, given the
localization square for the prescribed classes of bounded complexes. -/
theorem gilletWaldhausen_conditional.{a,b,c}
    (localization : Specs.BoundedComplexLocalization.Statement.{a,b,c}) :
    Statement.{a,b,c} := by
  obtain ⟨M', S', _, hLoc⟩ := localization
  obtain ⟨M, _, _, _, _, hConnect, _, _, S, laws⟩ := Waldhausen.connectiveSpectrumConstruction.{a}
  obtain ⟨_, _, _, _, p, compare, _, _, _⟩ := QuillenWaldhausen.comparisonWithQ.{a}
  obtain ⟨_, _, _, hPath, hPi, _, _, _⟩ := hConnect
  let := M
  refine ⟨M, S, fun C r => ⟨hPath C r, hPi C r⟩, degreeZero_natural S laws, p, ?_⟩
  intro E _ _ _ A _ _ D i h
  let := h.additive
  let := h.full
  let := h.faithful
  obtain ⟨Q, hQ⟩ := hLoc h
  let W := QuillenWaldhausen.exactWaldhausen D
  have hW := QuillenWaldhausen.exactWaldhausen_models D
  have hTop : Q.top.functor = ObjectProperty.ιOfLE
      (show objects i none true ≤ objects i none false from fun X hX => ⟨hX.1, by simp⟩) :=
    Q.top_functor
  obtain ⟨h₀, _, presentation⟩ := boundedComplexHomotopyPresentation
    termSpectrumEquivalence cycleSpectrumProduct h W ⟨hW.2.1, hW.2.2⟩
    Q.acyclicIso ⟨Q.acyclicIso_cof, Q.acyclicIso_weak⟩
    Q.boundedIso ⟨Q.boundedIso_cof, Q.boundedIso_weak⟩ Q.top hTop
  let B := WaldhausenCat.of W
  let C := WaldhausenCat.of Q.boundedIso
  let T := WaldhausenCat.of Q.boundedQuasiIso
  let F := single i none 0 trivial
  have hF := single_isWaldhausenExact (window := none) h 0 trivial W hW.2.1 hW.2.2
    Q.boundedQuasiIso Q.boundedQuasiIso_cof
  let s := normalizedExact (C := B) (D := T) F hF
  let s₀ := normalizedExact (C := B) (D := C) F h₀
  refine ⟨W, Q.boundedQuasiIso, ⟨hW, Q.boundedQuasiIso_cof, Q.boundedQuasiIso_weak, hF, ?_⟩,
    ⟨compare D W hW⟩⟩
  change spectrumWeakEquivalences (waldhausenSpectrumMap S s)
  apply Waldhausen.waldhausenSpectrumMap_weak_of_highHomotopy S s (hPath B) (hPath T)
  intro r n
  obtain ⟨_, _, hInj, _, _⟩ := presentation r n
  obtain ⟨e, _, _, hInc, hZero⟩ := presentation r (n + 1)
  have hSurj := (localization_homotopy_exact (M := M) S' hQ r n).2 hInj
  have hKer := (localization_homotopy_exact (M := M) S' hQ r (n + 1)).1
  have hBij := degreeZero_bijective_of_localization (addGroupMap r (n + 1) Q.top)
    (addGroupMap r (n + 1) Q.right) (addGroupMap r (n + 1) s₀) e hKer hSurj hInc hZero
  have hFun : F ⋙ Q.right.functor = F := by rw [Q.right_functor, Functor.comp_id]
  have hNorm : normalizedExact (C := B) (D := T) (F ⋙ Q.right.functor)
      (Waldhausen.SConstructionSpec.exactComposite h₀ Q.right.exactness) = s :=
    StrictExact.ext_functor (congrArg (· ⋙ Waldhausen.SConstructionSpec.normalizeZeros T.waldhausen) hFun)
  have hComp := groupMap_comp S laws r (n + 2) (C := B) (D := C) (T := T)
    F Q.right.functor h₀ Q.right.exactness
  change (positiveHomotopyGroup r (n + 2)).map
      (normalizedExact (C := B) (D := T) (F ⋙ Q.right.functor)
        (Waldhausen.SConstructionSpec.exactComposite h₀ Q.right.exactness)) =
    (positiveHomotopyGroup r (n + 2)).map s₀ ≫
      (positiveHomotopyGroup r (n + 2)).map (normalizedExact Q.right.functor Q.right.exactness) at hComp
  rw [hNorm, positiveHomotopyGroup_map_normalized S laws Q.right r (n + 2)] at hComp
  have hMap : (fun x => addGroupMap r (n + 1) Q.right (addGroupMap r (n + 1) s₀ x)) =
      addGroupMap r (n + 1) s := by
    funext x
    exact (congrArg Additive.ofMul (ConcreteCategory.congr_hom hComp x.toMul)).symm
  exact hMap ▸ hBij

end Localization

/-- Specialize the general comparison to the small model of finite
projective right modules and its actual ambient right-module category. -/
theorem projectiveDegreeZero_of_gilletWaldhausen
    (hGW : Statement.{u, (max u v) + 1, max u v}) : ProjectiveDegreeZero.{u,v} := by
  intro R _
  obtain ⟨bip, D, h, hs, _, _⟩ := boundedProjectiveComplexes.{u,v} R
  let := bip
  let := h.additive
  obtain ⟨M, S, _, _, _, compare⟩ := hGW
  obtain ⟨W, V, hmap, _⟩ := compare h
  exact ⟨bip, D, h, M, S, W, V, hmap, hs⟩

/-- The projective application under the ordered localization premise. -/
theorem gilletWaldhausenProjectives_conditional.{a,b}
    (_localization : Specs.BoundedComplexLocalization.Statement.{a,b,b}) :
    ProjectiveComplexes.{a,b} :=
  boundedProjectiveComplexes

end

end KTheoryFoundations.BoundedComplexes

universe v8_closure_408272e36df93531_u0 v8_closure_408272e36df93531_u1 v8_closure_408272e36df93531_u2
theorem _root_.«KTheoryFoundations».«BoundedComplexes».«gilletWaldhausen» : _root_.«KTheoryFoundations».«Specs».«GilletWaldhausen».«Statement».{v8_closure_408272e36df93531_u0, v8_closure_408272e36df93531_u1, v8_closure_408272e36df93531_u2} :=
  @_root_.«KTheoryFoundations».«BoundedComplexes».«gilletWaldhausen_conditional».{v8_closure_408272e36df93531_u0, v8_closure_408272e36df93531_u1, v8_closure_408272e36df93531_u2} (@_root_.«KTheoryFoundations».«BoundedComplexes».«boundedComplexLocalization».{v8_closure_408272e36df93531_u0, v8_closure_408272e36df93531_u1, v8_closure_408272e36df93531_u2})
theorem _root_.«KTheoryFoundations».«BoundedComplexes».«gilletWaldhausenProjectives» : _root_.«KTheoryFoundations».«Specs».«GilletWaldhausen».«ProjectiveComplexes».{v8_closure_408272e36df93531_u0, v8_closure_408272e36df93531_u1} :=
  @_root_.«KTheoryFoundations».«BoundedComplexes».«gilletWaldhausenProjectives_conditional».{v8_closure_408272e36df93531_u0, v8_closure_408272e36df93531_u1} (@_root_.«KTheoryFoundations».«BoundedComplexes».«boundedComplexLocalization».{v8_closure_408272e36df93531_u0, v8_closure_408272e36df93531_u1, v8_closure_408272e36df93531_u1})

namespace KTheoryFoundations.BoundedComplexes

/-- The degree-zero equivalence for finitely generated projective right modules. -/
theorem gilletWaldhausenProjectiveDegreeZero :
    Specs.GilletWaldhausen.ProjectiveDegreeZero.{u,v} :=
  projectiveDegreeZero_of_gilletWaldhausen gilletWaldhausen

end KTheoryFoundations.BoundedComplexes
