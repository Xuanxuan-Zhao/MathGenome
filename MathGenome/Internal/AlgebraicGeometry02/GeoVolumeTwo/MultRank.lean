import Mathlib.Algebra.Category.ModuleCat.Products
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MultRank
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MultFinite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbertPolynomial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (unit ModuleStalk)
open Specs.GeoVolumeTwo.FiniteNorm
open SchemeFoundations.LineBundles (pullbackUnitIso restrictPullbackIso tensorIso tensorLineBundle trivialLineBundle pullbackLineBundle powerLineBundle pullbackPic)
universe u
noncomputable section
namespace GeoVolumeTwo.MultRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private finite_free_coherent coherent_of_locally_coherent coherent_of_iso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private coherent_span_of_restrict_iso generic_moduleStalk_rank_one from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open private moduleStalk moduleStalkAdjunction moduleStalk_representatives moduleStalk_germ_smul
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open private stalkIso oneRank unitSupport unitNonzero from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbertPolynomial
open private pushforwardCohomology from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open SchemeFoundations.CoherentModules (coherent_iff_finite_affine_sections coherent_extension)
open HilbertPolynomial

variable {X Y : Scheme.{u}} {F : X.Modules}

lemma coherent [IsLocallyNoetherian X] (h : IsFiniteLocallyFree F) : IsCoherent F := by
  apply coherent_of_locally_coherent F
  intro x
  obtain ⟨U,hx,r,⟨e⟩⟩ := h x
  let := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact ⟨U,hx,coherent_of_iso e.symm (finite_free_coherent (X := U.toScheme) (ULift.{u} (Fin r)))⟩

/-- Every local frame on a nonempty open computes the generic rank. -/
lemma genericRank [IsIntegral X] [IsLocallyNoetherian X] (hF : IsCoherent F)
    (x : X) (U : X.Opens) (hx : x ∈ U) (r : ℕ)
    (e : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf)
      (ULift.{u} (Fin r))) : HasGenericRank F r := by
  let I := ULift.{u} (Fin r)
  let G : X.Modules := SheafOfModules.free I
  let R := Scheme.Modules.restrictFunctor U.ι
  have : PreservesColimitsOfSize.{u,u} R :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor U.ι))
  let v : F.restrict U.ι ≅ G.restrict U.ι :=
    e ≪≫ SheafOfModules.mapFreeIso R I (Scheme.Modules.restrictUnitIso U.ι).symm
  obtain ⟨H,a,b,ha,hb⟩ := coherent_span_of_restrict_iso coherent_iff_finite_affine_sections
    coherent_extension U.ι hF (finite_free_coherent (X := X) I) v
  let y : U.toScheme := ⟨genericPoint X, (genericPoint_specializes x).mem_open U.isOpen hx⟩
  let D := moduleStalk (genericPoint X)
  have : D.IsLeftAdjoint := (moduleStalkAdjunction (genericPoint X)).isLeftAdjoint
  have : IsIso (D.map a) := stalkIso U.ι y a ha
  have : IsIso (D.map b) := stalkIso U.ι y b hb
  obtain ⟨t⟩ := generic_moduleStalk_rank_one (unit X) (oneRank X)
  let J := fun _ : I => ModuleCat.of X.functionField X.functionField
  let w : D.obj G ≅ ∐ J :=
    (isColimitOfPreserves D (SheafOfModules.isColimitFreeCofan I)).coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor J)) (Discrete.natIso fun _ => t.toModuleIso)
  let z := (asIso (D.map a)).symm ≪≫ asIso (D.map b) ≪≫ w ≪≫
    (biproduct.isoCoproduct J).symm ≪≫ biproduct.isoProduct J ≪≫ ModuleCat.piIsoPi.{u,u,u} J
  let η := genericPoint X
  let l : (D.obj F) ≃ₗ[X.functionField] (ModuleStalk F η) :=
    { __ := AddEquiv.refl _
      map_smul' := by
        intro c s
        obtain ⟨V,hv,d,u,rfl,rfl⟩ := moduleStalk_representatives η F c s
        exact (moduleStalk_germ_smul η F V hv d u).symm.trans
          (PresheafOfModules.germ_smul (R := X.presheaf) F.val η V hv d u) }
  exact ⟨((Pi.basisFun X.functionField I).map
    (z.toLinearEquiv.symm.trans l)).reindex Equiv.ulift⟩

lemma rankBaseChange (q : Y ⟶ X) (hq : FiniteFree q)
    {T : Scheme.{u}} (g : T ⟶ X) {d : ℕ}
    (h : IsLocallyFreeOfRank ((push q).obj (unit Y)) d) :
    IsLocallyFreeOfRank ((push (pullback.snd q g)).obj (unit (pullback q g))) d := by
  intro t
  obtain ⟨U,hx,⟨f⟩⟩ := h (g t)
  let R := Scheme.Modules.pullback (g ∣_ U)
  have : PreservesColimitsOfSize.{u,u} R :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u} (Scheme.Modules.pullback (g ∣_ U)))
  exact ⟨g ⁻¹ᵁ U,hx,⟨(Scheme.Modules.restrictFunctor (g ⁻¹ᵁ U).ι).mapIso
    (FiniteNorm.sourceIso q g hq).symm ≪≫ restrictPullbackIso g U _ ≪≫ R.mapIso f ≪≫
    (SheafOfModules.mapFreeIso R (ULift.{u} (Fin d)) (pullbackUnitIso (g ∣_ U)).symm).symm⟩⟩

variable {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
open Polynomial

/-- Finite projection and the pullback formula compute every Euler characteristic. -/
lemma projection (f : X ⟶ X) [IsFinite f] (hf : f ≫ p = p)
    (L : LineBundle X) (a : ℤ) (ha : pullbackPic f (picClass L) = picClass L ^ a)
    {Q : Polynomial ℚ} (hq : RepresentsHilbertPolynomial p L.val (unit X) Q) :
    RepresentsHilbertPolynomial p L.val ((push f).obj (unit X))
      (Q.comp (C (a : ℚ) * Polynomial.X)) := by
  intro m
  let N := powerLineBundle L m
  let B := pullbackLineBundle f N
  let G := tensor (unit X) B.val
  have hB : picClass B = picClass (powerLineBundle L (a*m)) := by
    change pullbackPic f (picClass (powerLineBundle L m)) = _
    rw [picPower, map_zpow, ha, picPower, zpow_mul]
  obtain ⟨e⟩ := (MOD02.classIso B (powerLineBundle L (a*m))).mp hB
  obtain ⟨s,-⟩ := LinearAlgebraicGroups.LinePushforwardProjection.projectionFormula
    f (unit X) N.val N.property
  let M := tensor ((push f).obj (unit X)) (intPower L.val m)
  let v : M ≅ (push f).obj G := s
  let W := tensor (unit X) (intPower L.val (a*m))
  let w : G ≅ W := tensorIso (Iso.refl _) e
  have : G.IsQuasicoherent := FiniteNorm.line_qc (tensorLineBundle (trivialLineBundle X) B)
  have cmp (i : ℕ) : Nonempty ((baseCohomology p ⊤ i).obj M ≅
      (baseCohomology p ⊤ i).obj W) := by
    let u : (baseCohomology p ⊤ i).obj ((push f).obj G) ≅
        (baseCohomology (f ≫ p) ⊤ i).obj G := pushforwardCohomology f p G i
    rw [hf] at u
    exact ⟨(baseCohomology p ⊤ i).mapIso v ≪≫ u ≪≫ (baseCohomology p ⊤ i).mapIso w⟩
  let E (i : ℕ) := (cmp i).some.toLinearEquiv
  obtain ⟨hw,he⟩ := hq (a*m)
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have := hw.1 i
    exact Module.Finite.equiv (E i).symm
  · obtain ⟨b,hb⟩ := hw.2
    refine ⟨b,fun i hi => ?_⟩
    have := hb i hi
    exact (E i).injective.subsingleton
  · rw [eval_comp, eval_mul, eval_C, eval_X, ← Int.cast_mul, he]
    congr 1
    apply finsum_congr
    intro i
    unfold cohomologyDimension
    exact congrArg (fun d : ℕ => (-1 : ℤ)^i * (d : ℤ)) (E i).finrank_eq.symm

lemma rankOfCoeff {Q : Polynomial ℚ} {n r g : ℕ} (hn : 1 ≤ n)
    (hd : Q.natDegree = g) (hc : 0 < Q.leadingCoeff)
    (he : (Q.comp (C (((n : ℤ)^2 : ℤ) : ℚ) * Polynomial.X)).coeff g =
      (r : ℚ) * Q.coeff g) : r = n ^ (2*g) := by
  have h : (n : ℚ)^2 ≠ 0 := by positivity
  have ht := Q.coeff_comp_degree_mul_degree
    (ne_zero_of_eq_one (natDegree_C_mul_X _ h))
  rw [natDegree_C_mul_X _ h, mul_one, leadingCoeff_C_mul_X, hd] at ht
  push_cast at he
  rw [ht, ← hd, coeff_natDegree, hd, mul_comm Q.leadingCoeff] at he
  have eq := mul_right_cancel₀ hc.ne' he
  rw [← pow_mul] at eq
  exact_mod_cast eq.symm

lemma degree [IsIntegral X] [CompactSpace X] (hp : ClassicallyProjective p)
    (f : X ⟶ X) (hf : f ≫ p = p) (hfree : FiniteFree f)
    (L : LineBundle X) (hl : IsAmple L) {n g : ℕ} (hn : 1 ≤ n)
    (hg : schemeDimension X = g)
    (ha : pullbackPic f (picClass L) = picClass L ^ ((n : ℤ)^2)) :
    IsLocallyFreeOfRank ((push f).obj (unit X)) (n ^ (2*g)) := by
  have := noetherian hp
  have : IsFinite f := hfree.1
  have ho := unitCoherent hp
  obtain ⟨Q,hq⟩ := polynomiality hp L ho
  have hd : Q.natDegree = g := by
    have h := degreeSupport hp hl ho hq unitNonzero
    rw [unitSupport, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph] at h
    exact Nat.cast_injective (R := WithBot ℕ∞) (h.symm.trans hg)
  have hc := leadingPositive hp hl ho unitNonzero hq
  have hF := coherent hfree.2
  have he := projection f hf L _ ha hq
  intro x
  obtain ⟨U,hx,r,⟨e⟩⟩ := hfree.2 x
  have hr := genericRank hF x U hx r e
  have eq := rankOfCoeff hn hd hc (rankCoefficient hp hF hg hr he hq)
  subst r
  exact ⟨U,hx,⟨e⟩⟩

theorem multiplication : Specs.GeoVolumeTwo.MultRank.multiplication.{u} := by
  intro k _ A _ h g hg n hn
  have : IsProper A.hom := h.1
  have : GeometricallyIntegral A.hom := h.2
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨M,ha,hs⟩ := MultFinite.symmetricAmple h
  obtain ⟨hf,hj⟩ := MultFinite.multiplication A h n hn
  let f := intMultiplication A n
  have hr := degree (MOD01.structureTheorem A h).2.2 f.left (Over.w f) hf
    M ha hn hg (MOD02.quadratic h M hs n)
  refine ⟨hf,hj,hr,?_,?_⟩
  · change IsFinite (pullback.snd f.left (groupUnit A).left ≫ 𝟙 _)
    rw [Category.comp_id]
    exact (FiniteNorm.finiteFree_snd _ _ hf).1
  · change IsLocallyFreeOfRank ((push (pullback.snd f.left (groupUnit A).left ≫ 𝟙 _)).obj
      (unit (pullback f.left (groupUnit A).left))) _
    rw [Category.comp_id]
    exact rankBaseChange f.left hf (groupUnit A).left hr

end GeoVolumeTwo.MultRank
