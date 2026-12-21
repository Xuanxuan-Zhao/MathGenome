import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanDecomposition
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearQuotient

import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.D01.CartanDecomposition

open Specs.GeoEleven
open Specs.GeoEleven.D01.CartanData Specs.GeoEleven.D01.AdjointPolar
open Specs.GeoEleven.D01.CartanDecomposition
open Specs.GeoEleven.AutomorphismLie

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u v

theorem decomposition : decompositionType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ L
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hZ
  obtain ⟨a, ha, hcompact, hconn, htheta, _, T, hT, c, m, hg, hinc, hLie,
    ⟨e, he, _⟩, hr⟩ := CartanPolar.cartanPolar (E := E) (G := G) d hZ
  obtain ⟨b, hb, B, cb, mb, gb, _, _, F, Fbar, cq, cqbar, mq, mqbar, ht2, hsc,
    _, _, hq, _, hexp, _⟩ := CartanQuotient.cartanQuotient (E := E) (G := G) d hZ
  have hab : b = a := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    exact DFunLike.ext _ _ fun x => (hb g x).trans (ha g x).symm
  subst b
  exact ⟨a, ha, htheta, hcompact, hconn, T, hT, c, m, hg, hinc, hLie, ⟨e, he⟩, hr,
    F, cq, mq, ht2, hsc, hq, hexp⟩

private theorem quotientSmoothStructure
    {E G F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]
    (K : Subgroup G) [T2Space (G ⧸ K)] [SecondCountableTopology (G ⧸ K)]
    (c c' : ChartedSpace E G) (q : ChartedSpace F (G ⧸ K)) (q' : ChartedSpace F' (G ⧸ K))
    (hc : SameSmoothStructure 𝓘(ℝ, E) 𝓘(ℝ, E) G c c')
    (m : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ G _ c)
    (m' : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ G _ c')
    (mq : @IsManifold ℝ _ F _ _ F _ 𝓘(ℝ, F) ∞ (G ⧸ K) _ q)
    (mq' : @IsManifold ℝ _ F' _ _ F' _ 𝓘(ℝ, F') ∞ (G ⧸ K) _ q')
    (hq : letI := c; letI := q
          SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ K))
    (hq' : letI := c'; letI := q'
           SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F') (QuotientGroup.mk : G → G ⧸ K)) :
    SameSmoothStructure 𝓘(ℝ, F) 𝓘(ℝ, F') (G ⧸ K) q q' := by
  obtain ⟨e, he⟩ := hc
  let er := @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _ _ _ G _ c G _ c' ∞ e
  have he' (g : G) : er.symm g = g :=
    (he (er.symm g)).symm.trans (er.apply_symm_apply g)
  have hes := @Diffeomorph.contMDiff ℝ _ E _ _ E _ _ E _ E _ _ _ G _ c G _ c' ∞ e
  have hes' := @Diffeomorph.contMDiff_invFun ℝ _ E _ _ E _ _ E _ E _ _ _ G _ c G _ c' ∞ e
  refine ⟨⟨Equiv.refl _, ?_, ?_⟩, fun _ => rfl⟩
  · letI := c
    letI := m
    letI := q
    letI := mq
    letI := q'
    letI := mq'
    exact (surjectiveSubmersion_contMDiff_iff (E := E) (F := F) (G := F') hq QuotientGroup.mk_surjective id).2
      ((@ContMDiff.comp ℝ _ E _ _ E _ _ G _ E _ _ E _ _ G _
        F' _ _ F' _ _ (G ⧸ K) _ c c' q' _ _ _ hq'.1 hes).congr fun g => congrArg QuotientGroup.mk (he g).symm)
  · letI := c'
    letI := m'
    letI := q'
    letI := mq'
    letI := q
    letI := mq
    exact (surjectiveSubmersion_contMDiff_iff (E := E) (F := F') (G := F) hq' QuotientGroup.mk_surjective id).2
      ((@ContMDiff.comp ℝ _ E _ _ E _ _ G _ E _ _ E _ _ G _
        F _ _ F _ _ (G ⧸ K) _ c' c q _ _ _ hq.1 hes').congr fun g => congrArg QuotientGroup.mk (he' g).symm)

open scoped Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.SpecialLinearCartan (SL Mat slMatrix)
open Specs.GeoEleven.D01.SpecialLinearQuotient
open Specs.GeoEleven.MatrixModels

attribute [local instance] LieRing.ofAssociativeRing

open private sliceAtlas_smoothInclusion from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EmbeddedCharts
open private orthogonal_closed from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearQuotient

private def transportCartanData
    {L M : Type*} [LieRing L] [LieRing M] [LieAlgebra ℝ L] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (d : Data M) : Data L where
  radical_eq_bot := by
    rw [D02.SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate]
    have hM := (D02.SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate ℝ M).mp
      d.radical_eq_bot
    constructor
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply hM.1
      intro y
      obtain ⟨y, rfl⟩ := e.surjective y
      exact (LieAlgebra.killingForm_of_equiv_apply e x y).trans (hx y)
    · intro y hy
      apply e.injective
      rw [map_zero]
      apply hM.2
      intro x
      obtain ⟨x, rfl⟩ := e.surjective x
      exact (LieAlgebra.killingForm_of_equiv_apply e x y).trans (hy x)
  theta := (e.trans d.theta).trans e.symm
  involutive := by
    intro x
    simp [d.involutive (e x)]
  positive := by
    intro x hx
    have hp := d.positive (e x) (fun h => hx (e.injective (h.trans (map_zero e).symm)))
    change 0 < -killingForm ℝ M (e x) (d.theta (e x)) at hp
    change 0 < -killingForm ℝ L x (e.symm (d.theta (e x)))
    rwa [← LieAlgebra.killingForm_of_equiv_apply e x (e.symm (d.theta (e x))),
      e.apply_symm_apply]

open private det_sl ofDetOne slMatrix_ofDetOne slMatrix_injective
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearCartan
open private mem_orthogonal from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearQuotient

private def transposeInverseHom (n : ℕ) : SL n →* SL n where
  toFun g := ofDetOne (slMatrix g⁻¹).transpose (by rw [Matrix.det_transpose, det_sl])
  map_one' := slMatrix_injective (by rw [slMatrix_ofDetOne, inv_one, map_one,
    Matrix.transpose_one])
  map_mul' a b := slMatrix_injective (by
    simp only [slMatrix_ofDetOne, mul_inv_rev, map_mul, Matrix.transpose_mul])

private theorem transposeInverseHom_matrix {n : ℕ} (g : SL n) :
    slMatrix (transposeInverseHom n g) = (slMatrix g⁻¹).transpose :=
  slMatrix_ofDetOne _ _

private theorem transposeInverseHom_fixed {n : ℕ} (g : SL n) :
    transposeInverseHom n g = g ↔ g ∈ orthogonal n := by
  rw [mem_orthogonal]
  have h : slMatrix g⁻¹ * slMatrix g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h' : slMatrix g * slMatrix g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  constructor
  · intro hg
    have he : (slMatrix g).transpose = slMatrix g⁻¹ := by
      rw [← Matrix.transpose_transpose (slMatrix g⁻¹), ← transposeInverseHom_matrix, hg]
    rwa [he]
  · intro hg
    apply slMatrix_injective
    rw [transposeInverseHom_matrix]
    have he : (slMatrix g).transpose = slMatrix g⁻¹ := by
      calc
        _ = (slMatrix g).transpose * (slMatrix g * slMatrix g⁻¹) := by rw [h', mul_one]
        _ = _ := by rw [← mul_assoc, hg, one_mul]
    rw [← he, Matrix.transpose_transpose]

private theorem transposeInverseHom_involutive (n : ℕ) :
    Function.Involutive (transposeInverseHom n) := by
  intro g
  apply slMatrix_injective
  rw [transposeInverseHom_matrix, ← map_inv, transposeInverseHom_matrix, inv_inv,
    Matrix.transpose_transpose]

private def transposeInverse (n : ℕ) : SL n ≃* SL n :=
  { transposeInverseHom n with
    invFun := transposeInverseHom n
    left_inv := transposeInverseHom_involutive n
    right_inv := transposeInverseHom_involutive n }

private theorem specialLinearSymmetricPair
    (n : ℕ) (hn : 1 ≤ n)
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [ChartedSpace A (SL n)] [LieGroup 𝓘(ℝ, A) ∞ (SL n)]
    (hc : letI := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
          IsSliceAtlas (E := Mat n) B (SLValue n ℝ : Set (GLValue n ℝ))
            (inferInstance : ChartedSpace A (SL n)))
    (hEmb : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n))) :
    let L := GroupLieAlgebra 𝓘(ℝ, A) (SL n)
    letI : LieRing L := TangentLie.tangentLieRingValue (E := A) (G := SL n)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
    ∀ (e : L ≃ₗ⁅ℝ⁆ SpecialLinearKilling.SLAlgebra n) (d : Data L),
      (∀ v, (e v).val = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n)) 1 v) →
      (∀ v, (e (d.theta v)).val = -(e v).val.transpose) →
      SpecialLinearSymmetricPair (n := n) (A := A) e d := by
  intro L
  letI : LieRing L := TangentLie.tangentLieRingValue (E := A) (G := SL n)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
  intro e d hder hd
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, Mat n)
  letI : SecondCountableTopology (SL n) := hEmb.2.secondCountableTopology
  letI := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
  letI : SecondCountableTopology (GLValue n ℝ) :=
    (MatrixModels.matrixVal_isOpenEmbedding n ℝ).isEmbedding.secondCountableTopology
  let T : Mat n →L[ℝ] Mat n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hT : ContMDiff J J ∞ T := T.contDiff.contMDiff
  have hi := contMDiff_inv I ∞ (G := SL n)
  have hcomp : (slMatrix (n := n)) ∘ transposeInverse n = T ∘ slMatrix ∘ Inv.inv :=
    funext transposeInverseHom_matrix
  have hsm : ContMDiff I I ∞ (transposeInverse n) := by
    have hs := hT.comp (hEmb.1.1.comp hi)
    rw [← hcomp] at hs
    have hinc : ContMDiff I J ∞
        ((Subtype.val : SL n → GLValue n ℝ) ∘ transposeInverse n) :=
      ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hs
    intro x
    exact embeddedSliceFactor hc _ x (hinc x)
  have hdiff (v : L) :
      LieGroups.groupHomDifferentialValue (transposeInverse n).toMonoidHom v = d.theta v := by
    apply e.injective
    apply Subtype.ext
    change (e (LieGroups.groupHomDifferentialValue (transposeInverse n).toMonoidHom v)).val =
      (e (d.theta v)).val
    rw [hder, hd]
    have hval := GeoEleven.groupHomDifferential_apply (E := A) (F := A)
      (transposeInverse n).toMonoidHom v
    change LieGroups.groupHomDifferentialValue (transposeInverse n).toMonoidHom v =
      (show L from mfderiv I I (transposeInverse n : SL n → SL n) 1 v) at hval
    rw [hval]
    have hs1 : transposeInverse n 1 = 1 := map_one _
    rw [← mfderiv_comp_apply_of_eq (1 : SL n) (hEmb.1.1.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp)) hs1, hcomp]
    have hi1 : (1 : SL n)⁻¹ = 1 := inv_one
    rw [mfderiv_comp_apply_of_eq (1 : SL n) (hT.mdifferentiableAt (by simp))
      ((hEmb.1.1.comp hi).mdifferentiableAt (by simp)) rfl,
      mfderiv_comp_apply_of_eq (1 : SL n) (hEmb.1.1.mdifferentiableAt (by simp))
        (hi.mdifferentiableAt (by simp)) hi1]
    have hneg : (show L from mfderiv I I (fun x : SL n => x⁻¹) 1 v) = -v := by
      exact DFunLike.congr_fun (GeoEleven.mfderiv_inv_one (E := A) (G := SL n)) v
    have htrans (x : Mat n) : mfderiv J J T x = T := by
      change mfderiv 𝓘(ℝ, Mat n) 𝓘(ℝ, Mat n) T x = T
      rw [mfderiv_eq_fderiv, T.fderiv]
      exact ContinuousLinearMap.ext fun _ => rfl
    let x : Mat n := ((slMatrix (n := n)) ∘ (Inv.inv : SL n → SL n)) 1
    calc
      _ = mfderiv J J T x (mfderiv I J slMatrix 1 (-v)) :=
        congrArg (fun w : L => (show Mat n from mfderiv J J T x (mfderiv I J slMatrix 1 w))) hneg
      _ = T ((e (-v)).val) := by
        have h₁ := DFunLike.congr_fun (htrans x) (mfderiv I J slMatrix 1 (-v))
        exact h₁.trans (congrArg T (hder (-v)).symm)
      _ = _ := by
        rw [map_neg]
        change T (-(e v).val) = _
        rw [map_neg]
        rfl
  let P := pValue L d
  have hp (v : L) : v ∈ P ↔ (e v).val.transpose = (e v).val := by
    change v ∈ Module.End.eigenspace d.theta.toLinearEquiv.toLinearMap (-1) ↔ _
    rw [Module.End.mem_eigenspace_iff, neg_one_smul]
    constructor
    · intro hv
      change d.theta v = -v at hv
      have he := congrArg (fun y : L => (e y).val) hv
      change (e (d.theta v)).val = (e (-v)).val at he
      rw [hd, map_neg] at he
      exact neg_injective he
    · intro hv
      apply e.injective
      apply Subtype.ext
      change (e (d.theta v)).val = (e (-v)).val
      rw [hd, hv, map_neg]
      rfl
  let ad (k : orthogonal n) (v : L) : L := Adjoint.adjointLinearValue (E := A) k.val v
  have had (k : orthogonal n) (v : L) :
      (e (ad k v)).val = slMatrix k.val * (e v).val * slMatrix k.val⁻¹ := by
    rw [hder, hder]
    exact GeoEleven.adjoint_of_unitsHom (SLValue n ℝ).subtype
      (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hEmb.1.1) k.val v
  have hortho (k : orthogonal n) : (slMatrix k.val).transpose = slMatrix k.val⁻¹ := by
    have he := transposeInverseHom_fixed k.val |>.2 k.property
    rw [← Matrix.transpose_transpose (slMatrix k.val⁻¹), ← transposeInverseHom_matrix, he]
  have hstable (k : orthogonal n) (v : P) : ad k v.val ∈ P := by
    rw [hp, had, Matrix.transpose_mul, Matrix.transpose_mul,
      ← hortho, Matrix.transpose_transpose, (hp v.val).1 v.property, mul_assoc, hortho]
  let b : LinearMap.BilinForm ℝ P :=
    LinearMap.mk₂ ℝ (fun v w : P => Matrix.trace ((e v.val).val * (e w.val).val))
      (by intros; simp [map_add, add_mul])
      (by intros; simp [map_smul])
      (by intros; simp [map_add, mul_add])
      (by intros; simp [map_smul])
  have hK (v w : P) : killingForm ℝ L v.val w.val = 2 * (n : ℝ) * b v w := by
    rw [← LieAlgebra.killingForm_of_equiv_apply e, SpecialLinearKilling.killingForm_eq n hn]
    rfl
  refine ⟨⟨transposeInverse n, hsm, transposeInverseHom_involutive n,
    transposeInverseHom_matrix, transposeInverseHom_fixed, hdiff⟩, hp, hstable,
    b, fun _ _ => rfl, ?_, ?_, ?_, hK⟩
  · intro v w
    change Matrix.trace ((e v.val).val * (e w.val).val) =
      Matrix.trace ((e w.val).val * (e v.val).val)
    exact Matrix.trace_mul_comm _ _
  · intro v hv
    have htheta : d.theta v.val = -v.val := by
      have h := Module.End.mem_eigenspace_iff.mp v.property
      change d.theta v.val = (-1 : ℝ) • v.val at h
      rwa [neg_one_smul] at h
    have hpos := d.positive v.val (fun h => hv (Subtype.ext h))
    change 0 < -killingForm ℝ L v.val (d.theta v.val) at hpos
    rw [htheta, map_neg, neg_neg, hK] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  · intro k v w hv hw
    change Matrix.trace ((e (ad k v.val)).val * (e (ad k w.val)).val) =
      Matrix.trace ((e v.val).val * (e w.val).val)
    rw [had, had]
    let U := slMatrix k.val
    let V := slMatrix k.val⁻¹
    have hVU : V * U = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    let X := (e v.val).val
    let Y := (e w.val).val
    change Matrix.trace ((U * X * V) * (U * Y * V)) = Matrix.trace (X * Y)
    have hmul : (U * X * V) * (U * Y * V) = U * (X * (V * U) * Y) * V := by
      simp only [mul_assoc]
    rw [hmul, hVU, mul_one, Matrix.trace_mul_comm _ V, ← mul_assoc V U, hVU, one_mul]

set_option maxHeartbeats 1000000 in
theorem specialLinear : specialLinearType := by
  intro n hn A B D H
  letI := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
  obtain ⟨⟨c, hc, m, g, hEmb, e, hder⟩, dM, hthetaM, _, _⟩ :=
    SpecialLinearCartan.cartan n hn
  letI : ChartedSpace A (SL n) := c
  letI : IsManifold 𝓘(ℝ, A) ∞ (SL n) := m
  letI : LieGroup 𝓘(ℝ, A) ∞ (SL n) := g
  letI : IsTopologicalGroup (SL n) := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
  letI : SecondCountableTopology (SL n) := hEmb.2.secondCountableTopology
  letI : PathConnectedSpace (SL n) := SpecialLinearCartan.pathConnected n hn
  letI : Finite (Subgroup.center (SL n)) := SpecialLinearCartan.centerFinite n hn
  let L := GroupLieAlgebra 𝓘(ℝ, A) (SL n)
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ A)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := A) (G := SL n)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
  let d := transportCartanData e dM
  have hd (v : L) : (e (d.theta v)).val = -(e v).val.transpose := by
    simpa [d, transportCartanData] using hthetaM (e v)
  obtain ⟨a, ha, _, hcoords⟩ := decomposition (E := A) (G := SL n) d
    (Set.toFinite (Subgroup.center (SL n) : Set (SL n)))
  have hK := SpecialLinearQuotient.cartanSO n hn hEmb e hder d hd a ha
  rw [hK] at hcoords
  refine ⟨c, hc, m, g, e, d, hder, hd, hcoords,
    specialLinearSymmetricPair n hn hc hEmb e d hder hd, ?_⟩
  intro F q mq hq
  obtain ⟨c', hc', m', g', F', q', mq', hq', h, s, hs, ms, hS, f, hf, hroot⟩ :=
    SpecialLinearQuotient.quotient n hn
  letI : SecondCountableTopology (GLValue n ℝ) :=
    (MatrixModels.matrixVal_isOpenEmbedding n ℝ).isEmbedding.secondCountableTopology
  have hSL : SameSmoothStructure 𝓘(ℝ, A) 𝓘(ℝ, A) (SL n) c c' := by
    have hi := by
      letI : ChartedSpace A (SL n) := c
      letI : IsManifold 𝓘(ℝ, A) ∞ (SL n) := m
      exact sliceAtlas_smoothInclusion hc
    have hi' := by
      letI : ChartedSpace A (SL n) := c'
      letI : IsManifold 𝓘(ℝ, A) ∞ (SL n) := m'
      exact sliceAtlas_smoothInclusion hc'
    refine ⟨@Diffeomorph.mk ℝ _ A _ _ A _ _ A _ A _ _ _
      (SL n) _ c (SL n) _ c' ∞ (Equiv.refl _) ?_ ?_, fun _ => rfl⟩
    · intro x
      exact @embeddedSliceFactor (Mat n) A B (GLValue n ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (SLValue n ℝ) c' m' hc' A (SL n) _ _ _ _ _ _ c m id x (hi x)
    · intro x
      exact @embeddedSliceFactor (Mat n) A B (GLValue n ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (SLValue n ℝ) c m hc A (SL n) _ _ _ _ _ _ c' m' id x (hi' x)
  letI : T2Space (SL n ⧸ H) := C03.t2Space_coset H (orthogonal_closed n)
  letI : SecondCountableTopology (SL n ⧸ H) := C03.secondCountableTopology_coset H
  obtain ⟨b, hb⟩ := quotientSmoothStructure H c c' q q' hSL m m' mq mq' hq hq'
  letI : ChartedSpace F (SL n ⧸ H) := q
  letI : ChartedSpace F' (SL n ⧸ H) := q'
  letI : ChartedSpace D (positiveDetOne h) := s
  refine ⟨h, s, hs, ms, hS, b.trans f, fun a => ?_, fun Q => ?_⟩
  · change matrix (f (b (QuotientGroup.mk a))) = _
    rw [hb, hf]
  · obtain ⟨p, hp, hsq, hu, hqroot⟩ := hroot Q
    refine ⟨p, hp, hsq, hu, ?_⟩
    change b.symm (f.symm Q) = _
    apply b.injective
    change b (b.symm (f.symm Q)) = b (QuotientGroup.mk p)
    rw [b.apply_symm_apply, hqroot, hb]

end GeoEleven.D01.CartanDecomposition
