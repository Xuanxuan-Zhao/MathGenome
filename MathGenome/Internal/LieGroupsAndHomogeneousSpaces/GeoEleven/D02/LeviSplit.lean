import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LeviProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieIII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SplitKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SolvableIntegration

open scoped ContDiff Manifold

namespace GeoEleven.D02.LeviSplit

open Specs.GeoEleven.TangentLie

private theorem radical_eq_bot_of_equiv {U W : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    (e : U ≃ₗ⁅ℝ⁆ W) (hW : LieAlgebra.radical ℝ W = ⊥) :
    LieAlgebra.radical ℝ U = ⊥ := by
  let A := LieAlgebra.radical ℝ U
  let C := A.map e.toLieHom
  have hC : C.toLieSubalgebra = A.toLieSubalgebra.map e.toLieHom := by
    apply SetLike.ext
    intro x
    change x ∈ C.toSubmodule ↔ x ∈ A.toSubmodule.map e.toLinearMap
    rw [LieIdeal.coe_map_of_surjective e.surjective]
  have hsolv : LieAlgebra.IsSolvable C.toLieSubalgebra := by
    rw [hC]
    exact (LieAlgebra.solvable_iff_equiv_solvable
      (A.toLieSubalgebra.equivMapOfInjective e.toLieHom e.injective)).mp
      (show LieAlgebra.IsSolvable A from inferInstance)
  apply LieIdeal.bot_of_map_eq_bot (f := e.toLieHom) e.injective
  apply le_antisymm _ bot_le
  rw [← hW]
  exact (LieAlgebra.LieIdeal.solvable_iff_le_radical ℝ W C).mp hsolv

set_option backward.isDefEq.respectTransparency false in
theorem leviSplit : Specs.GeoEleven.D02.LeviSplit.leviSplitType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I V rad L e he
  let := tangentLieRingValue (E := E) (G := G)
  let := tangentLieAlgebraValue (E := E) (G := G)
  let : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨hsemi, _, P, hPsplit, hPker, hPquot⟩ := LeviProjection.levi_projection V L e he
  have hex := (GeoEleven.D02.lieIII.{0, 0, 0, 0, _}).1 L
  obtain ⟨F, S, nF, sF, fF, gS, tS, t2S, scS, cS, spS, chS, mS, lgS, ⟨mark⟩⟩ := hex
  let J := 𝓘(ℝ, F)
  let := tangentLieRingValue (E := F) (G := S)
  let := tangentLieAlgebraValue (E := F) (G := S)
  let projection := mark.symm.toLieHom.comp P
  let inclusion := L.incl.comp mark.toLieHom
  obtain ⟨p, hp, _, _⟩ := LieII.existsUnique_integratingHom (E := E) (G := G)
    (F := F) (H := S) projection
  obtain ⟨i, hi, _, _⟩ := LieII.existsUnique_integratingHom (E := F) (G := S)
    (F := E) (H := G) inclusion
  have hproj (v : V) : mark (groupHomDifferential p.val v) = P v := by
    change mark (Specs.GeoEleven.LieGroups.groupHomDifferentialValue p.val v) = _
    rw [hp]
    exact mark.apply_symm_apply (P v)
  have hincl (v : GroupLieAlgebra J S) : groupHomDifferential i.val v = (mark v : V) :=
    hi v
  -- The identity differential determines the composite on the connected factor.
  have hcomp : p.val.comp i.val = MonoidHom.id S := by
    apply hom_eq_of_differential_eq (E := F) (F := F) (p.val.comp i.val) (MonoidHom.id S)
      (p.property.comp i.property) contMDiff_id
    apply ContinuousLinearMap.ext
    intro v
    rw [groupHomDifferential_comp i.val p.val i.property p.property,
      groupHomDifferential_id]
    apply mark.injective
    change mark (groupHomDifferential p.val (groupHomDifferential i.val v)) = mark v
    rw [hproj, hincl]
    exact DFunLike.congr_fun hPsplit (mark v)
  have hsection : Function.RightInverse i.val p.val := fun s => DFunLike.congr_fun hcomp s
  have hpcomp : (p.val : G → S) ∘ i.val = id := funext hsection
  have hiemb : SmoothEmbedding J I (i.val : S → G) := by
    refine ⟨⟨i.property, fun s => ?_⟩,
      hsection.isEmbedding p.property.continuous i.property.continuous⟩
    have hleft : Function.LeftInverse (mfderiv I J p.val (i.val s)) (mfderiv J I i.val s) := by
      intro v
      have hchain := mfderiv_comp_apply s
        (p.property.mdifferentiableAt (by simp)) (i.property.mdifferentiableAt (by simp)) v
      rw [hpcomp, mfderiv_id] at hchain
      exact hchain.symm
    exact hleft.injective
  have hfixed : (i.val.range : Set G) = {x | i.val (p.val x) = x} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact congrArg i.val (hsection s)
    · intro hx
      exact ⟨p.val x, hx⟩
  have hclosed : IsClosed (i.val.range : Set G) := by
    rw [hfixed]
    exact isClosed_eq (i.property.continuous.comp p.property.continuous) continuous_id
  have hsub := SplitKernel.submersion p.val i.val p.property i.property hsection i.val.map_one
  have hsemiS : LieAlgebra.radical ℝ (GroupLieAlgebra J S) = ⊥ :=
    radical_eq_bot_of_equiv mark hsemi
  -- Equip the kernel with the embedded structure on the radical model.
  obtain ⟨hRclosed, N, hN, c, m, g, hRemb, ⟨mR, hmR⟩, ⟨d, hd, hdinv⟩, hconn, hsimply⟩ :=
    SplitKernel.decomposition p.val i.val p.property i.property hsection i.val.map_one
  have hNrad : N = rad.toLieSubalgebra := by
    apply SetLike.ext
    intro v
    change v ∈ N.toSubmodule ↔ v ∈ rad
    rw [hN, show rad = P.ker from hPker.symm]
    change groupHomDifferential p.val v = 0 ↔ P v = 0
    rw [← hproj, ← map_zero mark]
    exact mark.injective.eq_iff.symm
  subst N
  let R := p.val.ker
  let K : Submodule ℝ E := rad.toSubmodule
  let B := 𝓘(ℝ, K)
  let : ChartedSpace K R := c
  let : IsManifold B ∞ R := m
  let : LieGroup B ∞ R := g
  let : SecondCountableTopology R := inferInstanceAs
    (SecondCountableTopology (↥(p.val.ker : Set G)))
  let : ConnectedSpace R := hconn inferInstance
  let : SimplyConnectedSpace R := hsimply inferInstance
  let := tangentLieRingValue (E := K) (G := R)
  let := tangentLieAlgebraValue (E := K) (G := R)
  have hsolv : Group.IsSolvable R :=
    SolvableIntegration.isSolvable (E := K) (G := R)
      ((LieAlgebra.solvable_iff_equiv_solvable (R := ℝ) mR).mpr
        (show LieAlgebra.IsSolvable rad from inferInstance))
  -- Conjugation preserves the kernel, and the product coordinates make it smooth.
  let toNormalizer : G →* Subgroup.normalizer (R : Set G) :=
    (MonoidHom.id G).codRestrict _
      (fun x => by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top x)
  let α : S →* MulAut R := (R.normalizerMonoidHom.comp toNormalizer).comp i.val
  have hα (s : S) (r : R) : (α s r : G) = i.val s * (r : G) * (i.val s)⁻¹ := rfl
  have hr (r : R) : (d.symm (r : G)).1 = r := by
    apply Subtype.ext
    rw [(hdinv r).1, MonoidHom.mem_ker.mp r.property, map_one, inv_one, mul_one]
  have hαsmooth : ContMDiff (J.prod B) B ∞ (fun x : S × R => α x.1 x.2) := by
    have hs : ContMDiff (J.prod B) I ∞ (fun x : S × R => i.val x.1) :=
      i.property.comp contMDiff_fst
    have hn : ContMDiff (J.prod B) I ∞ (fun x : S × R => (x.2 : G)) :=
      hRemb.1.1.comp contMDiff_snd
    have h : ContMDiff (J.prod B) B ∞
        (fun x : S × R => (d.symm (i.val x.1 * (x.2 : G) * (i.val x.1)⁻¹)).1) :=
      contMDiff_fst.comp (d.symm.contMDiff.comp ((hs.mul hn).mul hs.inv))
    convert h using 1
    funext x
    rw [← hα, hr]
  let f : (R ⋊[α] S) ≃* G :=
    { (SemidirectProduct.equivProd.trans d.toEquiv) with
      map_mul' := by
        intro x y
        change d ((x * y).left, (x * y).right) = d (x.left, x.right) * d (y.left, y.right)
        simp only [hd, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          Subgroup.coe_mul, hα, map_mul, mul_assoc, inv_mul_cancel_left] }
  exact ⟨F, S, nF, sF, fF, gS, tS, t2S, scS, cS, spS, chS, mS, lgS, mark, p, i,
    fun v => (congrArg e (hproj v)).trans (hPquot v), hincl, hsemiS, hsection, hsub,
    hiemb, hclosed, hfixed, hRclosed, inferInstance, inferInstance, inferInstance, hsolv, c, m, g,
    hRemb, ⟨mR, hmR⟩, α, d, f, hα, hαsmooth, hd, hdinv, fun _ => rfl⟩

end GeoEleven.D02.LeviSplit
