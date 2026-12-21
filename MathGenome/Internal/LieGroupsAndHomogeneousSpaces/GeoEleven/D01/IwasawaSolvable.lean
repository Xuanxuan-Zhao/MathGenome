import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaSolvable
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointA
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointN
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped ContDiff Manifold Matrix.Norms.Operator
open Set Topology Function NormedSpace

noncomputable section

namespace GeoEleven.D01.IwasawaSolvable

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.IwasawaAdjointN (adEnd expAd)
open Specs.GeoEleven.D01.IwasawaSolvable
open Specs.GeoEleven.UnitriangularLog

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private expAd_val expAd_neg adEnd_apply adLie adLie_eq adLie_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointN
open private exp_sub_one_mem from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.UnitriangularLog
open private isClosed_diagonalExp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointA

universe u

private theorem smooth_subgroup_lift
    {E G W F M : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {S : Subgroup G} (hS : IsClosed (S : Set G))
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [c : ChartedSpace W S] [IsManifold 𝓘(ℝ, W) ∞ S]
    (hEmb : SmoothEmbedding 𝓘(ℝ, W) 𝓘(ℝ, E) (S.subtype : S → G))
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M]
    (f : M → G) (hf : ∀ x, f x ∈ S) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, W) ∞ (fun x => (⟨f x, hf x⟩ : S)) := by
  obtain ⟨K, _, d, dm, _, _, _, hfactor, hunique⟩ := closedSubgroup (E := E) S hS
  obtain ⟨q, hq⟩ := hunique c ⟨inferInstance, hEmb⟩
  have heq : (fun x => (⟨f x, hf x⟩ : S)) =
      (q.symm : S → S) ∘ (fun x => (⟨f x, hf x⟩ : S)) := by
    funext x
    exact (q.apply_symm_apply _).symm.trans (hq _)
  exact heq.symm ▸ q.symm.contMDiff.comp (hfactor f hf hs)

private theorem matrix_of_orthogonal {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {k : ℕ} (d : CartanData.Data L)
    (b : Module.Basis (Fin k) ℝ L)
    (hb : ∀ i j, CartanData.cartanFormValue L d.theta (b i) (b j) = if i = j then 1 else 0)
    (f : L →ₗ[ℝ] L)
    (hf : ∀ x y, CartanData.cartanFormValue L d.theta (f x) (f y) =
      CartanData.cartanFormValue L d.theta x y) :
    let M := LinearMap.toMatrixAlgEquiv b f
    M.transpose * M = 1 := by
  classical
  dsimp only
  ext i j
  let Q := CartanData.cartanFormValue L d.theta
  have pairing (x y : L) : Q x y = ∑ k, b.repr x k * b.repr y k := by
    have left (x : L) (k : Fin _) : Q x (b k) = b.repr x k := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [LinearMap.map_sum₂, LinearMap.map_smul₂, hb, Q, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, left, smul_eq_mul, mul_comm]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, LinearMap.toMatrixAlgEquiv_apply]
  rw [← pairing, hf]
  exact hb i j

private theorem fderiv_exp_product_zero
    {E F R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (A : E →L[ℝ] R) (B : F →L[ℝ] R) (v : E × F) :
    fderiv ℝ (fun z : E × F => exp (A z.1) * exp (B z.2)) 0 v = A v.1 + B v.2 := by
  let P₁ : E × F →L[ℝ] R := A.comp (ContinuousLinearMap.fst ℝ E F)
  let P₂ : E × F →L[ℝ] R := B.comp (ContinuousLinearMap.snd ℝ E F)
  have hexp : HasFDerivAt (exp : R → R) (ContinuousLinearMap.id ℝ R) 0 := hasFDerivAt_exp_zero
  have h (P : E × F →L[ℝ] R) : HasFDerivAt (exp ∘ P) P 0 := by
    have hP : HasFDerivAt exp (ContinuousLinearMap.id ℝ R) (P 0) := by simpa using hexp
    simpa using hP.comp (0 : E × F) P.hasFDerivAt
  change fderiv ℝ ((exp ∘ P₁) * (exp ∘ P₂)) 0 v = _
  rw [((h P₁).mul' (h P₂)).fderiv]
  simp [P₁, P₂, add_comm]

private theorem mfderiv_exp_product_zero
    {E F R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (A : E →L[ℝ] R) (B : F →L[ℝ] R) (v : E × F) :
    (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R)
      (fun z : E × F => exp (A z.1) * exp (B z.2)) 0 v : R) = A v.1 + B v.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  exact fderiv_exp_product_zero A B v

set_option maxHeartbeats 1500000 in
theorem solvable : solvableType.{u} := by
  classical
  intro L _ _ _ d a ha H₀ hreg H V c lg hEmb
  let R := End L
  let U := Rˣ
  let I := 𝓘(ℝ, R)
  let J := 𝓘(ℝ, V)
  let : T2Space U := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology U := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : T2Space H := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  obtain ⟨n, N, hn, hN, hNm, VN, cN, gN, hNE, ⟨eN, heN⟩, _, hnormal⟩ :=
    GeoEleven.D01.IwasawaAdjointN.adjointN d a ha H₀ hreg V hEmb
  obtain ⟨b, χ, hbOrth, hb, _, hbN⟩ :=
    GeoEleven.D01.IwasawaAlgebra.ordered_joint_basis L d a ha H₀ hreg
  let k := Module.finrank ℝ L
  let ι := Fin k
  let m : R ≃ₐ[ℝ] Mat k :=
    (Module.End.toContinuousLinearMap L).symm.trans (LinearMap.toMatrixAlgEquiv b)
  let w : a →ₗ[ℝ] (ι → ℝ) := LinearMap.pi χ
  let M : U → Mat k := fun u => m u.val
  have hM : Continuous M := m.toLinearMap.continuous_of_finiteDimensional.comp Units.continuous_val
  let F : L → H := fun x => ⟨expAd x, GeoEleven.D01.IwasawaAdjointN.expAd_mem x⟩
  have hdiag (x : a) : m (adEnd (x : L)) = Matrix.diagonal (w x) := by
    ext i j
    change LinearMap.toMatrixAlgEquiv b (adEnd (x : L)).toLinearMap i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    have hj := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hb j) x)
    change ⁅(x : L), b j⁆ = χ j x • b j at hj
    change b.repr (adEnd (x : L) (b j)) i = _
    rw [adEnd_apply, hj, map_smul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp [w]
    · rw [Matrix.diagonal_apply_ne _ hij]
      change (χ j x) • (Finsupp.single j (1 : ℝ)) i = 0
      rw [Finsupp.single_eq_of_ne hij, smul_zero]
  have hw : Injective w := by
    intro x y hxy
    have h := m.injective ((hdiag x).trans ((congrArg Matrix.diagonal hxy).trans (hdiag y).symm))
    rw [← adLie_eq, ← adLie_eq] at h
    exact Subtype.ext (adLie_injective d h)
  obtain ⟨s, hs⟩ := w.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hw)
  have hsw (x : a) : s (w x) = x := DFunLike.congr_fun hs x
  let : CompleteSpace (Mat k) := FiniteDimensional.complete ℝ _
  let : NormedAlgebra ℚ (Mat k) := NormedAlgebra.restrictScalars ℚ ℝ _
  have mapExp (x : L) : M (F x).val = exp (m (adEnd x)) := by
    change m ((expAd x).val) = _
    rw [expAd_val, NormedSpace.map_exp m m.toLinearMap.continuous_of_finiteDimensional]
  have hFA (x : a) : M (F x).val = Matrix.diagonal (fun i => Real.exp (w x i)) := by
    rw [mapExp, hdiag, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  have hFzero : F 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (expAd (0 : L)).val = 1
    rw [expAd_val, ← adLie_eq, map_zero, exp_zero]
  have hFadd (x y : a) : F (x + y : a) = F x * F y := by
    have hcomm : Commute (adEnd (x : L)) (adEnd (y : L)) := by
      apply m.injective
      simp only [map_mul, hdiag, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact mul_comm _ _
    apply Subtype.ext
    apply Units.ext
    change (expAd ((x : L) + y)).val = (expAd (x : L)).val * (expAd (y : L)).val
    simpa only [expAd_val, ← adLie_eq, map_add] using exp_add_of_commute hcomm
  let A : Subgroup H :=
    { carrier := range (fun x : a => F x)
      one_mem' := ⟨0, hFzero⟩
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, hFadd x y⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-x, Subtype.ext (expAd_neg (x : L))⟩ }
  have hAm (g : H) : g ∈ A ↔ ∃ x : a, expAd (x : L) = g.val :=
    ⟨fun ⟨x, h⟩ => ⟨x, congrArg Subtype.val h⟩, fun ⟨x, h⟩ => ⟨x, Subtype.ext h⟩⟩
  have hAclosedAmbient : IsClosed (Subtype.val '' (A : Set H)) := by
    convert isClosed_diagonalExp m w using 1
    ext u
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, hFA x⟩
    · rintro ⟨x, hx⟩
      exact ⟨F x, mem_range_self x, Units.ext (m.injective ((hFA x).trans hx.symm))⟩
  have hA : IsClosed (A : Set H) := by
    simpa only [preimage_image_eq _ Subtype.val_injective] using
      hAclosedAmbient.preimage (continuous_subtype_val : Continuous (Subtype.val : H → U))
  have hNmat (v : N) : M v.val.val - 1 ∈ strictUpperValue k := by
    obtain ⟨y, hy⟩ := (hNm v.val).mp v.property
    have hy' : (y : L) ∈ IwasawaAlgebra.positiveSubspaceValue L a H₀ := by
      rw [← hn]
      exact y.property
    have hyTri : m (adEnd (y : L)) ∈ strictUpperValue k := by
      intro i j hij
      change LinearMap.toMatrixAlgEquiv b (adEnd (y : L)).toLinearMap i j = 0
      rw [LinearMap.toMatrixAlgEquiv_apply]
      change b.repr (adEnd (y : L) (b j)) i = 0
      rw [adEnd_apply]
      exact hbN y hy' i j hij
    have heq : v.val = F y := Subtype.ext hy.symm
    rw [heq, mapExp]
    exact exp_sub_one_mem hyTri
  have hNdiag (v : N) (i : ι) : M v.val.val i i = 1 := by
    have h := hNmat v i i le_rfl
    change M v.val.val i i - (1 : Mat k) i i = 0 at h
    simpa using sub_eq_zero.mp h
  have hNupper (v : N) (i j : ι) (hij : j < i) : M v.val.val i j = 0 := by
    have h := hNmat v i j hij.le
    change M v.val.val i j - (1 : Mat k) i j = 0 at h
    simpa [Matrix.one_apply, hij.ne'] using sub_eq_zero.mp h
  let B : Subgroup H :=
    { carrier := range (fun p : A × N => p.1.val * p.2.val)
      one_mem' := ⟨(1, 1), one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨⟨x, y⟩, rfl⟩ ⟨⟨p, q⟩, rfl⟩
        have h : (p.val)⁻¹ * y.val * p.val ∈ N := by
          obtain ⟨z, hz⟩ := (hAm p.val).mp p.property
          have hz' : (p.val⁻¹ : H).val = expAd ((-z : a) : L) := by
            change p.val.val⁻¹ = expAd (-(z : L))
            rw [← hz, expAd_neg]
          have hy := (hnormal (-z) p.val⁻¹ hz' y.val).mpr y.property
          simpa only [inv_inv] using hy
        refine ⟨(x * p, ⟨(p.val)⁻¹ * y.val * p.val, h⟩ * q), ?_⟩
        change (x.val * p.val) * ((p.val⁻¹ * y.val * p.val) * q.val) =
          (x.val * y.val) * (p.val * q.val)
        group
      inv_mem' := by
        rintro _ ⟨⟨x, y⟩, rfl⟩
        obtain ⟨z, hz⟩ := (hAm x.val).mp x.property
        have h := (hnormal z x.val hz.symm (y.val⁻¹)).mpr (N.inv_mem y.property)
        refine ⟨(x⁻¹, ⟨x.val * y.val⁻¹ * x.val⁻¹, h⟩), ?_⟩
        change x.val⁻¹ * (x.val * y.val⁻¹ * x.val⁻¹) = (x.val * y.val)⁻¹
        group }
  have hBmat (x : a) (y : N) :
      M (F x * y.val).val = Matrix.diagonal (fun i => Real.exp (w x i)) * M y.val.val := by
    change m ((F x).val.val * y.val.val) = _
    rw [map_mul]
    exact congrArg (· * M y.val.val) (hFA x)
  have hBd (x : a) (y : N) (i : ι) : M (F x * y.val).val i i = Real.exp (w x i) := by
    rw [hBmat, Matrix.diagonal_mul, hNdiag, mul_one]
  have hBu (g : B) : (M g.val.val).IsUpperTriangular := by
    intro i j hij
    obtain ⟨⟨x, y⟩, hg⟩ := g.property
    obtain ⟨z, hz⟩ := x.property
    change F (z : L) = x.val at hz
    change x.val * y.val = g.val at hg
    rw [← hg, ← hz, hBmat, Matrix.diagonal_mul, hNupper y i j hij, mul_zero]
  let logDiag (u : U) : ι → ℝ := fun i => Real.log (M u i i)
  let coord (u : U) : a := s (logDiag u)
  have hcoord (x : a) (y : N) : coord (F x * y.val).val = x := by
    change s (logDiag _) = x
    refine (congrArg s ?_).trans (hsw x)
    funext i
    change Real.log (M (F x * y.val).val i i) = w x i
    rw [hBd, Real.log_exp]
  let P : Set H := (⋂ i, {g | 0 ≤ M g.val i i}) ∩
    ⋂ i, ⋂ j, ⋂ (_ : j < i), {g | M g.val i j = 0}
  have hentry (i j : ι) : Continuous (fun g : H => M g.val i j) :=
    (continuous_apply_apply i j).comp (hM.comp continuous_subtype_val)
  have hP : IsClosed P :=
    (isClosed_iInter fun i => isClosed_le continuous_const (hentry i i)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (hentry i j) continuous_const)
  have hpos {g : H} (hg : g ∈ P) (i : ι) : 0 < M g.val i i := by
    have hu : (M g.val).IsUpperTriangular := fun j l hjl =>
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hg.2 j) l) hjl
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (g.val.isUnit.map m.toMonoidHom)
    change IsUnit (M g.val).det at hd
    rw [Matrix.det_of_isUpperTriangular hu] at hd
    exact lt_of_le_of_ne (mem_iInter.mp hg.1 i)
      (Finset.prod_ne_zero_iff.mp (isUnit_iff_ne_zero.mp hd) i (Finset.mem_univ i)).symm
  have hBP (g : B) : g.val ∈ P := by
    refine ⟨mem_iInter.mpr fun i => ?_, mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
      mem_iInter.mpr fun hij => hBu g hij⟩
    obtain ⟨⟨x, y⟩, hg⟩ := g.property
    obtain ⟨z, hz⟩ := x.property
    change F (z : L) = x.val at hz
    change x.val * y.val = g.val at hg
    change 0 ≤ M g.val.val i i
    rw [← hg, ← hz, hBd]
    exact (Real.exp_pos _).le
  have hlogContinuous : ContinuousOn (fun g : H => logDiag g.val) P := by
    apply continuousOn_pi.mpr
    intro i g hg
    change ContinuousWithinAt (fun z : H => Real.log (M z.val i i)) P g
    exact (Real.continuousAt_log (hpos hg i).ne').comp_continuousWithinAt
      (f := fun z : H => M z.val i i)
      (hentry i i).continuousWithinAt
  have hsExp : ContDiff ℝ ∞ (exp : R → R) :=
    AnalyticOnNhd.contDiff fun z _ => exp_analytic z
  let DA : a →L[ℝ] R := ((adLie (L := L)).toLinearMap.comp a.subtype).toContinuousLinearMap
  have hAunit : ContMDiff 𝓘(ℝ, a) I ∞ (fun x : a => (F x).val) := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    change ContMDiff 𝓘(ℝ, a) I ∞ (fun x : a => (expAd (x : L)).val)
    simp only [expAd_val, ← adLie_eq]
    exact (hsExp.comp DA.contDiff).contMDiff
  have hFs : ContMDiff 𝓘(ℝ, a) J ∞ (fun x : a => F x) :=
    smooth_subgroup_lift GeoEleven.AutomorphismLie.identityComponentClosed hEmb
      _ (fun x : a => (F x).property) hAunit
  let residual (g : H) : H := (F (coord g.val))⁻¹ * g
  have hres (g : B) : residual g.val ∈ N := by
    obtain ⟨⟨x, y⟩, hg⟩ := g.property
    obtain ⟨z, hz⟩ := x.property
    change F (z : L) = x.val at hz
    change x.val * y.val = g.val at hg
    change (F (coord g.val.val))⁻¹ * g.val ∈ N
    rw [← hg, ← hz, hcoord, inv_mul_cancel_left]
    exact y.property
  let : IsTopologicalGroup H := topologicalGroup_of_lieGroup J ∞
  have hresCont : ContinuousOn residual P :=
    ((hFs.continuous.comp_continuousOn
      (s.toContinuousLinearMap.continuous.comp_continuousOn hlogContinuous)).inv).mul
      continuous_id.continuousOn
  have hBclosed : IsClosed (B : Set H) := by
    convert hresCont.preimage_isClosed_of_isClosed hP hN using 1
    ext g
    constructor
    · intro hg
      exact ⟨hBP ⟨g, hg⟩, hres ⟨g, hg⟩⟩
    · rintro ⟨_, hg⟩
      exact ⟨(⟨F (coord g.val), mem_range_self _⟩, ⟨residual g, hg⟩), mul_inv_cancel_left _ _⟩
  have hBclosedAmbient : IsClosed (Subtype.val '' (B : Set H)) :=
    GeoEleven.AutomorphismLie.identityComponentClosed.isClosedEmbedding_subtypeVal.isClosedMap
      _ hBclosed
  have hCompact (g : B) (hg : g.val.val ∈ AdjointPolar.compactSubgroupValue d) : g = 1 := by
    have hpres := ((GeoEleven.D01.AdjointPolar.compactAndFixed d).2 g.val).2.mp hg
    have horth : (M g.val.val).transpose * M g.val.val = 1 :=
      matrix_of_orthogonal d b hbOrth g.val.val.val.toLinearMap hpres
    have hinv : (M g.val.val).transpose = M (g⁻¹ : B).val.val := by
      have hh : M g.val.val * M (g⁻¹ : B).val.val = 1 := by
        change m g.val.val.val * m (g.val.val⁻¹ : U).val = 1
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      calc
        _ = (M g.val.val).transpose * (M g.val.val * M (g⁻¹ : B).val.val) := by rw [hh, mul_one]
        _ = _ := by rw [← mul_assoc, horth, one_mul]
    have hd : M g.val.val = Matrix.diagonal (fun i => M g.val.val i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      rw [Matrix.diagonal_apply_ne _ hij]
      rcases lt_or_gt_of_ne hij with h | h
      · exact (congrArg (fun T : Mat k => T j i) hinv).trans (hBu (g⁻¹) h)
      · exact hBu g h
    have hdOne (i : ι) : M g.val.val i i = 1 := by
      have hi := congrArg (fun T : Mat k => T i i) horth
      rw [hd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at hi
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
      rcases mul_self_eq_mul_self_iff.mp (hi.trans (mul_one (1 : ℝ)).symm) with h | h
      · exact h
      · linarith [hpos (hBP g) i]
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply m.injective
    change M g.val.val = m 1
    rw [hd, map_one]
    exact (congrArg Matrix.diagonal (funext hdOne)).trans Matrix.diagonal_one
  obtain ⟨WA, _, cA, mA, gA, hAE, _, hAfactor, _⟩ := closedSubgroup.{u, u, u, u, 0} (E := V) A hA
  obtain ⟨WB, _, cB, mB, gB, hBE, _, hBfactor, _⟩ := closedSubgroup.{u, u, u, u, 0} (E := V) B hBclosed
  let VA : Submodule ℝ V := WA.toSubmodule
  let VB : Submodule ℝ V := WB.toSubmodule
  let : ChartedSpace VA A := cA
  let : ChartedSpace VN N := cN
  let : ChartedSpace VB B := cB
  let : LieGroup 𝓘(ℝ, VA) ∞ A := gA
  let : LieGroup 𝓘(ℝ, VN) ∞ N := gN
  let : LieGroup 𝓘(ℝ, VB) ∞ B := gB
  let : T2Space A := IsEmbedding.subtypeVal.t2Space
  let : T2Space N := IsEmbedding.subtypeVal.t2Space
  let : T2Space B := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology A := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology N := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  let IA := 𝓘(ℝ, VA)
  let IN := 𝓘(ℝ, VN)
  let IB := 𝓘(ℝ, VB)
  let X (x : a) : A := ⟨F x, mem_range_self x⟩
  have hXs : ContMDiff 𝓘(ℝ, a) IA ∞ X := hAfactor _ _ hFs
  let Mul (p : A × N) : B := ⟨p.1.val * p.2.val, mem_range_self p⟩
  have hMul : ContMDiff (IA.prod IN) IB ∞ Mul := by
    have hs : ContMDiff (IA.prod IN) J ∞ (fun p : A × N => p.1.val * p.2.val) :=
      (hAE.1.1.comp contMDiff_fst).mul (hNE.1.1.comp contMDiff_snd)
    have hmodel : 𝓘(ℝ, VA × VN) = IA.prod IN := modelWithCornersSelf_prod
    letI : ChartedSpace (VA × VN) (A × N) :=
      (inferInstance : ChartedSpace (ModelProd VA VN) (A × N))
    letI : IsManifold 𝓘(ℝ, VA × VN) ∞ (A × N) := hmodel.symm ▸
      (inferInstance : IsManifold (IA.prod IN) ∞ (A × N))
    rw [← hmodel] at hs ⊢
    exact hBfactor _ _ hs
  have hcs : ContMDiff IB 𝓘(ℝ, a) ∞ (fun g : B => coord g.val.val) := by
    apply s.toContinuousLinearMap.contDiff.contMDiff.comp
    rw [contMDiff_pi_module_iff]
    intro i g
    let ev : Mat k →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Matrix.diagLinearMap ι ℝ ℝ)
    have he : ContMDiff IB 𝓘(ℝ, ℝ) ∞ (fun g : B => M g.val.val i i) :=
      ((ev.comp m.toLinearMap).toContinuousLinearMap.contDiff.contMDiff).comp
        (Units.contMDiff_val.comp (hEmb.1.1.comp hBE.1.1))
    exact (Real.contDiffAt_log.mpr (hpos (hBP g) i).ne').contMDiffAt.comp g (he g)
  let Inv (g : B) : A × N := (X (coord g.val.val), ⟨residual g.val, hres g⟩)
  have hInv : ContMDiff IB (IA.prod IN) ∞ Inv := by
    have hs : ContMDiff IB J ∞ (fun g : B => residual g.val) :=
      (hFs.comp hcs).inv.mul hBE.1.1
    exact (hXs.comp hcs).prodMk (smooth_subgroup_lift hN hNE _ hres hs)
  have hleft : LeftInverse Inv Mul := by
    rintro ⟨x, y⟩
    obtain ⟨z, hz⟩ := x.property
    change F (z : L) = x.val at hz
    have hc : coord (x.val * y.val).val = z := by rw [← hz, hcoord]
    apply Prod.ext
    · exact Subtype.ext ((congrArg (fun t : a => F t) hc).trans hz)
    · apply Subtype.ext
      change (F (coord (x.val * y.val).val))⁻¹ * (x.val * y.val) = y.val
      rw [hc, hz, inv_mul_cancel_left]
  have hright : RightInverse Inv Mul := by
    intro g
    apply Subtype.ext
    exact mul_inv_cancel_left _ _
  let e : Diffeomorph (IA.prod IN) IB (A × N) B ∞ :=
    ⟨⟨Mul, Inv, hleft, hright⟩, hMul, hInv⟩
  refine ⟨A, N, B, hAm, ?_, fun _ => Iff.rfl, hBclosedAmbient, hCompact,
    VA, VN, VB, cA, cN, cB, gA, gN, gB, hAE, hNE, hBE, ?_, e, fun _ => rfl⟩
  · intro g
    rw [hNm]
    constructor
    · rintro ⟨y, hy⟩
      have hm : (y : L) ∈ n.toSubmodule := y.property
      rw [hn] at hm
      exact ⟨⟨y, hm⟩, hy⟩
    · rintro ⟨y, hy⟩
      have hm : (y : L) ∈ n.toSubmodule := by rw [hn]; exact y.property
      exact ⟨⟨y, hm⟩, hy⟩
  · let eA : Diffeomorph 𝓘(ℝ, a) IA a A ∞ := by
      have hl : LeftInverse (fun g : A => coord g.val.val) X := by
        intro x
        simpa only [show ((1 : N) : H) = 1 from rfl, mul_one] using hcoord x (1 : N)
      have hsur : Surjective X := by
        intro g
        obtain ⟨x, hx⟩ := g.property
        exact ⟨x, Subtype.ext hx⟩
      have hsA : ContMDiff IA 𝓘(ℝ, a) ∞ (fun g : A => coord g.val.val) := by
        apply s.toContinuousLinearMap.contDiff.contMDiff.comp
        rw [contMDiff_pi_module_iff]
        intro i g
        let ev : Mat k →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Matrix.diagLinearMap ι ℝ ℝ)
        have he : ContMDiff IA 𝓘(ℝ, ℝ) ∞ (fun g : A => M g.val.val i i) :=
          ((ev.comp m.toLinearMap).toContinuousLinearMap.contDiff.contMDiff).comp
            (Units.contMDiff_val.comp (hEmb.1.1.comp hAE.1.1))
        have hp : 0 < M g.val.val i i := by
          obtain ⟨x, hx⟩ := g.property
          rw [← hx, hFA, Matrix.diagonal_apply_eq]
          exact Real.exp_pos _
        exact (Real.contDiffAt_log.mpr hp.ne').contMDiffAt.comp g (he g)
      exact ⟨⟨X, _, hl, hl.rightInverse_of_surjective hsur⟩, hXs, hsA⟩
    let nV := ↥n.toSubmodule
    letI : NormedSpace ℝ nV := inferInstanceAs (NormedSpace ℝ ↥n.toSubmodule)
    letI : NormedSpace ℝ (a × nV) := Prod.normedSpace
    let IAn := 𝓘(ℝ, a).prod 𝓘(ℝ, nV)
    let eN' : Diffeomorph 𝓘(ℝ, nV) IN nV N ∞ := eN
    let pAN : Diffeomorph IAn (IA.prod IN) (a × nV) (A × N) ∞ :=
      { toEquiv := eA.toEquiv.prodCongr eN'.toEquiv
        contMDiff_toFun := by
          have hl : ContMDiff IAn 𝓘(ℝ, a) ∞ (Prod.fst : a × nV → a) :=
            contMDiff_fst (I := 𝓘(ℝ, a)) (J := 𝓘(ℝ, nV))
          have hr : ContMDiff IAn 𝓘(ℝ, nV) ∞ (Prod.snd : a × nV → nV) :=
            contMDiff_snd (I := 𝓘(ℝ, a)) (J := 𝓘(ℝ, nV))
          exact (eA.contMDiff.comp hl).prodMk (eN'.contMDiff.comp hr)
        contMDiff_invFun := by
          have hl : ContMDiff (IA.prod IN) IA ∞ (Prod.fst : A × N → A) := contMDiff_fst
          have hr : ContMDiff (IA.prod IN) IN ∞ (Prod.snd : A × N → N) := contMDiff_snd
          exact (eA.symm.contMDiff.comp hl).prodMk (eN'.symm.contMDiff.comp hr) }
    let p : Diffeomorph IAn IB (a × nV) B ∞ := pAN.trans e
    let G (z : B) : R := z.val.val.val
    have hp0 : p (0, 0) = 1 := by
      have hn0 : eN 0 = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        exact (heN 0).trans (congrArg Subtype.val hFzero)
      change Mul (X 0, eN 0) = 1
      apply Subtype.ext
      change F 0 * (eN 0).val = 1
      rw [hFzero, hn0]
      exact one_mul _
    let DN : nV →L[ℝ] R := ((adLie (L := L)).toLinearMap.comp n.toSubmodule.subtype).toContinuousLinearMap
    have hpEq : G ∘ p = fun z : a × nV => exp (DA z.1) * exp (DN z.2) := by
      funext z
      change (expAd (z.1 : L)).val * (eN z.2).val.val.val = _
      rw [heN, expAd_val, expAd_val, ← adLie_eq, ← adLie_eq]
      rfl
    have hsG : ContMDiff IB I ∞ G := Units.contMDiff_val.comp (hEmb.1.1.comp hBE.1.1)
    let T : (a × nV) ≃L[ℝ] VB := p.mfderivToContinuousLinearEquiv (by simp) (0, 0)
    have hpDer (v : a × nV) :
        (mfderiv IB I G 1 (T v) : R) = adEnd ((v.1 : L) + (v.2 : L)) := by
      have hc := mfderiv_comp_apply_of_eq (I := IAn) (I' := IB) (I'' := I)
        ((0, 0) : a × nV) (hsG.mdifferentiableAt (by simp))
        (p.contMDiff.mdifferentiableAt (by simp)) hp0 v
      change (mfderiv IAn I (G ∘ p) (0, 0) v : R) = _ at hc
      rw [hpEq] at hc
      have hd := mfderiv_exp_product_zero DA DN v
      change (mfderiv IAn I (fun z : a × nV => exp (DA z.1) * exp (DN z.2))
        (0, 0) v : R) = _ at hd
      change _ = (mfderiv IB I G 1 (T v) : R) at hc
      rw [← hc, hd, ← adLie_eq, map_add]
      rfl
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := T.surjective v
      have hv : (T x : VB) = v := hx
      change (mfderiv IB I G 1 v : R) ∈ _
      rw [← hv, hpDer]
      refine ⟨(x.1 : L) + (x.2 : L), Submodule.mem_sup.mpr ⟨x.1, x.1.property, x.2, ?_, rfl⟩, rfl⟩
      rw [← hn]
      exact x.2.property
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨T (⟨x₁, hx₁⟩, ⟨x₂, by rw [hn]; exact hx₂⟩), hpDer _⟩

end GeoEleven.D01.IwasawaSolvable
