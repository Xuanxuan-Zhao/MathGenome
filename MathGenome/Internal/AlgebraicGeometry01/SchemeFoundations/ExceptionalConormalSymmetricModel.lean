import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalConormalSymmetricModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterAssociatedGraded
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange

/-! The affine symmetric algebra comparisons and local conormal frames for SUR04. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open Specs.SchemeFoundations.ExceptionalConormalSymmetricModel
  (IsSymmetricModel sectionLinearMap)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra SectionMap)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (Z i affineIdealEquation)

namespace SchemeFoundations.ExceptionalConormalSymmetricModel

universe u v

section AffineComparison

open Specs.SchemeFoundations.ProjAffineBaseChange (grading)
open private bijective_of_graded_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj

variable {R S C D : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing D]
  [Algebra R S] [Algebra R C] [Algebra S D]
  {G : ℕ → Submodule R C} {H : ℕ → Submodule S D}
  [GradedAlgebra G] [GradedAlgebra H]

/-- The affine tensor comparison on all degrees is an algebra equivalence,
with the prescribed map on simple tensors. -/
private theorem gradedTensorEquiv (v : G →+*ᵍ H)
    (hv : ∀ r : R, v (algebraMap R C r) = algebraMap S D (algebraMap R S r))
    (h : ∀ n : ℕ, ∃ e : (S ⊗[R] G n) ≃ₗ[S] H n,
      ∀ s b, (e (s ⊗ₜ b) : D) = algebraMap S D s * v b) :
    ∃ e : (S ⊗[R] C) ≃ₐ[S] D,
      ∀ s b, e (s ⊗ₜ b) = algebraMap S D s * v b := by
  letI : Algebra R D := Algebra.compHom D (algebraMap R S)
  letI : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq' rfl
  let w : G →ₐᵍ[R] (fun n => (H n).restrictScalars R) :=
    { __ := v.toRingHom
      commutes' := hv
      map_mem := fun hx => v.map_mem hx }
  let m := GradedAlgHom.liftEquiv G H w
  let g : grading S G →+*ᵍ H := m.toGradedRingHom
  have hg (n : ℕ) : Function.Bijective (g.gradedAddHom n) := by
    obtain ⟨en, hen⟩ := h n
    obtain ⟨dn, hdn⟩ := SchemeFoundations.ProjAffineBaseChange.gradedPieces
      (S := S) G n
    have heq : (g.gradedAddHom n).comp dn.toLinearMap.toAddMonoidHom =
        en.toLinearMap.toAddMonoidHom := by
      apply AddMonoidHom.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul s b =>
        apply Subtype.ext
        change m (dn (s ⊗ₜ b) : S ⊗[R] C) = (en (s ⊗ₜ b) : D)
        rw [hdn, hen, GradedAlgHom.liftEquiv_tmul, Algebra.smul_def]
        rfl
    have eq : (g.gradedAddHom n : grading S G n → H n) = en ∘ dn.symm := by
      funext x
      simpa using DFunLike.congr_fun heq (dn.symm x)
    rw [eq]
    exact en.bijective.comp dn.symm.bijective
  refine ⟨AlgEquiv.ofBijective m.toAlgHom (bijective_of_graded_bijective g hg), ?_⟩
  intro s b
  change m (s ⊗ₜ b) = _
  rw [GradedAlgHom.liftEquiv_tmul, Algebra.smul_def]
  rfl

variable {X : Scheme.{u}} {I : X.IdealSheafData}
  {M : ReesModel I} {A : QCGradedAlgebra (Z I)}

/-- Over a compatible affine pair, identify the actual base-changed Rees
sections with the tensor product of the affine Rees algebra. -/
private theorem affineReesTensorEquiv (a : SectionMap (i I) M.algebra A)
    (ha : a.IsAffineTensor) (U : X.affineOpens) (V : (Z I).affineOpens)
    (h : V.1 ≤ i I ⁻¹ᵁ U.1) :
    letI := ((i I).appLE U.1 V.1 h).hom.toAlgebra
    ∃ e : (Γ(Z I, V.1) ⊗[Γ(X, U.1)] reesAlgebra (I.ideal U)) ≃ₐ[Γ(Z I, V.1)]
        A.ring V.1,
      ∀ (s : Γ(Z I, V.1)) (b : M.algebra.ring U.1)
        (q : reesAlgebra (I.ideal U)), q.val = M.polynomial U.1 b →
          e (s ⊗ₜ q) = A.scalar.app (op V.1) s * a.onPair h b := by
  letI := ((i I).appLE U.1 V.1 h).hom.toAlgebra
  have hs (r : Γ(X, U.1)) : a.onPair h (M.algebra.scalar.app (op U.1) r) =
      A.scalar.app (op V.1) ((i I).appLE U.1 V.1 h r) := by
    change A.sections.map (homOfLE h).op (a.app U.1 (M.algebra.scalar.app (op U.1) r)) = _
    rw [a.scalar]
    exact congrArg (fun g : Γ(Z I, i I ⁻¹ᵁ U.1) ⟶ A.ring V.1 => g ((i I).app U.1 r))
      (A.scalar.naturality (homOfLE h).op).symm
  obtain ⟨b, hb⟩ := SchemeFoundations.BlowupOfIdeal.affineRees M U
  obtain ⟨e, he⟩ := gradedTensorEquiv (a.onPair h) hs (ha U V h)
  let g : (Γ(Z I, V.1) ⊗[Γ(X, U.1)] reesAlgebra (I.ideal U)) ≃ₐ[Γ(Z I, V.1)]
      Γ(Z I, V.1) ⊗[Γ(X, U.1)] M.algebra.ring U.1 :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := Γ(Z I, V.1))) b.symm
  refine ⟨g.trans e, fun s x q hq => ?_⟩
  have eq : q = b x := Subtype.ext (hq.trans (hb x).symm)
  subst q
  change e (g (s ⊗ₜ b x)) = _
  rw [show g (s ⊗ₜ b x) = s ⊗ₜ x by
    simp [g]]
  exact he s x

end AffineComparison

section SymmetricBaseChange

open TensorProduct AlgebraTensorModule SymmetricAlgebra

variable {R S N D : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] [CommRing D] [Algebra R D]

/-- The symmetric algebra commutes with scalar extension and the comparison
sends each simple tensor of a generator to the corresponding simple tensor. -/
private theorem symmetricAlgebraTensor (f : N →ₗ[R] D) (hf : IsSymmetricAlgebra f) :
    IsSymmetricAlgebra (AlgebraTensorModule.lTensor S S f) := by
  let P := SymmetricAlgebra R N
  let N' := S ⊗[R] N
  let P' := SymmetricAlgebra S N'
  let g₀ : P →ₐ[R] P' := SymmetricAlgebra.lift
    ((ι S N').restrictScalars R ∘ₗ TensorProduct.mk R S N 1)
  let g : (S ⊗[R] P) →ₐ[S] P' := AlgHom.liftEquiv R S P P' g₀
  let h : P' →ₐ[S] S ⊗[R] P := SymmetricAlgebra.lift
    (AlgebraTensorModule.lTensor S S (ι R N))
  have hg (s : S) (n : N) : g (s ⊗ₜ ι R N n) = ι S N' (s ⊗ₜ n) := by
    change s • g₀ (ι R N n) = _
    rw [show g₀ (ι R N n) = ι S N' (1 ⊗ₜ n) from lift_ι_apply _ _,
      ← map_smul, TensorProduct.smul_tmul']
    simp [smul_eq_mul]
  have hh (s : S) (n : N) : h (ι S N' (s ⊗ₜ n)) = s ⊗ₜ ι R N n :=
    lift_ι_apply _ _
  have hgh : g.comp h = AlgHom.id S P' := by
    apply SymmetricAlgebra.algHom_ext
    apply AlgebraTensorModule.ext
    intro s n
    change g (h (ι S N' (s ⊗ₜ n))) = ι S N' (s ⊗ₜ n)
    rw [hh, hg]
  have hhg : h.comp g = AlgHom.id S (S ⊗[R] P) := by
    apply Algebra.TensorProduct.ext_ring
    apply SymmetricAlgebra.algHom_ext
    ext n
    change h (g ((1 : S) ⊗ₜ ι R N n)) = 1 ⊗ₜ ι R N n
    rw [hg, hh]
  let e₁ : P' ≃ₐ[S] S ⊗[R] P := AlgEquiv.ofAlgHom h g hhg hgh
  let e₂ : (S ⊗[R] P) ≃ₐ[S] S ⊗[R] D :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := S)) hf.equiv
  refine IsSymmetricAlgebra.of_equiv (e₁.trans e₂) ?_
  apply AlgebraTensorModule.ext
  intro s n
  change e₂ (h (ι S N' (s ⊗ₜ n))) = s ⊗ₜ f n
  rw [hh]
  simp only [e₂, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  exact congrArg (fun x : D => s ⊗ₜ[R] x) (lift_ι_apply f n)

/-- Transport a symmetric-algebra presentation along equivalences of generators
and of algebras. -/
private theorem symmetricAlgebraTransport {S N N' D D' : Type u} [CommRing S]
    [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    [CommRing D] [Algebra S D] [CommRing D'] [Algebra S D']
    (g : N →ₗ[S] D) (g' : N' →ₗ[S] D')
    (e : N ≃ₗ[S] N') (f : D ≃ₐ[S] D')
    (hf : ∀ n, g' (e n) = f (g n)) (hg : IsSymmetricAlgebra g) :
    IsSymmetricAlgebra g' := by
  let a := SymmetricAlgebra.lift (ι S N' ∘ₗ e.toLinearMap)
  let b := SymmetricAlgebra.lift (ι S N ∘ₗ e.symm.toLinearMap)
  have hab : a.comp b = AlgHom.id S _ := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change a (b (ι S N' x)) = ι S N' x
    simp [a, b]
  have hba : b.comp a = AlgHom.id S _ := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change b (a (ι S N x)) = ι S N x
    simp [a, b]
  let v := AlgEquiv.ofAlgHom b a hba hab
  refine IsSymmetricAlgebra.of_equiv (v.trans (hg.equiv.trans f)) ?_
  ext n
  change f (hg.equiv (b (ι S N' n))) = g' n
  simp only [b, lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    IsSymmetricAlgebra.equiv_apply]
  rw [← hf, LinearEquiv.apply_symm_apply]

/-- The degree-one monomial inclusion for the affine Rees algebra. -/
private def reesMonomial {R : Type u} [CommRing R] (J : Ideal R) :
    J →ₗ[R] reesAlgebra J where
  toFun r := ⟨Polynomial.monomial 1 r.val, reesAlgebra.monomial_mem.mpr
    (by simpa only [pow_one] using r.property)⟩
  map_add' r r' := Subtype.ext (map_add (Polynomial.monomial 1) r.val r'.val)
  map_smul' r z := Subtype.ext ((Polynomial.monomial 1 : R →ₗ[R] (Polynomial R)).map_smul r z.val)

end SymmetricBaseChange

section Towers
open TensorProduct AlgebraTensorModule

variable {P Q S V W L : Type u} [CommRing P] [CommRing Q] [CommRing S]
  [Algebra P Q] [Algebra P S] [Algebra Q S] [IsScalarTower P Q S]
  [AddCommGroup V] [Module P V] [AddCommGroup L] [Module Q L]
  [CommRing W] [Algebra P W]

private theorem symmetricPresentationTower (e : (Q ⊗[P] V) ≃ₗ[Q] L)
    (f : L →ₗ[Q] Q ⊗[P] W) (g : V →ₗ[P] W)
    (hf : IsSymmetricAlgebra f)
    (h : ∀ x, f (e (1 ⊗ₜ x)) = 1 ⊗ₜ g x) {ι : Type v}
    (b : Module.Basis ι Q L) :
    Nonempty (Module.Basis ι S (S ⊗[P] V)) ∧
      IsSymmetricAlgebra (AlgebraTensorModule.lTensor S S g) := by
  let v : (S ⊗[Q] L) ≃ₗ[S] S ⊗[P] V :=
    e.symm.baseChange Q S _ _ ≪≫ₗ AlgebraTensorModule.cancelBaseChange P Q S S V
  let w := Algebra.TensorProduct.cancelBaseChange P Q S S W
  refine ⟨⟨(b.baseChange S).map v⟩, ?_⟩
  have h₁ (z : Q ⊗[P] V) : f (e z) = AlgebraTensorModule.lTensor Q Q g z := by
    have H : f ∘ₗ e.toLinearMap = AlgebraTensorModule.lTensor Q Q g := by
      apply AlgebraTensorModule.ext
      intro q x
      change f (e (q ⊗ₜ x)) = _
      calc
        f (e (q ⊗ₜ x)) = f (e (q • ((1 : Q) ⊗ₜ x))) := by
          rw [TensorProduct.smul_tmul'] <;> simp
        _ = q • (1 ⊗ₜ g x) := by rw [map_smul, map_smul, h]
        _ = _ := by rw [AlgebraTensorModule.lTensor_tmul, TensorProduct.smul_tmul'] <;> simp
    exact DFunLike.congr_fun H z
  have eq : (AlgebraTensorModule.lTensor S S g) ∘ₗ v.toLinearMap =
      w.toLinearMap ∘ₗ AlgebraTensorModule.lTensor S S f := by
    apply AlgebraTensorModule.ext
    intro s z
    obtain ⟨z, rfl⟩ := e.surjective z
    change AlgebraTensorModule.lTensor S S g (v (s ⊗ₜ e z)) = w (s ⊗ₜ f (e z))
    simp only [v, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply, h₁]
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      simp only [AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.lTensor_tmul,
        w, Algebra.TensorProduct.cancelBaseChange_tmul]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  exact symmetricAlgebraTransport _ _ v w (fun x => DFunLike.congr_fun eq x)
    (symmetricAlgebraTensor (S := S) f hf)

end Towers

private theorem symmetricReesBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (J : Ideal R) [Algebra R S] [Algebra (R ⧸ J) S] [IsScalarTower R (R ⧸ J) S]
    {ι : Type v}
    (b : Module.Basis ι (R ⧸ J) J.Cotangent)
    (f : J.Cotangent →ₗ[R ⧸ J] (R ⧸ J) ⊗[R] reesAlgebra J)
    (hf : IsSymmetricAlgebra f)
    (hgen : ∀ r : J, f (J.toCotangent r) = 1 ⊗ₜ[R] reesMonomial J r) :
    Nonempty (Module.Basis ι S (S ⊗[R] J)) ∧
    IsSymmetricAlgebra (TensorProduct.AlgebraTensorModule.lTensor S S (reesMonomial J)) := by
  let e : ((R ⧸ J) ⊗[R] J) ≃ₗ[R ⧸ J] J.Cotangent :=
    (TensorProduct.quotTensorEquivQuotSMul J J).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  have he (x : J) : e (1 ⊗ₜ[R] x) = J.toCotangent x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul J x
  exact symmetricPresentationTower (S := S) e f (reesMonomial J) hf
    (fun r => (congrArg f (he r)).trans (hgen r)) b

section AffineCenter

open TensorProduct AlgebraTensorModule

variable {X : Scheme.{u}} {I : X.IdealSheafData}
  {M : ReesModel I} {A : QCGradedAlgebra (Z I)}

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the Rees algebra along a closed immersion has the symmetric
model on any compatible affine pair where the source ideal has the affine
symmetric presentation. -/
private theorem symmetricOnAffinePair (a : SectionMap (i I) M.algebra A)
    (ha : a.IsAffineTensor) (U : X.affineOpens) (V : (Z I).affineOpens)
    (h : V.1 ≤ i I ⁻¹ᵁ U.1) {ι : Type v}
    (basis : Module.Basis ι (Γ(X, U.1) ⧸ I.ideal U) (I.ideal U).Cotangent)
    (f : (I.ideal U).Cotangent →ₗ[Γ(X, U.1) ⧸ I.ideal U]
      (Γ(X, U.1) ⧸ I.ideal U) ⊗[Γ(X, U.1)] reesAlgebra (I.ideal U))
    (hf : IsSymmetricAlgebra f)
    (hgen : ∀ r : I.ideal U, f ((I.ideal U).toCotangent r) =
      1 ⊗ₜ[Γ(X, U.1)] (⟨Polynomial.monomial 1 r.val,
        reesAlgebra.monomial_mem.mpr (by simpa only [pow_one] using r.property)⟩ :
        reesAlgebra (I.ideal U))) :
    Nonempty (Module.Basis ι Γ(Z I, V.1) (A.grading V.1 1)) ∧
      IsSymmetricAlgebra (A.grading V.1 1).subtype := by
  let R := Γ(X, U.1)
  let S := Γ(Z I, V.1)
  let J := I.ideal U
  letI : Algebra R S := ((i I).appLE U.1 V.1 h).hom.toAlgebra
  have hJ : J ≤ RingHom.ker (algebraMap R S) := by
    intro r hr
    have hr' : (i I).app U.1 r = 0 :=
      (affineIdealEquation I U ⟨r, hr⟩).property
    change (Z I).presheaf.map (homOfLE h).op ((i I).app U.1 r) = 0
    rw [hr', map_zero]
  letI : Algebra (R ⧸ J) S := (Ideal.Quotient.lift J (algebraMap R S) hJ).toAlgebra
  letI : IsScalarTower R (R ⧸ J) S := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨⟨b⟩, hb⟩ := symmetricReesBaseChange (S := S) J basis f hf hgen
  obtain ⟨d, hd⟩ := ha U V h 1
  obtain ⟨D, hD⟩ := affineReesTensorEquiv a ha U V h
  let term : J ≃ₗ[R] M.algebra.grading U.1 1 :=
    LinearEquiv.ofEq J (Specs.SchemeFoundations.BlowupOfIdeal.powerSections I U.1 1)
      (by rw [Specs.SchemeFoundations.BlowupOfIdeal.powerSections_affine, pow_one]) ≪≫ₗ
      M.term U.1 1
  let k : (S ⊗[R] J) ≃ₗ[S] S ⊗[R] M.algebra.grading U.1 1 := term.baseChange R S _ _
  let v : (S ⊗[R] J) ≃ₗ[S] A.grading V.1 1 := k ≪≫ₗ d
  letI : Algebra R (A.ring V.1) := Algebra.compHom _ (algebraMap R S)
  letI : IsScalarTower R S (A.ring V.1) := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨⟨b.map v⟩, ?_⟩
  have eq : (A.grading V.1 1).subtype ∘ₗ v.toLinearMap =
      D.toLinearMap ∘ₗ AlgebraTensorModule.lTensor S S (reesMonomial J) := by
    apply AlgebraTensorModule.ext
    intro s r
    change (d (k (s ⊗ₜ r)) : A.ring V.1) = D (s ⊗ₜ reesMonomial J r)
    rw [show k (s ⊗ₜ r) = s ⊗ₜ term r from LinearEquiv.baseChange_tmul R S _ _ s r]
    change (d (s ⊗ₜ M.generator U r) : A.ring V.1) = D (s ⊗ₜ reesMonomial J r)
    have hr : (reesMonomial J r).val = M.polynomial U.1 (M.generator U r) :=
      (M.polynomial_term U.1 1 ⟨r.val, by
        rw [Specs.SchemeFoundations.BlowupOfIdeal.powerSections_affine, pow_one]
        exact r.property⟩).symm
    exact (hd s (M.generator U r)).trans (hD s (M.generator U r) _ hr).symm
  exact symmetricAlgebraTransport (S := S)
    (N := S ⊗[R] J) (N' := A.grading V.1 1)
    (D := S ⊗[R] reesAlgebra J) (D' := A.ring V.1)
    (AlgebraTensorModule.lTensor S S (reesMonomial J)) (A.grading V.1 1).subtype
    v D (fun x => DFunLike.congr_fun eq x) hb

/-- The coordinate ideal model applies on an adapted affine neighborhood and
on each affine subopen of its intersection with the center. -/
private theorem symmetricOnAdaptedOpen {k : Type u} [Field k]
    {s : X ⟶ Spec (CommRingCat.of k)} {d c : ℕ} (hc : c ≤ d)
    (a : SectionMap (i I) M.algebra A) (ha : a.IsAffineTensor)
    (U : X.affineOpens) (x : Fin d → Γ(X, U.1))
    (het : letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
      (MvPolynomial.aeval (R := k) x).toRingHom.Etale)
    (heq : I.ideal U = Ideal.span (Set.range (fun j : Fin c ↦ x (Fin.castLE hc j))))
    (V : (Z I).affineOpens) (hV : V.1 ≤ i I ⁻¹ᵁ U.1) :
    Nonempty (Module.Basis (Fin c) Γ(Z I, V.1) (A.grading V.1 1)) ∧
      IsSymmetricAlgebra (A.grading V.1 1).subtype := by
  letI : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
  let P := MvPolynomial (Fin d) k
  letI : Algebra P Γ(X, U.1) := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  letI : Algebra.Etale P Γ(X, U.1) := het
  let T := Finset.univ.map (Fin.castLEEmb hc)
  have hset : MvPolynomial.X '' (T : Set (Fin d)) = Set.range
      (fun j : Fin c => MvPolynomial.X (R := k) (Fin.castLE hc j)) := by
    have hT : (T : Set (Fin d)) = Set.range (Fin.castLE hc) := by
      simp [T, Fin.range_castLE]
    rw [hT]
    exact (Set.range_comp' MvPolynomial.X (Fin.castLE hc)).symm
  have hmap : (Ideal.span (MvPolynomial.X '' (T : Set (Fin d)) : Set P)).map
      (algebraMap P Γ(X, U.1)) = I.ideal U := by
    rw [Ideal.map_span, hset, ← Set.range_comp', heq]
    congr 1
    exact congrArg Set.range (funext fun j =>
      MvPolynomial.aeval_X (R := k) x (Fin.castLE hc j))
  let property (J : Ideal Γ(X, U.1)) :=
    ∃ (b : Module.Basis T (Γ(X, U.1) ⧸ J) J.Cotangent)
      (f : J.Cotangent →ₗ[Γ(X, U.1) ⧸ J] (Γ(X, U.1) ⧸ J) ⊗[Γ(X, U.1)] reesAlgebra J),
      (∀ r : J, f (J.toCotangent r) =
        1 ⊗ₜ[Γ(X, U.1)] (⟨Polynomial.monomial 1 r.val,
          reesAlgebra.monomial_mem.mpr (by simpa only [pow_one] using r.property)⟩ : reesAlgebra J)) ∧
      IsSymmetricAlgebra f
  have h₀ : property ((Ideal.span (MvPolynomial.X '' (T : Set (Fin d)) : Set P)).map
      (algebraMap P Γ(X, U.1))) := by
    obtain ⟨b, f, _, hf, hs⟩ := SchemeFoundations.SmoothCenterAssociatedGraded.affineSymmetricRees
      (k := k) (R := Γ(X, U.1)) T
    exact ⟨b, f, hf, hs⟩
  have h₁ : property (I.ideal U) := hmap ▸ h₀
  obtain ⟨b, f, hf, hs⟩ := h₁
  obtain ⟨⟨b'⟩, hs'⟩ := symmetricOnAffinePair a ha U V hV b f hs hf
  have hcard : Fintype.card (↥T) = c := by
    rw [Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let η : T ≃ Fin c := Fintype.equivFinOfCardEq hcard
  exact ⟨⟨b'.reindex η⟩, hs'⟩

end AffineCenter

section SymmetricDescent

open TensorProduct AlgebraTensorModule SymmetricAlgebra
open private grading_tensor_restriction from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable {Y : Scheme.{u}}

set_option maxHeartbeats 600000 in
/-- The condition that the degree-one inclusion is a symmetric presentation
can be checked on a principal-open cover of an affine open. -/
private theorem symmetricOnAffineOfBasicOpenCover (A : QCGradedAlgebra Y)
    (U : Y.affineOpens) (s : Set Γ(Y, U.1)) (hs : Ideal.span s = ⊤)
    (h : ∀ r : s, IsSymmetricAlgebra (A.grading (Y.basicOpen r.val) 1).subtype) :
    IsSymmetricAlgebra (A.grading U.1 1).subtype := by
  let R := Γ(Y, U.1)
  let N := A.grading U.1 1
  let D := A.ring U.1
  let P := SymmetricAlgebra R N
  let f : N →ₗ[R] D := (A.grading U.1 1).subtype
  change Function.Bijective (SymmetricAlgebra.lift f).toLinearMap
  let Pₛ (r : s) := Γ(Y, Y.basicOpen r.val) ⊗[R] P
  let Dₛ (r : s) := Γ(Y, Y.basicOpen r.val) ⊗[R] D
  let jP (r : s) : P →ₗ[R] Pₛ r := TensorProduct.mk R _ P 1
  let jD (r : s) : D →ₗ[R] Dₛ r := TensorProduct.mk R _ D 1
  have hjP (r : s) : IsLocalizedModule (.powers r.val) (jP r) := by
    letI := U.2.isLocalization_basicOpen r.val
    infer_instance
  have hjD (r : s) : IsLocalizedModule (.powers r.val) (jD r) := by
    letI := U.2.isLocalization_basicOpen r.val
    infer_instance
  apply bijective_of_isLocalized_span s hs Pₛ jP Dₛ jD
  intro r
  let W : Y.affineOpens := Y.affineBasicOpen r.val
  let S := Γ(Y, W.1)
  let hW : W ≤ U := Y.affineBasicOpen_le r.val
  let v := A.res (show W.1 ≤ U.1 from hW)
  letI : Algebra R S := (Y.presheaf.map (homOfLE (show W.1 ≤ U.1 from hW)).op).hom.toAlgebra
  have hv (x : R) : v (algebraMap R D x) = algebraMap S (A.ring W.1) (algebraMap R S x) :=
    congrArg (fun k : Γ(Y, U.1) ⟶ A.ring W.1 => k x)
      (A.scalar.naturality (homOfLE (show W.1 ≤ U.1 from hW)).op).symm
  obtain ⟨e, he⟩ := gradedTensorEquiv v hv fun n => by
    obtain ⟨e, he⟩ := grading_tensor_restriction (C := A) U W hW n
    exact ⟨e, fun x b => (he x b).trans (Algebra.smul_def x (v b))⟩
  obtain ⟨l, hl⟩ := grading_tensor_restriction (C := A) U W hW 1
  letI : Algebra R (A.ring W.1) := Algebra.compHom _ (algebraMap R S)
  letI : IsScalarTower R S (A.ring W.1) := IsScalarTower.of_algebraMap_eq' rfl
  let f' : (S ⊗[R] N) →ₗ[S] S ⊗[R] D := AlgebraTensorModule.lTensor S S f
  have hsym : IsSymmetricAlgebra f' := by
    apply symmetricAlgebraTransport (A.grading W.1 1).subtype f' l.symm e.symm _ (h r)
    have eq : (A.grading W.1 1).subtype ∘ₗ l.toLinearMap = e.toLinearMap ∘ₗ f' := by
      apply AlgebraTensorModule.ext
      intro x b
      exact (hl x b).trans ((Algebra.smul_def x (v b)).trans (he x b).symm)
    intro n
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DFunLike.congr_fun eq (l.symm n)).symm.trans (congrArg Subtype.val (l.apply_symm_apply n))
  let e₀ := (symmetricAlgebraTensor (S := S) (ι R N)
    (SymmetricAlgebra.isSymmetricAlgebra_ι (R := R) (M := N))).equiv
  let e₁ : (S ⊗[R] P) ≃ₐ[S] S ⊗[R] D := e₀.symm.trans hsym.equiv
  let L : (S ⊗[R] P) →ₐ[S] S ⊗[R] D :=
    Algebra.TensorProduct.map (AlgHom.id S S) (SymmetricAlgebra.lift f)
  have eqL : L.comp e₀.toAlgHom = e₁.toAlgHom.comp e₀.toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply AlgebraTensorModule.ext
    intro x n
    change L (e₀ (ι S (S ⊗[R] N) (x ⊗ₜ n))) =
      e₁ (e₀ (ι S (S ⊗[R] N) (x ⊗ₜ n)))
    rw [show e₀ (ι S (S ⊗[R] N) (x ⊗ₜ n)) = x ⊗ₜ ι R N n from
      lift_ι_apply _ _]
    change L (x ⊗ₜ ι R N n) = hsym.equiv (e₀.symm (x ⊗ₜ ι R N n))
    simp only [L, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, lift_ι_apply]
    rw [show e₀.symm (x ⊗ₜ ι R N n) = ι S (S ⊗[R] N) (x ⊗ₜ n) from
      ((e₀.eq_symm_apply).mpr (lift_ι_apply _ _)).symm]
    exact (congrArg (fun m : D => x ⊗ₜ[R] m) (lift_ι_apply f n)).trans
      (lift_ι_apply f' (x ⊗ₜ n)).symm
  have hL : L = e₁.toAlgHom := by
    apply AlgHom.ext
    intro y
    obtain ⟨z, rfl⟩ := e₀.surjective y
    exact DFunLike.congr_fun eqL z
  have hp : IsLocalizedModule.map (.powers r.val) (jP r) (jD r)
      (SymmetricAlgebra.lift f).toLinearMap = L.toLinearMap.restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext (.powers r.val) (jP r) (jD r)
    ext p
    change IsLocalizedModule.map (.powers r.val) (jP r) (jD r)
      (SymmetricAlgebra.lift f).toLinearMap (jP r p) = L (jP r p)
    rw [IsLocalizedModule.map_apply]
    rfl
  rw [hp]
  exact hL ▸ e₁.bijective

end SymmetricDescent

section SmoothCenterSymmetricModel

open Specs.SchemeFoundations.SmoothCenterBlowupCharts (SmoothCenter)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  {s : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {d c : ℕ}
  {M : ReesModel I} {A : QCGradedAlgebra (Z I)}

/-- The degree-one model is symmetric on every affine open of the center. -/
theorem symmetricModelOfSmoothCenter (h : SmoothCenter s I d c)
    (a : SectionMap (i I) M.algebra A) (ha : a.IsAffineTensor)
    (b : conormal (i I) ≅ A.degree 1) : IsSymmetricModel I A b := by
  intro U
  let R := Γ(Z I, U.1)
  let D := A.ring U.1
  let N := A.grading U.1 1
  let S : Set R := {r | IsSymmetricAlgebra (A.grading ((Z I).basicOpen r) 1).subtype}
  have hS : Ideal.span S = ⊤ := by
    apply U.2.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨W, hzW, x, het, hid⟩ :=
      SchemeFoundations.SmoothCenterBlowupCharts.adaptedCoordinates s I d c h z
    obtain ⟨r, hr, hzr⟩ := U.2.exists_basicOpen_le
      (V := i I ⁻¹ᵁ W.1) ⟨z, hzW⟩ hz
    have hsym := (symmetricOnAdaptedOpen (s := s) h.le_dim a ha W x het hid
      ((Z I).affineBasicOpen r) hr).2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, hsym⟩, hzr⟩
  have hs := symmetricOnAffineOfBasicOpenCover A U S hS (fun r => r.property)
  let v : Γ(conormal (i I), U.1) ≃ₗ[R] N :=
    (LinearEquiv.ofBijective (sectionLinearMap b.hom U.1)
      (ConcreteCategory.bijective_of_isIso (b.hom.app U.1))) ≪≫ₗ A.degreeSections U.1 1
  exact symmetricAlgebraTransport (A.grading U.1 1).subtype
    ((A.grading U.1 1).subtype.comp ((A.degreeSections U.1 1).toLinearMap.comp
      (sectionLinearMap b.hom U.1))) v.symm (AlgEquiv.refl : D ≃ₐ[R] D)
    (fun n => congrArg Subtype.val (v.apply_symm_apply n)) hs

end SmoothCenterSymmetricModel

section Frames

open Specs.SchemeFoundations.RelativeDifferentialSheaf (LocalFrame IsLocallyFreeOfRank)
open TensorProduct

variable {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ}

private theorem affineSubneighborhood (z : Y) (U : Y.Opens) (hz : z ∈ U) :
    ∃ V : Y.affineOpens, z ∈ V.1 ∧ V.1 ≤ U := by
  obtain ⟨V, hV, hzV, h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hz
  exact ⟨⟨V, hV⟩, hzV, h⟩

/-- The linear combination of the restrictions of the members of a frame. -/
private def frameCombination {U V : Y.Opens} (h : V ≤ U) (b : Fin n → Γ(M, U)) :
    (Fin n → Γ(Y, V)) →ₗ[Γ(Y, V)] Γ(M, V) where
  toFun x := ∑ j, x j • M.presheaf.map (homOfLE h).op (b j)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_smul, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]

private theorem frameCombination_restrict {U V W : Y.Opens}
    (h : V ≤ U) (k : W ≤ V) (b : Fin n → Γ(M, U)) (x : Fin n → Γ(Y, V)) :
    M.presheaf.map (homOfLE k).op (frameCombination h b x) =
      frameCombination (k.trans h) b (fun j => Y.presheaf.map (homOfLE k).op (x j)) := by
  simp only [frameCombination, LinearMap.coe_mk, AddHom.coe_mk, map_sum, M.map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← M.presheaf.map_comp_apply]
  rfl

private theorem affineFrameCombination (hM : M.IsQuasicoherent) (U V : Y.affineOpens)
    (h : V ≤ U) (b : Module.Basis (Fin n) Γ(Y, U.1) Γ(M, U.1)) :
    Function.Bijective (frameCombination h (fun j => b j)) := by
  letI := (Y.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op).hom.toAlgebra
  obtain ⟨e, he⟩ := SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
    Y M hM U.1 V.1 U.2 V.2 h
  let v := (b.baseChange Γ(Y, V.1)).map e
  have hv (j : Fin n) : v j = M.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op (b j) := by
    change e ((b.baseChange Γ(Y, V.1)) j) = _
    rw [Module.Basis.baseChange_apply, he, one_smul]
  have eq : ⇑(frameCombination h (fun j => b j)) = v.equivFun.symm := by
    funext x
    rw [Module.Basis.equivFun_symm_apply]
    change (∑ j, x j • M.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op (b j)) = _
    simp only [hv]
  rw [eq]
  exact v.equivFun.symm.bijective

/-- An affine basis of a quasi-coherent module restricts to a frame on all
subopens of that affine. -/
private theorem frameOfAffineBasis (hM : M.IsQuasicoherent) (U : Y.affineOpens)
    (b : Module.Basis (Fin n) Γ(Y, U.1) Γ(M, U.1)) : Nonempty (LocalFrame M U.1 n) := by
  classical
  let F := Y.sheaf
  have Fext {V : Y.Opens} {s t : Γ(Y, V)}
      (h : ∀ x ∈ V, ∃ W, ∃ hW : W ≤ V, x ∈ W ∧
        Y.presheaf.map (homOfLE hW).op s = Y.presheaf.map (homOfLE hW).op t) : s = t :=
    (show Y.presheaf.IsSheaf from Y.sheaf.property).section_ext h
  have hcomb (V : Y.Opens) (hV : V ≤ U.1) :
      Function.Bijective (frameCombination hV (fun j => b j)) := by
    constructor
    · intro x y he
      funext j
      apply Fext
      intro z hz
      obtain ⟨W, hzW, hW⟩ := affineSubneighborhood z V hz
      refine ⟨W.1, hW, hzW, ?_⟩
      have hw := congrArg (M.presheaf.map (homOfLE hW).op) he
      rw [frameCombination_restrict, frameCombination_restrict] at hw
      exact congrFun ((affineFrameCombination hM U W (hW.trans hV) b).injective hw) j
    · intro s
      let ι := {W : Y.affineOpens // W.1 ≤ V}
      let W (j : ι) := j.1.1
      have hcover : V ≤ ⨆ j, W j := by
        intro z hz
        obtain ⟨A, hAz, hA⟩ := affineSubneighborhood z V hz
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨A, hA⟩, hAz⟩
      choose x hx using fun j : ι =>
        (affineFrameCombination hM U j.1 (j.2.trans hV) b).surjective
          (M.presheaf.map (homOfLE j.2).op s)
      have compat (j j' : ι) (k : Fin n) :
          Y.presheaf.map (homOfLE (inf_le_left : W j ⊓ W j' ≤ W j)).op (x j k) =
          Y.presheaf.map (homOfLE (inf_le_right : W j ⊓ W j' ≤ W j')).op (x j' k) := by
        apply Fext
        intro z hz
        obtain ⟨A, hAz, hA⟩ := affineSubneighborhood z (W j ⊓ W j') hz
        let l : ι := ⟨A, hA.trans (inf_le_left.trans j.2)⟩
        have eq (m : ι) (hm : A.1 ≤ W m) :
            (fun k => Y.presheaf.map (homOfLE hm).op (x m k)) = x l := by
          apply (affineFrameCombination hM U A (l.2.trans hV) b).injective
          rw [← frameCombination_restrict (m.2.trans hV) hm, hx m, hx l,
            ← M.presheaf.map_comp_apply]
          rfl
        refine ⟨A.1, hA, hAz, ?_⟩
        rw [← Y.presheaf.map_comp_apply, ← Y.presheaf.map_comp_apply]
        exact (congrFun (eq j (hA.trans inf_le_left)) k).trans
          (congrFun (eq j' (hA.trans inf_le_right)) k).symm
      choose v hv _ using fun k : Fin n =>
        F.existsUnique_gluing' W V (fun j => homOfLE j.2) hcover
          (fun j => x j k) (fun j j' => compat j j' k)
      let v' : Fin n → Γ(Y, V) := v
      refine ⟨v', M.isSheaf.section_ext fun z hz => ?_⟩
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover hz)
      refine ⟨W j, j.2, hj, ?_⟩
      rw [frameCombination_restrict, ← hx j]
      exact congrArg (frameCombination (j.2.trans hV) (fun k => b k))
        (funext fun k => hv k j)
  let e (V : Over U.1) := LinearEquiv.ofBijective
    (frameCombination (leOfHom V.hom) (fun j => b j)) (hcomb V.left (leOfHom V.hom))
  refine ⟨{ basis := fun V => Module.Basis.ofEquivFun (e V).symm
            map_basis := ?_ }⟩
  intro V W g k
  have hB (V : Over U.1) :
      Module.Basis.ofEquivFun (e V).symm k =
        frameCombination (leOfHom V.hom) (fun j => b j) (Pi.single k 1) :=
    congrFun (Module.Basis.coe_ofEquivFun (e V).symm) k
  calc
    _ = M.presheaf.map g.left.op
          (frameCombination (leOfHom W.hom) (fun j => b j) (Pi.single k 1)) :=
      congrArg (fun v : Γ(M, W.left) => M.presheaf.map g.left.op v) (hB W)
    _ = frameCombination (leOfHom V.hom) (fun j => b j) (Pi.single k 1) := ?_
    _ = _ := (hB V).symm
  change M.presheaf.map g.left.op
      (frameCombination (leOfHom W.hom) (fun j => b j) (Pi.single k 1)) =
    frameCombination (leOfHom V.hom) (fun j => b j) (Pi.single k 1)
  change M.presheaf.map (homOfLE (leOfHom g.left)).op
      (frameCombination (leOfHom W.hom) (fun j => b j) (Pi.single k 1)) = _
  rw [frameCombination_restrict (leOfHom W.hom) (leOfHom g.left)]
  congr 1
  ext j
  by_cases hj : k = j <;> simp [Pi.single_apply, hj]

/-- The conormal has rank equal to the codimension of the smooth center. -/
theorem conormalRank {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {d c : ℕ}
    (h : Specs.SchemeFoundations.SmoothCenterBlowupCharts.SmoothCenter s I d c)
    {M : ReesModel I} {A : QCGradedAlgebra (Z I)}
    (a : SectionMap (i I) M.algebra A) (ha : a.IsAffineTensor)
    (b : conormal (i I) ≅ A.degree 1) : IsLocallyFreeOfRank (conormal (i I)) c := by
  intro z
  obtain ⟨U, hz, x, het, heq⟩ :=
    SchemeFoundations.SmoothCenterBlowupCharts.adaptedCoordinates s I d c h z
  let V : (Z I).affineOpens := ⟨i I ⁻¹ᵁ U.1, U.2.preimage (i I)⟩
  obtain ⟨⟨v⟩, _⟩ := symmetricOnAdaptedOpen (s := s) h.le_dim a ha U x het heq V le_rfl
  let v' : Γ(conormal (i I), V.1) ≃ₗ[Γ(Z I, V.1)] A.grading V.1 1 :=
    (LinearEquiv.ofBijective (sectionLinearMap b.hom V.1)
      (ConcreteCategory.bijective_of_isIso (b.hom.app V.1))) ≪≫ₗ A.degreeSections V.1 1
  have hqc : (conormal (i I)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Z I).ringCatSheaf).prop_of_iso b.symm (A.qc 1)
  exact ⟨V.1, hz, frameOfAffineBasis hqc V (v.map v'.symm)⟩

end Frames

end SchemeFoundations.ExceptionalConormalSymmetricModel
