import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteLineTrivialization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ScalarExtensionCoordinates
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.IsTensorProduct
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankStratumDeterminant
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.MvPolynomial.Eval
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteNorm
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalConormalSymmetricModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

universe u

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false

variable {k K C : Type u} [Field k] [Field K] [Field C] [Algebra k K] [Algebra k C]

/-- Residue characters of a finite algebra, allowing nilpotents. -/
theorem characters (C A : Type u) [Field C] [IsAlgClosed C] [CommRing A]
    [Algebra C A] [Module.Finite C A] :
    Function.Bijective (fun f : A →ₐ[C] C =>
      (⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum A)) := by
  constructor
  · intro f g h
    have eq : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom :=
      congrArg PrimeSpectrum.asIdeal h
    ext x
    have hx : x - algebraMap C A (f x) ∈ RingHom.ker f.toRingHom := by
      change f _ = 0
      simp
    rw [eq] at hx
    change g _ = 0 at hx
    rw [map_sub, g.commutes, sub_eq_zero] at hx
    exact hx.symm
  · intro p
    let e : C ≃ₐ[C] A ⧸ p.asIdeal := AlgEquiv.ofBijective (Algebra.ofId _ _)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ C p.asIdeal), ?_⟩
    apply PrimeSpectrum.ext
    ext x
    change e.symm (Ideal.Quotient.mk p.asIdeal x) = 0 ↔ x ∈ p.asIdeal
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

variable [FiniteDimensional k K] [IsAlgClosed C]

def places : (K →ₐ[k] C) ≃ PrimeSpectrum (C ⊗[k] K) :=
  Equiv.ofBijective place ((characters C (C ⊗[k] K)).comp
    (AlgHom.liftEquiv k C K C).bijective)

local instance artinianTensor : IsArtinianRing (C ⊗[k] K) :=
  IsArtinianRing.of_finite C _

def decomposition : (C ⊗[k] K) ≃ₐ[C] (∀ σ : K →ₐ[k] C, factor σ) :=
  ((PrimeSpectrum.toPiLocalizationEquiv (C ⊗[k] K)).restrictScalars C).trans
    (AlgEquiv.piCongrLeft C (fun p : PrimeSpectrum (C ⊗[k] K) =>
      Localization.AtPrime p.asIdeal) places).symm


omit [IsAlgClosed C] in
theorem factorFinite (σ : K →ₐ[k] C) : Module.Finite C (factor σ) :=
  Module.Finite.of_surjective
    (IsScalarTower.toAlgHom C (C ⊗[k] K) (factor σ)).toLinearMap
    (IsArtinianRing.localization_surjective (place σ).asIdeal.primeCompl _)

omit [IsAlgClosed C] in
theorem multiplicity_pos (σ : K →ₐ[k] C) : 0 < multiplicity σ := by
  let := factorFinite σ
  exact Module.finrank_pos

theorem multiplicity_sum [Fintype (K →ₐ[k] C)] :
    ∑ σ : K →ₐ[k] C, multiplicity σ = Module.finrank k K := by
  let : ∀ σ : K →ₐ[k] C, Module.Finite C (factor σ) := factorFinite
  exact (Module.finrank_pi_fintype C (M := fun σ : K →ₐ[k] C => factor σ)).symm.trans
    (decomposition.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange)


section Local
variable {F B R S : Type u} [Field F] [CommRing B] [Algebra F B]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]

def residueMap (R : Type u) [CommRing R] [Algebra F R] (ρ : B →ₐ[F] F) :
    R ⊗[F] B →ₐ[R] R :=
  AlgHom.liftEquiv F R B R ((Algebra.ofId F R).comp ρ)

theorem norm_specialize [Module.Finite F B] (f : R →ₐ[F] S) (x : R ⊗[F] B) :
    f (Algebra.norm R x) =
      Algebra.norm S (Algebra.TensorProduct.map f (AlgHom.id F B) x) := by
  classical
  let b := Module.Free.chooseBasis F B
  rw [Algebra.norm_eq_matrix_det (b.baseChange R),
    Algebra.norm_eq_matrix_det (b.baseChange S), AlgHom.map_det]
  congr 1
  ext i j
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]
  | tmul r a =>
    simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.tmul_mul_tmul]

variable [IsArtinianRing B] [IsLocalRing B]

theorem nilpotent_difference (ρ : B →ₐ[F] F) (x : R ⊗[F] B) :
    IsNilpotent (algebraMap R (R ⊗[F] B) (residueMap R ρ x) - x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (Commute.all _ _).isNilpotent_add hx hy
  | tmul r a =>
    have h : IsNilpotent (algebraMap F B (ρ a) - a) := by
      rw [Ring.KrullDimLE.isNilpotent_iff_mem_nonunits]
      intro hu
      have := hu.map ρ
      simp at this
    have h' := h.map (Algebra.TensorProduct.includeRight (A := R) (R := F))
    convert h'.smul r using 1
    change (r * algebraMap F R (ρ a)) ⊗ₜ[F] (1 : B) - r ⊗ₜ[F] a =
      r • ((1 : R) ⊗ₜ[F] (algebraMap F B (ρ a) - a))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_sub,
      Algebra.algebraMap_eq_smul_one (R := F) (A := B), ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

variable [Module.Finite F B]

theorem norm_local_reduced [IsReduced R] (ρ : B →ₐ[F] F) (x : R ⊗[F] B) :
    Algebra.norm R x = residueMap R ρ x ^ Module.finrank F B := by
  classical
  let b := Module.finBasis F B
  let m := Algebra.leftMulMatrix (b.baseChange R)
  have h := (nilpotent_difference ρ x).map m
  rw [map_sub, m.commutes] at h
  have hc := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have eq := (hc.map (Polynomial.evalRingHom (residueMap R ρ x))).eq_zero
  rw [map_sub, sub_eq_zero, Polynomial.coe_evalRingHom, Matrix.eval_charpoly,
    Polynomial.eval_pow, Polynomial.eval_X, Fintype.card_fin] at eq
  change (Matrix.scalar _ _ - (Matrix.scalar _ (residueMap R ρ x) - m x)).det = _ at eq
  rw [sub_sub_cancel] at eq
  exact (Algebra.norm_eq_matrix_det (b.baseChange R) x).trans eq

/-- Polynomial specialization avoids assuming that the scheme of parameters is reduced. -/
theorem norm_local (ρ : B →ₐ[F] F) (x : R ⊗[F] B) :
    Algebra.norm R x = residueMap R ρ x ^ Module.finrank F B := by
  let f : MvPolynomial R F →ₐ[F] R := MvPolynomial.aeval id
  have hf : Function.Surjective f := fun r => ⟨MvPolynomial.X r, MvPolynomial.aeval_X id r⟩
  obtain ⟨y,rfl⟩ := Algebra.TensorProduct.map_surjective f (AlgHom.id F B) hf
    Function.surjective_id x
  rw [← norm_specialize, norm_local_reduced ρ, map_pow]
  congr 1
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul r a => simp [residueMap]

end Local

section Products
variable {R : Type u} [CommRing R]

def splitFirst {n : ℕ} (B : Fin (n+1) → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra R (B i)] :
    (∀ i, B i) ≃ₐ[R] B 0 × (∀ i : Fin n, B i.succ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv y := by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem norm_prod {B D : Type u} [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    [Module.Free R B] [Module.Free R D] [Module.Finite R B] [Module.Finite R D]
    (x : B × D) : Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 :=
  LinearMap.det_prodMap (Algebra.lmul R B x.1) (Algebra.lmul R D x.2)

theorem norm_pi (R : Type u) [CommRing R] {n : ℕ} (B : Fin n → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, Module.Free R (B i)] [∀ i, Module.Finite R (B i)]
    (x : ∀ i, B i) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  induction n with
  | zero => rw [Algebra.norm_apply, LinearMap.det_eq_one_of_subsingleton, Fintype.prod_empty]
  | succ n ih =>
    rw [← Algebra.norm_eq_of_algEquiv (splitFirst (R := R) B), norm_prod, Fin.prod_univ_succ]
    exact congrArg (Algebra.norm R (x 0) * ·) (ih (fun i => B i.succ) (fun i => x i.succ))

theorem norm_split {n : ℕ} (x : Fin n → R) :
    Algebra.norm R x = ∏ i, x i := by
  simpa using norm_pi R (fun _ : Fin n => R) x

end Products

def character (σ : K →ₐ[k] C) : factor σ →ₐ[C] C :=
  IsLocalization.liftAlgHom (M := (place σ).asIdeal.primeCompl)
    (f := AlgHom.liftEquiv k C K C σ) (fun y => isUnit_iff_ne_zero.mpr y.property)

theorem character_apply (σ : K →ₐ[k] C) (x : C ⊗[k] K) :
    character σ (decomposition x σ) = AlgHom.liftEquiv k C K C σ x := by
  change character σ (algebraMap (C ⊗[k] K) (factor σ) x) = _
  unfold character
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

section Extension
variable (R : Type u) [CommRing R] [Algebra C R] {n : ℕ}
    (σ : Fin n ≃ (K →ₐ[k] C))

def decomposeOver : (R ⊗[C] (C ⊗[k] K)) ≃ₐ[R] (∀ i, R ⊗[C] factor (σ i)) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R)
    (decomposition.trans (AlgEquiv.piCongrLeft C factor σ).symm)).trans
      (Algebra.TensorProduct.piRight C R R (fun i => factor (σ i)))

theorem component_residue (x : R ⊗[C] (C ⊗[k] K)) (i : Fin n) :
    residueMap R (character (σ i)) (decomposeOver R σ x i) =
      residueMap R (AlgHom.liftEquiv k C K C (σ i)) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, Pi.add_apply, map_add, map_add, hx, hy]
  | tmul r a =>
    change r * algebraMap C R (character (σ i) (decomposition a (σ i))) =
      r * algebraMap C R (AlgHom.liftEquiv k C K C (σ i) a)
    rw [character_apply]

/-- Norm of a transition function after scalar extension, including inseparable factors. -/
theorem norm_conjugates (x : R ⊗[C] (C ⊗[k] K)) :
    Algebra.norm R x = ∏ i, residueMap R (AlgHom.liftEquiv k C K C (σ i)) x ^
        multiplicity (σ i) := by
  let : ∀ i : Fin n, Module.Finite C (factor (σ i)) := fun i => factorFinite (σ i)
  rw [← Algebra.norm_eq_of_algEquiv (decomposeOver R σ), norm_pi R (fun i => R ⊗[C] factor (σ i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_local (character (σ i)), component_residue]
  rfl

end Extension

section Sheaves
open Opposite
open SchemeFoundations.LineBundles (tensorIso tensorUnitRight tensorAssociator eval
  restrictFrame dualEvaluation tensorLineBundle dualLineBundle)
open private restrict_eval_isIso isIso_of_locally_app isEvaluation_eval from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private squarePullbackMap squarePullbackMap_app from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankStratumDeterminant

variable {X Y T : Scheme.{u}}

def comparison (q : Y ⟶ X) (g : T ⟶ X) (M : Y.Modules) :
    (Scheme.Modules.pullback g).obj ((push q).obj M) ⟶
      (push (pullback.snd q g)).obj ((Scheme.Modules.pullback (pullback.fst q g)).obj M) :=
  squarePullbackMap g q (pullback.snd q g) (pullback.fst q g) pullback.condition
    (P := M) (𝟙 _) (𝟙 _)

theorem comparison_of_isIso (q : Y ⟶ X) (g : T ⟶ X) (M : Y.Modules)
    [IsIso (comparison q g M)] : PushComparison q g M := by
  refine ⟨asIso (comparison q g M), ?_⟩
  intro U s
  exact squarePullbackMap_app g q (pullback.snd q g) (pullback.fst q g) pullback.condition
    (P := M) (𝟙 _) (𝟙 _) U s

theorem evalIso (A : LineBundle X) (B : X.Modules) : IsIso (eval A.val B) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := A.property x
  refine ⟨U, hx, fun V hV => ?_⟩
  have hi := restrict_eval_isIso V.ι (N := B) (restrictFrame hV e)
  have h := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hi ⊤
  have ht : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by simp
  rw [← ht]
  exact h

def contraction (A B : LineBundle X) : tensor (internalHom A.val B.val) A.val ≅ B.val :=
  letI := evalIso A B.val
  asIso (eval A.val B.val)

def homFormula (A B : LineBundle X) :
    internalHom A.val B.val ≅ tensor B.val (dual A.val) := by
  let H := internalHom A.val B.val
  let v := contraction A (SchemeFoundations.LineBundles.trivialLineBundle X)
  let d := SchemeFoundations.LineBundles.tensorSymmetry A.val (dual A.val) ≪≫ v
  exact (tensorUnitRight H).symm ≪≫ tensorIso (Iso.refl H) d.symm ≪≫
    (tensorAssociator H A.val (dual A.val)).symm ≪≫
    tensorIso (contraction A B) (Iso.refl _)

def homLine (A B : LineBundle X) : LineBundle X := by
  refine ⟨internalHom A.val B.val, ?_⟩
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := (tensorLineBundle B (dualLineBundle A)).property x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso (homFormula A B) ≪≫ e⟩⟩

def homSection {A B : X.Modules} (f : A ⟶ B) : Γ(internalHom A B, ⊤) :=
  (homToSheaf A B).app (op ⊤)
    (show HomOn A B ⊤ from
      ⟨Functor.whiskerLeft (Over.forget (⊤ : X.Opens)).op f.mapPresheaf,
        fun _ a s => f.app_smul a s⟩)

theorem homSection_eval {A B : X.Modules} (f : A ⟶ B) (U : X.Opens) (x : Γ(A, U)) :
    (eval A B).app U (tensorSection _ _ U
      (restrictSection (M := internalHom A B) (homOfLE le_top) (homSection f)) x) =
    f.app U x := by
  let a : HomOn A B ⊤ :=
    ⟨Functor.whiskerLeft (Over.forget (⊤ : X.Opens)).op f.mapPresheaf,
      fun _ r y => f.app_smul r y⟩
  let i : U ⟶ ⊤ := homOfLE le_top
  have h : restrictSection (M := internalHom A B) i (homSection f) =
      (homToSheaf A B).app (op U) (HomOn.restrict i a) :=
    (PresheafOfModules.naturality_apply (homToSheaf A B) i.op a).symm
  rw [h, isEvaluation_eval A B U]
  rfl


/-- Construct the norm line and all its sections from the maps of volume lines. -/
def ofDeterminants (q : Y ⟶ X) (L : LineBundle Y)
    (hr : SameRank ((push q).obj (unit Y)) ((push q).obj L.val))
    (A : Volume ((push q).obj (unit Y))) (B : Volume ((push q).obj L.val))
    (d : Γ(L.val, ⊤) → (A.line.val ⟶ B.line.val))
    (hd : ∀ (s : Γ(L.val, ⊤)) (U : X.Opens) (h : IsAffineOpen U) (n : ℕ)
      (b : Frame ((push q).obj (unit Y)) U n) (c : Frame ((push q).obj L.val) U n),
      (d s).app U (A.wedge U h n b) =
        c.det (fun i => multiply q L s U (b i)) • B.wedge U h n c) :
    Norm q L where
  rank := hr
  source := A
  target := B
  line := homLine A.line B.line
  formula := homFormula A.line B.line
  contract := contraction A.line B.line
  normSection s := homSection (d s)
  determinant s U h n b c := (homSection_eval (d s) U _).trans (hd s U h n b c)

def multiplyLinear (q : Y ⟶ X) (L : LineBundle Y) (s : Γ(L.val, ⊤)) (U : X.Opens) :
    Γ((push q).obj (unit Y), U) →ₗ[Γ(X,U)] Γ((push q).obj L.val, U) where
  toFun := multiply q L s U
  map_add' a b := add_smul (show Γ(Y, q ⁻¹ᵁ U) from a) (show Γ(Y, q ⁻¹ᵁ U) from b)
    (restrictSection (M := L.val) (homOfLE (show q ⁻¹ᵁ U ≤ ⊤ from le_top)) s)
  map_smul' r a := mul_smul (q.app U r) (show Γ(Y, q ⁻¹ᵁ U) from a)
    (restrictSection (M := L.val) (homOfLE (show q ⁻¹ᵁ U ≤ ⊤ from le_top)) s)


/-- Checking the formula in one pair of frames on an affine suffices. -/
theorem determinant_change {M P : X.Modules} (A : Volume M) (B : Volume P)
    (f : A.line.val ⟶ B.line.val) (U : X.Opens) (h : IsAffineOpen U) (n : ℕ)
    (u : Γ(M,U) →ₗ[Γ(X,U)] Γ(P,U))
    (b b' : Frame M U n) (c c' : Frame P U n)
    (hf : f.app U (A.wedge U h n b) = c.det (u ∘ b) • B.wedge U h n c) :
    f.app U (A.wedge U h n b') = c'.det (u ∘ b') • B.wedge U h n c' := by
  have source : c.det (u ∘ b') = c.det (u ∘ b) * b.det b' :=
    DFunLike.congr_fun ((c.det.compLinearMap u).eq_smul_basis_det b) (⇑b')
  have target : c.det (u ∘ b') = c.det c' * c'.det (u ∘ b') :=
    DFunLike.congr_fun (c.det.eq_smul_basis_det c') (u ∘ b')
  rw [A.change U h n b b', f.app_smul, hf, B.change U h n c c',
    smul_smul, smul_smul, mul_comm, ← source, target, mul_comm]

/-- When a local generator identifies the pulled line with the algebra,
the matrix coefficient of the section is the algebra norm. -/
theorem coefficient_of_generator {R S P : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] {n : ℕ} (b : Module.Basis (Fin n) R S)
    (t : S ≃ₗ[R] P) (a : S) :
    (b.map t).det (fun i => t (a * b i)) = Algebra.norm R a := by
  rw [Module.Basis.det_map]
  simp only [Function.comp_def, LinearEquiv.symm_apply_apply]
  change b.det ((Algebra.lmul R S a) ∘ b) = _
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, Algebra.norm_apply]

theorem norm_in_frame {q : Y ⟶ X} {L : LineBundle Y} (N : Norm q L)
    (s : Γ(L.val, ⊤)) (U : X.Opens) (h : IsAffineOpen U) (n : ℕ)
    (b : Frame ((push q).obj (unit Y)) U n)
    (t : Γ((push q).obj (unit Y),U) ≃ₗ[Γ(X,U)] Γ((push q).obj L.val,U))
    (a : Γ(Y, q ⁻¹ᵁ U))
    (ha : ∀ r : Γ(Y, q ⁻¹ᵁ U), multiply q L s U r = t (a * r)) :
    letI := (q.app U).hom.toAlgebra
    N.contract.hom.app U (tensorSection _ _ U
      (restrictSection (M := N.line.val) (homOfLE le_top) (N.normSection s))
      (N.source.wedge U h n b)) =
    Algebra.norm Γ(X,U) a • N.target.wedge U h n (b.map t) := by
  let := (q.app U).hom.toAlgebra
  rw [N.determinant s U h n b (b.map t)]
  have eq := coefficient_of_generator (R := Γ(X,U)) (S := Γ(Y,q ⁻¹ᵁ U))
    (P := Γ((push q).obj L.val,U)) b t a
  simp_rw [ha]
  exact congrArg (fun r : Γ(X,U) => r • N.target.wedge U h n (b.map t)) eq

end Sheaves

section Restriction
variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module R M] [Module S M] [IsScalarTower R S M]

theorem projective_restrict [Module.Projective R S] [Module.Projective S M] :
    Module.Projective R M := by
  classical
  let : Module.Projective R (M →₀ S) :=
    Module.Projective.of_equiv' (finsuppLequivDFinsupp R).symm
  obtain ⟨g,hg⟩ := (Module.projective_def' (R := S) (P := M)).mp inferInstance
  exact Module.Projective.of_split (g.restrictScalars R)
    ((Finsupp.linearCombination S (id : M → M)).restrictScalars R)
    (congrArg (fun f : M →ₗ[S] M => f.restrictScalars R) hg)

variable [Module.Finite R S] [Module.Invertible S M]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem fiber_equiv (F : Type u) [Field F] [Algebra R F] :
    Nonempty ((F ⊗[R] M) ≃ₗ[F] (F ⊗[R] S)) := by
  let : IsArtinianRing (F ⊗[R] S) := IsArtinianRing.of_finite F _
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv
    (R := F ⊗[R] S) (M := (F ⊗[R] S) ⊗[S] M)).mp inferInstance
  exact ⟨(Algebra.IsPushout.cancelBaseChange R F S (F ⊗[R] S) M).symm.trans
    (e.restrictScalars F)⟩

theorem finite_projective_same_rank [Module.Projective R S] :
    Module.Finite R M ∧ Module.Projective R M ∧
      ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) =
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber S) := by
  refine ⟨Module.Finite.trans S M, projective_restrict R S M, fun p => ?_⟩
  obtain ⟨e⟩ := fiber_equiv R S M p.asIdeal.ResidueField
  exact e.finrank_eq

end Restriction

theorem affine_rank (A : CommRingCat.{u}) (B M : Type u)
    [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Invertible B M] (n : ℕ)
    (h : IsLocallyFreeOfRank (tilde (ModuleCat.of A B)) n) :
    IsLocallyFreeOfRank (tilde (ModuleCat.of A M)) n := by
  obtain ⟨hfin, hp, hr⟩ := (QCoh.rank A (ModuleCat.of A B) n).mp h
  let : Module.Finite A B := hfin
  let : Module.Projective A B := hp
  obtain ⟨hm, hm', he⟩ := finite_projective_same_rank A B M
  exact (QCoh.rank A (ModuleCat.of A M) n).mpr ⟨hm, hm', fun p => (he p).trans (hr p)⟩


section RankOne
variable (B M : Type u) [CommRing B] [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.Projective B M]

theorem rankOne_base (hr : ∀ p : PrimeSpectrum B, Module.rankAtStalk M p = 1)
    (D : Type u) [CommRing D] [Algebra B D] (p : PrimeSpectrum D) :
    Module.rankAtStalk (D ⊗[B] M) p = 1 := by
  rw [Module.rankAtStalk_baseChange, hr]

theorem rankOne_semilocal [Finite (MaximalSpectrum B)]
    (hr : ∀ p : PrimeSpectrum B, Module.rankAtStalk M p = 1) :
    Nonempty (M ≃ₗ[B] B) := by
  suffices Nonempty (Module.Basis (Fin 1) B M) by
    obtain ⟨b⟩ := this
    exact ⟨b.equiv (Module.Basis.singleton (Fin 1) B) (Equiv.refl _)⟩
  apply Module.nonempty_basis_of_flat_of_finrank_eq
  intro p
  let := Ideal.Quotient.field p.asIdeal
  have e := rankOne_base B M hr (B ⧸ p.asIdeal) ⟨⊥,inferInstance⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at e
  exact e

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem fiber_rankOne (R : Type u) [CommRing R] [Algebra R B] [Module.Finite R B]
    [Module R M] [IsScalarTower R B M] (hr : ∀ p : PrimeSpectrum B, Module.rankAtStalk M p = 1)
    (F : Type u) [Field F] [Algebra R F] :
    Nonempty ((F ⊗[R] M) ≃ₗ[F] (F ⊗[R] B)) := by
  let : IsArtinianRing (F ⊗[R] B) := IsArtinianRing.of_finite F _
  obtain ⟨e⟩ := rankOne_semilocal (F ⊗[R] B) _ (rankOne_base B M hr _)
  exact ⟨(Algebra.IsPushout.cancelBaseChange R F B (F ⊗[R] B) M).symm.trans
    (e.restrictScalars F)⟩
end RankOne

theorem affine_rank_of_rankOne (A B : CommRingCat.{u}) [Algebra A B] (M : ModuleCat.{u} B)
    [Module A M] [IsScalarTower A B M] (n : ℕ)
    (h : IsLocallyFreeOfRank (tilde (ModuleCat.of A B)) n)
    (hM : IsLocallyFreeOfRank (tilde M) 1) :
    IsLocallyFreeOfRank (tilde (ModuleCat.of A M)) n := by
  obtain ⟨hfin, hp, hr⟩ := (QCoh.rank A (ModuleCat.of A B) n).mp h
  let : Module.Finite A B := hfin
  let : Module.Projective A B := hp
  obtain ⟨hf, hpr, hrank⟩ := (QCoh.rank B M 1).mp hM
  have ht : ∀ p : PrimeSpectrum B, Module.rankAtStalk M p = 1 := by
    intro p
    rw [Module.rankAtStalk_eq, hrank]
  refine (QCoh.rank A (ModuleCat.of A M) n).mpr
    ⟨Module.Finite.trans B M, projective_restrict A B M, fun p => ?_⟩
  obtain ⟨e⟩ := fiber_rankOne B M A ht p.asIdeal.ResidueField
  exact e.finrank_eq.trans (hr p)


theorem rank_transport {X : Scheme.{u}} {M N : X.Modules} {n : ℕ} (e : M ≅ N)
    (h : IsLocallyFreeOfRank M n) : IsLocallyFreeOfRank N n := by
  intro x
  obtain ⟨U,hx,⟨f⟩⟩ := h x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ f⟩⟩

theorem line_rank {X : Scheme.{u}} (L : LineBundle X) : IsLocallyFreeOfRank L.val 1 := by
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := L.property x
  exact ⟨U,hx,⟨e ≪≫ (coproductUniqueIso (fun _ : ULift.{u} (Fin 1) =>
    SheafOfModules.unit U.toScheme.ringCatSheaf)).symm⟩⟩

theorem line_qc {X : Scheme.{u}} (L : LineBundle X) : L.val.IsQuasicoherent := by
  apply SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent
  intro x
  obtain ⟨U,hx,h⟩ := line_rank L x
  exact ⟨U,hx,1,h⟩

theorem affine_push_rank {A B : CommRingCat.{u}} (φ : A ⟶ B) (L : LineBundle (Spec B))
    (n : ℕ) (h : IsLocallyFreeOfRank ((push (Spec.map φ)).obj (unit (Spec B))) n) :
    IsLocallyFreeOfRank ((push (Spec.map φ)).obj L.val) n := by
  let := φ.hom.toAlgebra
  let M := (moduleSpecΓFunctor (R := B)).obj L.val
  let := Module.restrictScalars A B M
  let := IsScalarTower.restrictScalars A B M
  have := (QCoh.reconstruction B L.val).mp (line_qc L)
  let e : tilde M ≅ L.val := asIso L.val.fromTildeΓ
  obtain ⟨_,p,_⟩ := SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas.{u}
  let e₁ : (push (Spec.map φ)).obj (unit (Spec B)) ≅ tilde (ModuleCat.of A B) :=
    (p φ).app (ModuleCat.of B B)
  let e₂ : (push (Spec.map φ)).obj L.val ≅ tilde (ModuleCat.of A M) :=
    (push (Spec.map φ)).mapIso e.symm ≪≫ (p φ).app M
  exact rank_transport e₂.symm (affine_rank_of_rankOne A B M n
    (rank_transport e₁ h) (rank_transport e.symm (line_rank L)))


open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
open private frameOfTrivialization topBasis from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

variable {X Y T : Scheme.{u}}

theorem restricted_line (L : LineBundle Y) (i : T ⟶ Y) [IsOpenImmersion i] :
    IsLineBundle (L.val.restrict i) := by
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := SchemeFoundations.LineBundles.pullbackIsLineBundle i _ L.property x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback i).app L.val) ≪≫ e⟩⟩

theorem push_rank_chart (q : Y ⟶ X) [IsAffineHom q] (L : LineBundle Y)
    {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ)
    (h : IsLocallyFreeOfRank (((push q).obj (unit Y)).restrict hU.fromSpec) n) :
    IsLocallyFreeOfRank (((push q).obj L.val).restrict hU.fromSpec) n := by
  obtain ⟨_,_,p,_⟩ := SchemeFoundations.AffineModuleOperations.affine_chart_comparison q hU
  let i := (hU.preimage q).fromSpec
  let L' : LineBundle (Spec Γ(Y,q ⁻¹ᵁ U)) := ⟨_, restricted_line L i⟩
  let e := p.app (unit Y) ≪≫ (push (Spec.map (q.app U))).mapIso (Scheme.Modules.restrictUnitIso i)
  exact rank_transport (p.app L.val).symm
    (affine_push_rank (q.app U) L' n (rank_transport e h))

set_option maxHeartbeats 800000 in
theorem sameRank (q : Y ⟶ X) (hq : FiniteFree q) (L : LineBundle Y) :
    SameRank ((push q).obj (unit Y)) ((push q).obj L.val) := by
  let := hq.1
  intro x
  obtain ⟨W,hx,n,e⟩ := hq.2 x
  obtain ⟨_,⟨U : X.Opens,hU,rfl⟩,hxU,hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  have hsub : Set.range hU.fromSpec ⊆ Set.range W.ι := by
    rw [hU.range_fromSpec, W.range_ι]
    exact hUW
  have he : IsLocallyFreeOfRank (((push q).obj (unit Y)).restrict hU.fromSpec) n := by
    intro y
    refine ⟨⊤, trivial, ?_⟩
    let i := (⊤ : (Spec Γ(X,U)).Opens).ι
    obtain ⟨d⟩ := shrink (j := i ≫ hU.fromSpec) (Set.range_comp_subset_range i hU.fromSpec |>.trans hsub) e
    exact ⟨((Scheme.Modules.restrictFunctorComp i hU.fromSpec).app _).symm ≪≫ d⟩
  obtain ⟨y,rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hxU
  obtain ⟨V,hy,⟨t⟩⟩ := push_rank_chart q L hU n he y
  let j := V.ι ≫ hU.fromSpec
  have hj : hU.fromSpec y ∈ Set.range j :=
    ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨_,⟨D : X.Opens,hD,rfl⟩,hxD,hDj⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hj
    (j.isOpenMap.isOpen_range)
  have hd : Set.range D.ι ⊆ Set.range j := by rw [D.range_ι]; exact hDj
  obtain ⟨a⟩ := shrink (hd.trans ((Set.range_comp_subset_range V.ι hU.fromSpec).trans hsub)) e
  have f := (Scheme.Modules.restrictFunctorComp V.ι hU.fromSpec).app ((push q).obj L.val) ≪≫ t
  obtain ⟨b⟩ := shrink (E := (push q).obj L.val) (d := n) hd ⟨f⟩
  exact ⟨D,hxD,hD,n,⟨a⟩,⟨b⟩,⟨topBasis (frameOfTrivialization a)⟩,
    ⟨topBasis (frameOfTrivialization b)⟩⟩

end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open Specs.SchemeFoundations.RelativeDifferentialSheaf
  (LocalFrame exteriorPowerPresheaf sheafifyModules)
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private shrinkFrame topBasis frameOfTrivialization topWedgeCoordinate
  topWedgeCoordinate_apply rankOneUnitEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
open private frameOfAffineBasis from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalConormalSymmetricModel
open private exteriorPowerPresheaf_map_mk topExteriorPowerBasis topExteriorPowerBasis_apply from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
open private isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {X Y : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {n : ℕ}

def Uniform (r : X → ℕ) (U : X.Opens) (n : ℕ) := ∀ x ∈ U, r x = n

theorem Uniform.mono {r : X → ℕ} (h : Uniform r U n) (i : V ≤ U) : Uniform r V n :=
  fun x hx => h x (i hx)

abbrev Graded (X : Scheme.{u}) := ℕ → X.PresheafOfModules

variable (r : X → ℕ) (P : Graded X)

abbrev parts (U : X.Opensᵒᵖ) := ∀ i : {n // Uniform r U.unop n}, (P i.val).obj U

open scoped Classical in
def cutMap {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    ModuleCat.of (X.presheaf.obj U) (parts r P U) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
        (ModuleCat.of (X.presheaf.obj V) (parts r P V)) :=
  letI := Module.compHom (parts r P V) (X.presheaf.map i).hom
  ModuleCat.ofHom (R := X.presheaf.obj U) (X := parts r P U) (Y := parts r P V) {
    toFun := fun s k => if h : Uniform r U.unop k.val then (P k.val).map i (s ⟨k.val,h⟩) else 0
    map_add' := by
      intro a b
      funext z; obtain ⟨n,h⟩ := z
      change (if t : Uniform r U.unop n then (P n).map i (a ⟨n,t⟩ + b ⟨n,t⟩) else 0) =
        (if t : Uniform r U.unop n then (P n).map i (a ⟨n,t⟩) else 0) +
        (if t : Uniform r U.unop n then (P n).map i (b ⟨n,t⟩) else 0)
      split
      · exact ((P n).map i).hom.map_add _ _
      · exact (zero_add _).symm
    map_smul' := by
      intro a b
      funext z; obtain ⟨n,h⟩ := z
      change (if h : Uniform r U.unop n then (P n).map i (a • b ⟨n,h⟩) else 0) =
        X.presheaf.map i a • (show (P n).obj V from if h : Uniform r U.unop n then (P n).map i (b ⟨n,h⟩) else 0)
      split
      · exact (P n).map_smul i a _
      · simp }

open scoped Classical in
def cut : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.mk (R := X.presheaf)
    (fun U => ModuleCat.of _ (parts r P U)) (fun i => cutMap r P i)
    (by
      intro U
      ext s
      funext z; obtain ⟨n,h⟩ := z
      change (if h : Uniform r U.unop n then (P n).map (𝟙 U) (s ⟨n,h⟩) else 0) = s ⟨n,h⟩
      rw [dite_eq_left h, PresheafOfModules.map_id]; rfl)
    (by
      intro U V W i j
      ext s
      funext z; obtain ⟨n,h⟩ := z
      change (if h : Uniform r U.unop n then (P n).map (i ≫ j) (s ⟨n,h⟩) else 0) =
        if k : Uniform r V.unop n then (P n).map j
          (if h : Uniform r U.unop n then (P n).map i (s ⟨n,h⟩) else 0) else 0
      by_cases a : Uniform r U.unop n
      · rw [dite_eq_left a, dite_eq_left (a.mono (leOfHom i.unop)), dite_eq_left a,
          PresheafOfModules.map_comp_apply]
      · simp [a]; intro; exact (map_zero ((P n).map j).hom).symm)

def projectionAt (h : Uniform r U n) :
    (cut r P).obj (op U) →ₗ[Γ(X,U)] (P n).obj (op U) :=
  LinearMap.proj (R := Γ(X,U)) (φ := fun i : {n // Uniform r U n} => (P i.val).obj (op U)) ⟨n,h⟩

def projEquiv (h : Uniform r U n) :
    (cut r P).obj (op U) ≃ₗ[Γ(X,U)] (P n).obj (op U) := by
  classical
  apply LinearEquiv.ofBijective (projectionAt r P h)
  constructor
  · intro a b eq
    by_cases hx : Nonempty U
    · obtain ⟨⟨x,hx⟩⟩ := hx
      funext k
      obtain ⟨m,hm⟩ := k
      obtain rfl : m = n := (hm x hx).symm.trans (h x hx)
      exact eq
    · have : Subsingleton Γ(X,U) := by
        constructor
        intro a b
        apply (show X.presheaf.IsSheaf from X.sheaf.property).section_ext
        intro x h
        exact (hx ⟨⟨x,h⟩⟩).elim
      have := Module.subsingleton Γ(X,U) ((cut r P).obj (op U))
      exact Subsingleton.elim _ _
  · intro y
    refine ⟨Pi.single (M := fun i : {n // Uniform r U n} => (P i.val).obj (op U)) ⟨n,h⟩ y, ?_⟩
    exact Pi.single_eq_same _ _

theorem proj_map (h : Uniform r U n) (i : V ⟶ U) (x : (cut r P).obj (op U)) :
    projEquiv r P (h.mono (leOfHom i)) ((cut r P).map i.op x) =
      (P n).map i.op (projEquiv r P h x) := by
  classical
  change (if t : Uniform r U n then (P n).map i.op (x ⟨n,t⟩) else 0) = _
  rw [dite_eq_left h]
  rfl


open scoped Classical in
def cutHom {P Q : Graded X} (f : ∀ n, P n ⟶ Q n) : cut r P ⟶ cut r Q where
  app U := ModuleCat.ofHom (R := X.presheaf.obj U) (X := parts r P U) (Y := parts r Q U) {
    toFun := fun s k => (f k.val).app U (s k)
    map_add' := fun x y => funext fun k => (f k.val).app U |>.hom.map_add (x k) (y k)
    map_smul' := fun a x => funext fun k => ((f k.val).app U).hom.map_smul a (x k) }
  naturality {U V} i := by
    ext s
    funext k
    obtain ⟨n,hn⟩ := k
    change (f n).app V (if h : Uniform r U.unop n then (P n).map i (s ⟨n,h⟩) else 0) =
      if h : Uniform r U.unop n then (Q n).map i ((f n).app U (s ⟨n,h⟩)) else 0
    split
    · exact PresheafOfModules.naturality_apply (f n) i _
    · exact map_zero ((f n).app V).hom

abbrev degrees (M : X.Modules) : Graded X :=
  fun n => exteriorPowerPresheaf (R := X.presheaf) M.val n

abbrev detPre (M : X.Modules) := cut r (degrees M)
abbrev detSheaf (M : X.Modules) : X.Modules := (sheafifyModules X).obj (detPre r M)
abbrev detUnit (M : X.Modules) : detPre r M ⟶ (detSheaf r M).val :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (𝟙 _)

def rawWedge (h : Uniform r U n) (v : Fin n → Γ(M,U)) : (detPre r M).obj (op U) :=
  (projEquiv r (degrees M) h).symm (exteriorPower.ιMulti Γ(X,U) n v)

def wedge (h : Uniform r U n) (v : Fin n → Γ(M,U)) : Γ(detSheaf r M,U) :=
  (detUnit r M).app (op U) (rawWedge r (M := M) h v)

theorem rawWedge_map (h : Uniform r U n) (i : V ⟶ U) (v : Fin n → Γ(M,U)) :
    (detPre r M).map i.op (rawWedge r (M := M) h v) =
      rawWedge r (M := M) (h.mono (leOfHom i)) (fun j => M.val.map i.op (v j)) := by
  apply (projEquiv r (degrees M) (h.mono (leOfHom i))).injective
  rw [proj_map r _ h, rawWedge, rawWedge, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact exteriorPowerPresheaf_map_mk M.val n i.op v


theorem wedge_map (h : Uniform r U n) (i : V ⟶ U) (v : Fin n → Γ(M,U)) :
    (detSheaf r M).presheaf.map i.op (wedge r (M := M) h v) =
      wedge r (M := M) (h.mono (leOfHom i)) (fun j => M.val.map i.op (v j)) := by
  exact (PresheafOfModules.naturality_apply (detUnit r M) i.op _).symm.trans
    (congrArg ((detUnit r M).app (op V)) (rawWedge_map r h i v))

theorem wedge_det (h : Uniform r U n) (b : Frame M U n) (v : Fin n → Γ(M,U)) :
    wedge r (M := M) h v = b.det v • wedge r (M := M) h b := by
  have e : exteriorPower.ιMulti Γ(X,U) n v =
      b.det v • exteriorPower.ιMulti Γ(X,U) n b := by
    apply (topWedgeCoordinate b).injective
    rw [map_smul, topWedgeCoordinate_apply, topWedgeCoordinate_apply, Module.Basis.det_self,
      smul_eq_mul, mul_one]
  unfold wedge rawWedge
  erw [e, map_smul]
  exact ((detUnit r M).app (op U)).hom.map_smul _ _

def rawBasis (h : Uniform r U n) (b : Frame M U n) :
    Module.Basis (Fin 1) Γ(X,U) ((detPre r M).obj (op U)) :=
  (topExteriorPowerBasis b).map (projEquiv r (degrees M) h).symm

theorem rawBasis_zero (h : Uniform r U n) (b : Frame M U n) :
    rawBasis r h b 0 = rawWedge r (M := M) h b := by
  rw [rawBasis, Module.Basis.map_apply, topExteriorPowerBasis_apply]
  rfl

def detLocalEquiv (h : Uniform r U n) (b : LocalFrame M U n) :
    (detPre r M).obj (op U) ≃ₗ[Γ(X,U)] Γ(detSheaf r M,U) :=
  rankOneUnitEquiv (detPre r M)
    (fun V => rawBasis r (M := M) (h.mono (leOfHom V.hom)) (b.basis V)) (by
      intro V W i
      rw [rawBasis_zero, rawBasis_zero, rawWedge_map]
      exact congrArg (rawWedge r (M := M) _) (funext (b.map_basis i)))

theorem wedge_bijective (h : Uniform r U n) (b : LocalFrame M U n) :
    Function.Bijective (fun a : Γ(X,U) => a • wedge r (M := M) h (topBasis b)) := by
  let e := ((projEquiv r (degrees M) h).trans (topWedgeCoordinate (topBasis b))).symm.trans
    (detLocalEquiv r h b)
  have e1 : e 1 = wedge r (M := M) h (topBasis b) := by
    have t : (topWedgeCoordinate (topBasis b)).symm 1 =
        exteriorPower.ιMulti Γ(X,U) n (topBasis b) := by
      rw [LinearEquiv.symm_apply_eq, topWedgeCoordinate_apply, Module.Basis.det_self]
    change detLocalEquiv r h b ((projEquiv r (degrees M) h).symm
      ((topWedgeCoordinate (topBasis b)).symm 1)) = _
    rw [t]
    rfl
  have eq : (fun a : Γ(X,U) => a • wedge r (M := M) h (topBasis b)) = ⇑e := by
    funext a
    rw [← e1, ← map_smul, smul_eq_mul, mul_one]
  rw [eq]
  exact e.bijective

theorem wedge_generates (h : Uniform r U n) (b : LocalFrame M U n) (c : Frame M U n) :
    IsIso (sectionMap (M := detSheaf r M) (U := U) (wedge r (M := M) h c)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V i
  let j := homOfLE i
  let d := (topBasis b).det c
  have hu : IsUnit (X.presheaf.map j.op d) :=
    ((topBasis b).isUnit_det c).map (X.presheaf.map j.op).hom
  have eq : (detSheaf r M).presheaf.map j.op (wedge r (M := M) h c) =
      X.presheaf.map j.op d • wedge r (M := M) (h.mono i) (topBasis (shrinkFrame b i)) := by
    rw [wedge_det r h (topBasis b), Scheme.Modules.map_smul, wedge_map]
    refine congrArg (fun v : Fin n → Γ(M,V) => X.presheaf.map j.op d •
      wedge r (M := M) (h.mono i) v) ?_
    exact funext (b.map_basis (Over.homMk j : Over.mk j ⟶ Over.mk (𝟙 U)))
  change Function.Bijective (fun a : Γ(X,V) => a • (detSheaf r M).presheaf.map j.op (wedge r (M := M) h c))
  rw [eq]
  simp_rw [← mul_smul]
  exact (wedge_bijective r (h.mono i) (shrinkFrame b i)).comp (IsUnit.isUnit_iff_mulRight_bijective.mp hu)


structure Ranked (M : X.Modules) : Prop where
  qc : M.IsQuasicoherent
  frames : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (LocalFrame M U (r x))

theorem Ranked.uniform {r : X → ℕ} (H : Ranked r M) (b : LocalFrame M U n) :
    Uniform r U n := by
  intro x hx
  obtain ⟨V,hv,⟨c⟩⟩ := H.frames x
  let : Nonempty (U ⊓ V : X.Opens) := ⟨⟨x,hx,hv⟩⟩
  let v := topBasis (shrinkFrame c (show U ⊓ V ≤ V from inf_le_right))
  let u := topBasis (shrinkFrame b (show U ⊓ V ≤ U from inf_le_left))
  simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis v).symm.trans (Module.finrank_eq_card_basis u)

theorem rankedPair (h : SameRank M N) : ∃ r : X → ℕ, Ranked r M ∧ Ranked r N := by
  unfold SameRank at h
  choose U hx ha d a b using h
  have hM : IsFiniteLocallyFree M := fun x => ⟨U x, hx x, d x, a x⟩
  have hN : IsFiniteLocallyFree N := fun x => ⟨U x, hx x, d x, (b x).1⟩
  exact ⟨d,
    ⟨SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent M hM,
      fun x => ⟨U x,hx x,⟨frameOfTrivialization (a x).some⟩⟩⟩,
    ⟨SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent N hN,
      fun x => ⟨U x,hx x,⟨frameOfTrivialization (b x).1.some⟩⟩⟩⟩

theorem detLine (H : Ranked r M) : IsLineBundle (detSheaf r M) := by
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := H.frames x
  have := wedge_generates r (H.uniform b) b (topBasis b)
  exact ⟨U,hx,⟨(asIso (sectionMap (M := detSheaf r M) (U := U)
    (wedge r (M := M) (H.uniform b) (topBasis b)))).symm⟩⟩

theorem uniformAffine (H : Ranked r M) (hU : IsAffineOpen U) (b : Frame M U n) :
    Uniform r U n :=
  H.uniform (frameOfAffineBasis H.qc ⟨U,hU⟩ b).some

def volume (H : Ranked r M) : Volume M where
  line := ⟨_,detLine r H⟩
  wedge _ h _ b := wedge r (M := M) (uniformAffine r H h b) b
  generates U h n b := wedge_generates r _ (frameOfAffineBasis H.qc ⟨U,h⟩ b).some b
  change _ _ _ b c := wedge_det r _ b c
  restrict U V i h k n b c he := by
    apply (wedge_map r (uniformAffine r H h b) i (M := M) b).trans
    exact congrArg (wedge r (M := M) (uniformAffine r H k c)) (funext he)


open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPowerMap exteriorPowerMap_apply_mk)

set_option maxHeartbeats 600000 in
theorem exteriorNatural {A B : CommRingCat.{u}} (φ : A ⟶ B)
    {D E : ModuleCat.{u} A} {D' E' : ModuleCat.{u} B}
    (a : D ⟶ (ModuleCat.restrictScalars φ.hom).obj D')
    (b : E ⟶ (ModuleCat.restrictScalars φ.hom).obj E')
    (f : D ⟶ E) (g : D' ⟶ E')
    (h : ∀ x, g (a x) = b (f x)) (n : ℕ) :
    exteriorPowerMap φ n a ≫ (ModuleCat.restrictScalars φ.hom).map (ModuleCat.exteriorPower.map g n) =
      ModuleCat.exteriorPower.map f n ≫ exteriorPowerMap φ n b := by
  apply ModuleCat.exteriorPower.hom_ext
  apply ModuleCat.AlternatingMap.ext
  intro v
  change ModuleCat.exteriorPower.map g n (exteriorPowerMap φ n a
      (ModuleCat.exteriorPower.mk v)) =
    exteriorPowerMap φ n b (ModuleCat.exteriorPower.map f n (ModuleCat.exteriorPower.mk v))
  refine (congrArg (fun t : D'.exteriorPower n => ModuleCat.exteriorPower.map g n t)
    (exteriorPowerMap_apply_mk φ n a v)).trans ?_
  refine (ModuleCat.exteriorPower.map_mk g (a ∘ v)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : E.exteriorPower n => exteriorPowerMap φ n b t)
    (ModuleCat.exteriorPower.map_mk f v)).symm
  refine Eq.trans ?_ (exteriorPowerMap_apply_mk φ n b (f ∘ v)).symm
  exact congrArg (ModuleCat.exteriorPower.mk (M := E')) (funext fun j => h (v j))

abbrev secObj (M : X.Modules) (U : X.Opensᵒᵖ) :=
  PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val U

abbrev secHom (f : M ⟶ N) (U : X.Opensᵒᵖ) : secObj M U ⟶ secObj N U := f.val.app U

def degreeMap (f : M ⟶ N) (n : ℕ) : degrees M n ⟶ degrees N n where
  app U := ModuleCat.exteriorPower.map (secHom f U) n
  naturality {U V} i := exteriorNatural (X.presheaf.map i)
    (M.val.map i) (N.val.map i) (secHom f U) (secHom f V)
    (PresheafOfModules.naturality_apply f.val i) n

theorem cutHom_wedge (f : M ⟶ N) (h : Uniform r U n) (v : Fin n → Γ(M,U)) :
    (cutHom r (degreeMap f)).app (op U) (rawWedge r (M := M) h v) =
    rawWedge r (M := N) h (fun j => f.app U (v j)) := by
  apply (projEquiv r (degrees N) h).injective
  change ModuleCat.exteriorPower.map (secHom f (op U)) n
    (projEquiv r (degrees M) h (rawWedge r (M := M) h v)) = _
  rw [rawWedge, rawWedge, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact ModuleCat.exteriorPower.map_mk (secHom f (op U)) v

def detMap (f : M ⟶ N) : detSheaf r M ⟶ detSheaf r N :=
  (sheafifyModules X).map (cutHom r (degreeMap f))

theorem detMap_wedge (f : M ⟶ N) (h : Uniform r U n) (v : Fin n → Γ(M,U)) :
    (detMap r f).app U (wedge r (M := M) h v) =
    wedge r (M := N) h (fun j => f.app U (v j)) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have hu (P : X.Modules) : detUnit r P = adj.unit.app (detPre r P) := by
    change adj.homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_unit]
    exact Category.comp_id _
  have eq : detUnit r M ≫ (detMap r f).val = cutHom r (degreeMap f) ≫ detUnit r N := by
    rw [hu, hu]
    exact (adj.unit.naturality (cutHom r (degreeMap f))).symm
  exact (congr($(eq).app (op U) (rawWedge r (M := M) h v))).trans
    (congrArg ((detUnit r N).app (op U)) (cutHom_wedge r f h v))

def pushSection (q : Y ⟶ X) (L : LineBundle Y) (s : Γ(L.val,⊤)) :
    (push q).obj (unit Y) ⟶ (push q).obj L.val :=
  (push q).map ((SheafOfModules.unitHomEquiv
    (show SheafOfModules Y.ringCatSheaf from L.val)).symm (globalSectionFamily _ s))

theorem construction : Specs.GeoVolumeTwo.FiniteNorm.construction.{u} := by
  intro X Y q hq L
  have hr := sameRank q hq L
  obtain ⟨r,A,B⟩ := rankedPair hr
  refine ⟨ofDeterminants q L hr (volume r A) (volume r B)
    (fun s => detMap r (pushSection q L s)) ?_⟩
  intro s U h n b c
  exact (detMap_wedge r (pushSection q L s) (uniformAffine r A h b) b).trans
    (wedge_det r (uniformAffine r B h c) c (fun j => multiply q L s U (b j)))

end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private tensorOfPushout from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
open private affine_pullback_sections from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open private squarePullbackMap_app from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankStratumDeterminant
open SchemeFoundations.LineBundles (pullbackSection)
variable {X Y T : Scheme.{u}} (q : Y ⟶ X) (g : T ⟶ X) (M : Y.Modules)
    {U : X.Opens} {V : T.Opens}

theorem square_le (h : V ≤ g ⁻¹ᵁ U) :
    pullback.snd q g ⁻¹ᵁ V ≤ pullback.fst q g ⁻¹ᵁ q ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  exact (pullback.snd q g).preimage_mono h

theorem comparison_section (h : V ≤ g ⁻¹ᵁ U) (s : Γ(M,q ⁻¹ᵁ U)) :
    (comparison q g M).app V (restrictSection (M := (Scheme.Modules.pullback g).obj
      ((push q).obj M)) (homOfLE h)
        (pullbackSection g (M := (push q).obj M) (U := U) s)) =
      restrictSection (M := (Scheme.Modules.pullback (pullback.fst q g)).obj M)
        (homOfLE (square_le q g h)) (pullbackSection (pullback.fst q g) (M := M) s) := by
  have e : (comparison q g M).app (g ⁻¹ᵁ U)
      (pullbackSection g (M := (push q).obj M) (U := U) s) =
      restrictSection (M := (Scheme.Modules.pullback (pullback.fst q g)).obj M)
        (homOfLE (square_le q g (V := g ⁻¹ᵁ U) le_rfl))
        (pullbackSection (pullback.fst q g) (M := M) s) :=
    squarePullbackMap_app g q (pullback.snd q g) (pullback.fst q g) pullback.condition
      (P := M) (𝟙 _) (𝟙 _) U s
  let i := homOfLE h
  have a := congrArg (fun t => t (pullbackSection g (M := (push q).obj M) (U := U) s))
    ((comparison q g M).mapPresheaf.naturality i.op)
  refine a.trans ?_
  change ((push (pullback.snd q g)).obj _).presheaf.map i.op
    ((comparison q g M).app _ _) = _
  rw [e, Scheme.Modules.pushforward_obj_presheaf_map]
  unfold restrictSection
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem square_pushout [IsFinite q] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ g ⁻¹ᵁ U) :
    IsPushout (q.app U) (g.appLE U V h)
      ((pullback.fst q g).appLE _ _ (square_le q g h)) ((pullback.snd q g).app V) := by
  have he := (inf_eq_right.mpr (square_le q g h)).symm
  have H := IsPullback.of_hasPullback q g
  have hp := (isIso_pushoutSection_iff H h le_rfl he).mp
    (isIso_pushoutSection_of_isAffineOpen H h le_rfl he hU hV (hU.preimage q))
  simpa only [← Scheme.Hom.app_eq_appLE] using hp


set_option maxHeartbeats 800000 in
theorem comparison_affine [IsFinite q] (hM : M.IsQuasicoherent)
    (hP : ((push q).obj M).IsQuasicoherent) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ g ⁻¹ᵁ U) : IsIso ((comparison q g M).app V) := by
  let a := q.app U
  let b := g.appLE U V h
  let c := (pullback.fst q g).appLE _ _ (square_le q g h)
  let d := (pullback.snd q g).app V
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := c.hom.toAlgebra
  let D := ModuleCat.of Γ(Y,q ⁻¹ᵁ U) Γ(M,q ⁻¹ᵁ U)
  let := Module.compHom D a.hom
  obtain ⟨e,he⟩ := affine_pullback_sections g _ hP hV hU h
  obtain ⟨f,hf⟩ := affine_pullback_sections (pullback.fst q g) _ hM
    (hV.preimage (pullback.snd q g)) (hU.preimage q) (square_le q g h)
  obtain ⟨k,hk⟩ := tensorOfPushout a b c d (square_pushout q g hU hV h) D
  let l := k.symm.trans f.toAddEquiv
  have eq (x : Γ(T,V) ⊗[Γ(X,U)] Γ((push q).obj M,U)) :
      (comparison q g M).app V (e x) = l x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul v m =>
      have ev : e (v ⊗ₜ m) = v • e (1 ⊗ₜ m) := by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ev, Scheme.Modules.Hom.app_smul, he, comparison_section]
      have kv := (k.symm_apply_eq.mpr (hk v m).symm)
      change d v • _ = f (k.symm (v ⊗ₜ[Γ(X,U)] (show D from m)))
      rw [kv]
      have fv : f (d v ⊗ₜ m) = d v • f (1 ⊗ₜ m) := by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [fv,hf]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp (by
    rw [show (fun x => (comparison q g M).app V x) ∘ ⇑e = ⇑l from funext eq]
    exact l.bijective)

theorem comparison_iso [IsFinite q] (hM : M.IsQuasicoherent)
    (hP : ((push q).obj M).IsQuasicoherent) : IsIso (comparison q g M) := by
  let I := {V : T.Opens // IsAffineOpen V ∧ ∃ U : X.Opens, IsAffineOpen U ∧ V ≤ g ⁻¹ᵁ U}
  let B : I → T.Opens := Subtype.val
  have hb : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro W t ht
    obtain ⟨_,⟨U : X.Opens, hU,rfl⟩,hx,_⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g t)) isOpen_univ
    have ht' : t ∈ W ⊓ g ⁻¹ᵁ U := ⟨ht,hx⟩
    obtain ⟨V,hV,hv,hl⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens ht'
    exact ⟨V,⟨⟨V,hV,U,hU,hl.trans inf_le_right⟩,rfl⟩,hv,hl.trans inf_le_left⟩
  let F : T.Modules ⥤ TopCat.Sheaf Ab T := SheafOfModules.toSheaf _
  have hi : IsIso (F.map (comparison q g M)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    rintro ⟨V,hV,U,hU,h⟩
    exact comparison_affine q g M hM hP hU hV h
  have : IsIso ((Scheme.Modules.toPresheaf T).map (comparison q g M)) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab T) (F.map (comparison q g M))
  exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf T)


open SchemeFoundations.LineBundles (pullbackUnitIso restrictPullbackIso unitIsLineBundle)
open SchemeFoundations.FiniteLocallyFreeDualTensor (finiteLocallyFree_isQuasicoherent)

theorem finiteFree_transport {A B : X.Modules} (e : A ≅ B)
    (h : IsFiniteLocallyFree A) : IsFiniteLocallyFree B := by
  intro x
  obtain ⟨U,hx,n,⟨f⟩⟩ := h x
  exact ⟨U,hx,n,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ f⟩⟩

theorem finiteFree_pullback {A : X.Modules} (h : IsFiniteLocallyFree A) :
    IsFiniteLocallyFree ((Scheme.Modules.pullback g).obj A) := by
  intro t
  obtain ⟨U,hx,n,⟨f⟩⟩ := h (g t)
  let F := Scheme.Modules.pullback (g ∣_ U)
  have : PreservesColimitsOfSize.{u,u} F :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u} (Scheme.Modules.pullback (g ∣_ U)))
  exact ⟨g ⁻¹ᵁ U,hx,n,⟨restrictPullbackIso g U A ≪≫ F.mapIso f ≪≫
    (SheafOfModules.mapFreeIso F (ULift.{u} (Fin n)) (pullbackUnitIso (g ∣_ U)).symm).symm⟩⟩

theorem lineComparison (hq : FiniteFree q) (L : LineBundle Y) :
    IsIso (comparison q g L.val) := by
  let := hq.1
  apply comparison_iso q g _ (line_qc L)
  apply finiteLocallyFree_isQuasicoherent
  intro x
  obtain ⟨U,hx,_,n,_,e,_⟩ := sameRank q hq L x
  exact ⟨U,hx,n,e⟩

theorem finiteFree_snd (hq : FiniteFree q) : FiniteFree (pullback.snd q g) := by
  let := hq.1
  have : IsIso (comparison q g (unit Y)) := lineComparison q g hq ⟨_, unitIsLineBundle Y⟩
  exact ⟨inferInstance, finiteFree_transport
    (asIso (comparison q g (unit Y)) ≪≫
      (push (pullback.snd q g)).mapIso (pullbackUnitIso (pullback.fst q g)))
    (finiteFree_pullback g hq.2)⟩

theorem pushComparisons (hq : FiniteFree q) (L : LineBundle Y) :
    FiniteFree (pullback.snd q g) ∧ PushComparison q g (unit Y) ∧ PushComparison q g L.val := by
  have : IsIso (comparison q g (unit Y)) := lineComparison q g hq ⟨_,unitIsLineBundle Y⟩
  have := lineComparison q g hq L
  exact ⟨finiteFree_snd q g hq, comparison_of_isIso q g _, comparison_of_isIso q g _⟩

def unitAlongIso (i : Y ⟶ X) [IsIso i] : unit X ≅ (push i).obj (unit Y) := by
  let f := (Scheme.Modules.restrictAdjunction i).unit.app (unit X)
  have : IsIso f := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    have e : i ''ᵁ (i ⁻¹ᵁ U) = U := by
      apply SetLike.coe_injective
      exact Set.image_preimage_eq _ i.homeomorph.surjective
    change IsIso ((unit X).presheaf.map (homOfLE (i.image_preimage_le U)).op)
    rw [Subsingleton.elim (homOfLE (i.image_preimage_le U)) (eqToHom e)]
    infer_instance
  exact asIso f ≪≫ (push i).mapIso (Scheme.Modules.restrictUnitIso i)

theorem finiteFree_fst (hq : FiniteFree q) : FiniteFree (pullback.fst g q) := by
  let := hq.1
  let i := (pullbackSymmetry g q).hom
  have e : i ≫ pullback.snd q g = pullback.fst g q := by simp [i]
  exact ⟨inferInstance, finiteFree_transport
    ((push (pullback.snd q g)).mapIso (unitAlongIso i) ≪≫
    (Scheme.Modules.pushforwardComp i (pullback.snd q g)).app _ ≪≫
    (Scheme.Modules.pushforwardCongr e).app _) (finiteFree_snd q g hq).2⟩

theorem scalar_finiteFree (k K : Type u) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] : FiniteFree (scalars k K) := by
  let A := CommRingCat.of k
  let B := CommRingCat.of K
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap k K)
  obtain ⟨_,p,_⟩ := SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas.{u}
  let I := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)
  let e : (push (scalars k K)).obj (unit (Spec B)) ≅ tilde I := (p φ).app (ModuleCat.of B B)
  let t : K ≃ₗ[k] I := { AddEquiv.refl K with
    map_smul' := fun r x => Algebra.smul_def r x }
  have hf : Module.Finite k I := Module.Finite.equiv t
  have hp : Module.Projective k I := Module.Projective.of_equiv' t
  exact ⟨(IsFinite.SpecMap_iff φ).mpr
    (show (algebraMap k K).Finite from RingHom.finite_algebraMap.mpr inferInstance),
    finiteFree_transport e.symm ((QCoh.finiteFree A I).mpr ⟨hf,hp⟩)⟩

theorem extension_finiteFree (k K : Type u) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] (p : X ⟶ Spec (CommRingCat.of k)) :
    FiniteFree (pullback.fst p (scalars k K)) :=
  finiteFree_fst _ p (scalar_finiteFree k K)
end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private CoverLinearEquiv CoverLinearEquiv.mk gluedHom gluedValue_restrict gluedValue isIso_gluedHom from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
open private isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullback_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private affine_pullback_sections from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open SchemeFoundations.LineBundles (pullbackSection)
variable {X T : Scheme.{u}} {A B : X.Modules} {U V W : X.Opens}

abbrev resTo (A : X.Modules) (h : V ≤ U) (s : Γ(A,U)) : Γ(A,V) :=
  A.presheaf.map (homOfLE h).op s

theorem res_trans (i : V ≤ U) (j : W ≤ V) (s : Γ(A,U)) :
    resTo A j (resTo A i s) = resTo A (j.trans i) s :=
  (A.val.map_comp_apply (homOfLE i).op (homOfLE j).op s).symm

theorem res_id (s : Γ(A,U)) : resTo A le_rfl s = s :=
  ConcreteCategory.congr_hom (A.presheaf.map_id (op U)) s

theorem res_hom (f : A ⟶ B) (i : V ≤ U) (s : Γ(A,U)) :
    resTo B i (f.app U s) = f.app V (resTo A i s) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE i).op s).symm

def GeneratesOn (A : X.Modules) {U : X.Opens} (a : Γ(A,U)) :=
  ∀ V : X.Opens, ∀ i : V ≤ U, Function.Bijective (fun r : Γ(X,V) => r • resTo A i a)

theorem GeneratesOn.restrict {a : Γ(A,U)} (h : GeneratesOn A a) (i : V ≤ U) :
    GeneratesOn A (resTo A i a) := by
  intro W j
  rw [res_trans]
  exact h W _

def spanIso {a : Γ(A,U)} (ha : GeneratesOn A a) (i : V ≤ U) :
    Γ(X,V) ≃ₗ[Γ(X,V)] Γ(A,V) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X,V) Γ(A,V) (resTo A i a)) (ha V i)

structure Paired (A B : X.Modules) where
  dom : X → X.Opens
  mem : ∀ x, x ∈ dom x
  a : ∀ x, Γ(A, dom x)
  b : ∀ x, Γ(B, dom x)
  ha : ∀ x, GeneratesOn A (a x)
  hb : ∀ x, GeneratesOn B (b x)
  agree : ∀ (x y : X) (z : X), z ∈ dom x → z ∈ dom y →
    ∃ (D : X.Opens) (_ : z ∈ D) (i : D ≤ dom x) (j : D ≤ dom y) (r : Γ(X,D)),
      resTo A j (a y) = r • resTo A i (a x) ∧ resTo B j (b y) = r • resTo B i (b x)

namespace Paired
variable (p : Paired A B)

def coord (x : X) (V : X.Opens) (i : V ≤ p.dom x) :
    Γ(A,V) ≃ₗ[Γ(X,V)] Γ(B,V) :=
  (spanIso (p.ha x) i).symm.trans (spanIso (p.hb x) i)

theorem coord_apply (x : X) (i : V ≤ p.dom x) (r : Γ(X,V)) :
    p.coord x V i (r • resTo A i (p.a x)) = r • resTo B i (p.b x) :=
  congrArg (spanIso (p.hb x) i) ((spanIso (p.ha x) i).symm_apply_apply r)

theorem natural (x : X) (i : V ≤ p.dom x) (j : W ≤ V) (s : Γ(A,V)) :
    resTo B j (p.coord x V i s) = p.coord x W (j.trans i) (resTo A j s) := by
  obtain ⟨r,rfl⟩ := (p.ha x V i).surjective s
  rw [coord_apply]
  unfold resTo
  rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul]
  exact (congrArg (_ • ·) (res_trans i j (p.b x))).trans ((p.coord_apply x (j.trans i) _).symm.trans (congrArg (p.coord x W _) (congrArg (_ • ·) (res_trans i j (p.a x)).symm)))

theorem agreeAt (x y : X) (i : V ≤ p.dom x) (j : V ≤ p.dom y) (s : Γ(A,V)) :
    p.coord x V i s = p.coord y V j s := by
  apply B.isSheaf.section_ext
  intro z hz
  obtain ⟨D,hD,k,l,r,ea,eb⟩ := p.agree x y z (i hz) (j hz)
  let h : V ⊓ D ≤ V := inf_le_left
  let h' : V ⊓ D ≤ D := inf_le_right
  refine ⟨_,h,⟨hz,hD⟩,?_⟩
  change resTo B h _ = resTo B h _
  rw [natural, natural]
  have eq {F : X.Modules} (a : Γ(F,p.dom x)) (b : Γ(F,p.dom y))
      (e : resTo F l b = r • resTo F k a) :
      resTo F (h.trans j) b = X.presheaf.map (homOfLE h').op r • resTo F (h.trans i) a := by
    rw [← res_trans l h', e]
    exact (F.map_smul _ _ _).trans (congrArg (_ • ·) (res_trans k h' a))
  obtain ⟨t,ht⟩ := (p.ha y _ (h.trans j)).surjective (resTo A h s)
  rw [← ht, p.coord_apply y, eq _ _ ea, eq _ _ eb, map_smul, coord_apply]

def data : CoverLinearEquiv A B :=
  CoverLinearEquiv.mk p.dom p.mem p.coord (fun x {_ _} i h s => p.natural x h (leOfHom i) s)
    (fun x y _ i j s => p.agreeAt x y i j s)

def iso : A ≅ B :=
  letI := isIso_gluedHom p.data
  asIso (gluedHom p.data)

theorem iso_apply (x : X) (i : V ≤ p.dom x) (s : Γ(A,V)) :
    p.iso.hom.app V s = p.coord x V i s := by
  have eq := gluedValue_restrict p.data (𝟙 V) x i s
  change resTo B le_rfl (gluedValue p.data V s) = p.coord x V i (resTo A le_rfl s) at eq
  rw [res_id, res_id] at eq
  exact eq

theorem iso_frame (x : X) : p.iso.hom.app (p.dom x) (p.a x) = p.b x := by
  have h := p.coord_apply x le_rfl 1
  rw [res_id,res_id,one_smul,one_smul] at h
  exact (p.iso_apply x le_rfl _).trans h
end Paired

theorem det_semilinear {R S D E : Type u} [CommRing R] [CommRing S]
    [AddCommGroup D] [AddCommGroup E] [Module R D] [Module S E]
    {n : ℕ} (φ : R →+* S) (F : D →ₛₗ[φ] E)
    (b : Module.Basis (Fin n) R D) (c : Module.Basis (Fin n) S E)
    (h : ∀ i, F (b i) = c i) (v : Fin n → D) :
    c.det (fun i => F (v i)) = φ (b.det v) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  change c.repr (F (v j)) i = φ (b.repr (v j) i)
  have e : F (v j) = ∑ k, φ (b.repr (v j) k) • c k := by
    conv => lhs; rw [← b.sum_repr (v j)]
    simp only [map_sum, map_smulₛₗ, h]
  rw [e]
  exact congrFun (c.repr_sum_self (fun k => φ (b.repr (v j) k))) i

end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullback_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private affine_pullback_sections from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open SchemeFoundations.LineBundles (pullbackSection)
variable {X T : Scheme.{u}} {A B : X.Modules} {U V W : X.Opens}
variable {D : T.Opens} (g : T ⟶ X)

def onChart (A : X.Modules) (h : D ≤ g ⁻¹ᵁ U) :
    Γ(A,U) →ₛₗ[(g.appLE U D h).hom] Γ((Scheme.Modules.pullback g).obj A,D) where
  toFun s := resTo _ h (pullbackSection g (M := A) (U := U) s)
  map_add' s t := by unfold pullbackSection resTo; rw [map_add, map_add]
  map_smul' r s := by
    unfold pullbackSection resTo
    rw [Scheme.Modules.Hom.app_smul]
    exact Scheme.Modules.map_smul _ _ (g.app U r) _

theorem onChart_generates (h : D ≤ g ⁻¹ᵁ U) {s : Γ(A,U)} (hs : GeneratesOn A s) :
    GeneratesOn ((Scheme.Modules.pullback g).obj A) (onChart g A h s) := by
  have a := pullback_frame (M := A) (U := U) g s ((isIso_sectionMap_iff _).mpr hs)
  exact GeneratesOn.restrict ((isIso_sectionMap_iff _).mp a) h

theorem onChart_basis (hA : A.IsQuasicoherent) (a : IsAffineOpen U)
    (d : IsAffineOpen D) (h : D ≤ g ⁻¹ᵁ U) {n : ℕ} (b : Frame A U n) :
    ∃ c : Frame ((Scheme.Modules.pullback g).obj A) D n, ∀ i, onChart g A h (b i) = c i := by
  let := (g.appLE U D h).hom.toAlgebra
  obtain ⟨e,he⟩ := affine_pullback_sections g A hA d a h
  refine ⟨(b.baseChange Γ(T,D)).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact (he _).symm

theorem onChart_res {E : T.Opens} (i : V ≤ U) (j : E ≤ D)
    (h : D ≤ g ⁻¹ᵁ U) (k : E ≤ g ⁻¹ᵁ V) (s : Γ(A,U)) :
    resTo _ j (onChart g A h s) = onChart g A k (resTo A i s) := by
  let f := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app A
  have e := res_hom f i s
  change resTo _ (g.preimage_mono i) (pullbackSection g (M := A) (U := U) s) =
    pullbackSection g (M := A) (U := V) (resTo A i s) at e
  change resTo _ j (resTo _ h _) = resTo _ k (pullbackSection g (M := A) (U := V) _)
  rw [← e, res_trans, res_trans]

theorem res_basis (hA : A.IsQuasicoherent) (a : IsAffineOpen U)
    (d : IsAffineOpen V) (i : V ≤ U) {n : ℕ} (b : Frame A U n) :
    ∃ c : Frame A V n, ∀ j, resTo A i (b j) = c j := by
  let := (X.presheaf.map (homOfLE i).op).hom.toAlgebra
  obtain ⟨e,he⟩ := SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
    X A hA U V a d i
  refine ⟨(b.baseChange Γ(X,V)).map e, fun j => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, he, one_smul]

def isoAt (e : A ≅ B) (U : X.Opens) : Γ(A,U) ≃ₗ[Γ(X,U)] Γ(B,U) where
  toFun := e.hom.app U
  invFun := e.inv.app U
  left_inv s := congr($(e.hom_inv_id).app U s)
  right_inv s := congr($(e.inv_hom_id).app U s)
  map_add' := map_add _
  map_smul' := e.hom.app_smul

variable {P : T.Modules} (e : (Scheme.Modules.pullback g).obj A ≅ P)

def chartMap (h : D ≤ g ⁻¹ᵁ U) : Γ(A,U) →ₛₗ[(g.appLE U D h).hom] Γ(P,D) :=
  (isoAt e D).toLinearMap.comp (onChart g A h)

theorem chart_basis (hA : A.IsQuasicoherent) (a : IsAffineOpen U)
    (d : IsAffineOpen D) (h : D ≤ g ⁻¹ᵁ U) {n : ℕ} (b : Frame A U n) :
    ∃ c : Frame P D n, ∀ i, chartMap g e h (b i) = c i := by
  obtain ⟨c,hc⟩ := onChart_basis g hA a d h b
  exact ⟨c.map (isoAt e D), fun i => congrArg (isoAt e D) (hc i)⟩

theorem chart_res {E : T.Opens} (i : V ≤ U) (j : E ≤ D)
    (h : D ≤ g ⁻¹ᵁ U) (k : E ≤ g ⁻¹ᵁ V) (s : Γ(A,U)) :
    resTo P j (chartMap g e h s) = chartMap g e k (resTo A i s) :=
  (res_hom e.hom j _).trans (congrArg (e.hom.app E) (onChart_res g i j h k s))

end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private pullbackUnitIso_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso unitIsLineBundle pullbackIsLineBundle)
variable {X Y T : Scheme.{u}} (q : Y ⟶ X) (g : T ⟶ X) (hq : FiniteFree q) (L : LineBundle Y)
    {U : X.Opens} {D : T.Opens}

def along (f : T ⟶ Y) (L : LineBundle Y) : LineBundle T :=
  ⟨_,pullbackIsLineBundle f _ L.property⟩

def sourceIso (hq : FiniteFree q) : (Scheme.Modules.pullback g).obj ((push q).obj (unit Y)) ≅
    (push (pullback.snd q g)).obj (unit (pullback q g)) :=
  letI := lineComparison q g hq ⟨_,unitIsLineBundle Y⟩
  asIso (comparison q g (unit Y)) ≪≫
    (push (pullback.snd q g)).mapIso (pullbackUnitIso (pullback.fst q g))

def targetIso (hq : FiniteFree q) (L : LineBundle Y) :
    (Scheme.Modules.pullback g).obj ((push q).obj L.val) ≅
    (push (pullback.snd q g)).obj (along (pullback.fst q g) L).val :=
  letI := lineComparison q g hq L
  asIso (comparison q g L.val)

theorem source_chart (h : D ≤ g ⁻¹ᵁ U) (x : Γ((push q).obj (unit Y),U)) :
    chartMap g (sourceIso q g hq) h x =
      (pullback.fst q g).appLE _ _ (square_le q g h) (show Γ(Y,q ⁻¹ᵁ U) from x) := by
  let f := pullback.fst q g
  let V := q ⁻¹ᵁ U
  let k := square_le q g h
  refine (congrArg ((pullbackUnitIso f).hom.app (pullback.snd q g ⁻¹ᵁ D))
    (comparison_section q g (unit Y) h x)).trans ?_
  exact (res_hom (pullbackUnitIso f).hom k _).symm.trans
    (congrArg (resTo (unit (pullback q g)) k) (pullbackUnitIso_section f V x))

theorem multiply_chart (h : D ≤ g ⁻¹ᵁ U) (s : Γ(L.val,⊤)) (x : Γ((push q).obj (unit Y),U)) :
    chartMap g (targetIso q g hq L) h (multiply q L s U x) =
      multiply (pullback.snd q g) (along (pullback.fst q g) L)
        (pullbackSection (pullback.fst q g) (M := L.val) (U := ⊤) s) D
        (chartMap g (sourceIso q g hq) h x) := by
  refine (comparison_section q g L.val h (multiply q L s U x)).trans ?_
  let f := pullback.fst q g
  let k := square_le q g h
  let i : q ⁻¹ᵁ U ≤ ⊤ := le_top
  let j : pullback.snd q g ⁻¹ᵁ D ≤ f ⁻¹ᵁ ⊤ := le_top
  change onChart f L.val k ((show Γ(Y,q ⁻¹ᵁ U) from x) • resTo L.val i s) =
    (show Γ(pullback q g,pullback.snd q g ⁻¹ᵁ D) from chartMap g (sourceIso q g hq) h x) •
    onChart f L.val j s
  rw [map_smulₛₗ, source_chart, ← onChart_res f i le_rfl j k, res_id]

theorem determinant_chart (h : D ≤ g ⁻¹ᵁ U) (s : Γ(L.val,⊤)) {n : ℕ}
    (b : Frame ((push q).obj (unit Y)) U n) (c : Frame ((push q).obj L.val) U n)
    (b' : Frame ((push (pullback.snd q g)).obj (unit (pullback q g))) D n)
    (c' : Frame ((push (pullback.snd q g)).obj (along (pullback.fst q g) L).val) D n)
    (hb : ∀ i, chartMap g (sourceIso q g hq) h (b i) = b' i)
    (hc : ∀ i, chartMap g (targetIso q g hq L) h (c i) = c' i) :
    c'.det (fun i => multiply (pullback.snd q g) (along (pullback.fst q g) L)
      (pullbackSection (pullback.fst q g) (M := L.val) (U := ⊤) s) D (b' i)) =
      (g.appLE U D h).hom (c.det (fun i => multiply q L s U (b i))) := by
  rw [← det_semilinear _ (chartMap g (targetIso q g hq L) h) c c' hc]
  simp only [multiply_chart, hb]

end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private tensorSection_smul tensor_frame isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (restrictSection_tensorSection sectionsAsMaps)
variable {X Y : Scheme.{u}} {U V : X.Opens} {A B : X.Modules}

theorem local_generator (M : LineBundle X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a : Γ(M.val,U)), GeneratesOn M.val a := by
  obtain ⟨U,hx,⟨e⟩⟩ := M.property x
  obtain ⟨s,hs⟩ := (sectionsAsMaps X M.val U).surjective e.inv
  exact ⟨U,hx,s,(isIso_sectionMap_iff _).mp (by change IsIso (sectionMap (M := M.val) (U := U) s); rw [hs]; infer_instance)⟩

theorem tensor_scale (a : Γ(A,U)) (b : Γ(B,U)) (r : Γ(X,U)) :
    tensorSection A B U (r • a) b = r • tensorSection A B U a b := by
  simpa only [one_smul,mul_one] using tensorSection_smul (M := A) (N := B) U r 1 a b
theorem tensorRes (i : V ⟶ U) (a : Γ(A,U)) (b : Γ(B,U)) :
    restrictSection (M := tensor A B) i (tensorSection A B U a b) =
      tensorSection A B V (restrictSection (M := A) i a) (restrictSection (M := B) i b) :=
  restrictSection_tensorSection (M := A) (N := B) i a b


theorem tensor_bij {a : Γ(A,U)} {b : Γ(B,U)} (ha : GeneratesOn A a) (hb : GeneratesOn B b) :
    Function.Bijective (fun x => tensorSection A B U x b) := by
  have ht : GeneratesOn (tensor A B) (tensorSection A B U a b) :=
    (isIso_sectionMap_iff _).mp (tensor_frame ((isIso_sectionMap_iff _).mpr ha)
      ((isIso_sectionMap_iff _).mpr hb))
  have sa := ha U le_rfl
  have st := ht U le_rfl
  rw [res_id] at sa st
  apply (Function.Bijective.of_comp_iff _ sa).mp
  exact (show (fun x => tensorSection A B U x b) ∘ (fun r : Γ(X,U) => r • a) =
    (fun r : Γ(X,U) => r • tensorSection A B U a b) from funext (tensor_scale a b)) ▸ st

variable {q : Y ⟶ X} {L : LineBundle Y} (N : Norm q L) {n : ℕ}

abbrev Src (q : Y ⟶ X) := (push q).obj (unit Y)
abbrev Tgt (q : Y ⟶ X) (L : LineBundle Y) := (push q).obj L.val

def Matches (h : IsAffineOpen U) (b : Frame (Src q) U n) (c : Frame (Tgt q L) U n)
    (a : Γ(N.line.val,U)) : Prop :=
  N.contract.hom.app U (tensorSection _ _ U a (N.source.wedge U h n b)) =
    N.target.wedge U h n c

theorem matches_res (h : IsAffineOpen U) (k : IsAffineOpen V) (i : V ≤ U)
    {b : Frame (Src q) U n} {c : Frame (Tgt q L) U n}
    {a : Γ(N.line.val,U)} (ha : Matches N h b c a)
    (b' : Frame (Src q) V n) (c' : Frame (Tgt q L) V n)
    (hb : ∀ j, resTo _ i (b j) = b' j) (hc : ∀ j, resTo _ i (c j) = c' j) :
    Matches N k b' c' (resTo _ i a) := by
  unfold Matches at *
  have e := congrArg (resTo N.target.line.val i) ha
  rw [res_hom] at e
  unfold resTo at e
  change N.contract.hom.app V (restrictSection (homOfLE i) _) = restrictSection (homOfLE i) _ at e
  rw [tensorRes, N.source.restrict _ _ _ h k n b b' hb,
    N.target.restrict _ _ _ h k n c c' hc] at e
  exact e

theorem contract_bij (h : IsAffineOpen U) (b : Frame (Src q) U n)
    {a : Γ(N.line.val,U)} (ha : GeneratesOn N.line.val a) :
    Function.Bijective (fun t => N.contract.hom.app U
      (tensorSection N.line.val _ U t (N.source.wedge U h n b))) :=
  (isoAt N.contract U).bijective.comp (tensor_bij ha
    ((isIso_sectionMap_iff _).mp (N.source.generates U h n b)))

theorem matched_generator (h : IsAffineOpen U) (b : Frame (Src q) U n)
    (c : Frame (Tgt q L) U n) {a : Γ(N.line.val,U)} (ha : GeneratesOn N.line.val a) :
    ∃ s, GeneratesOn N.line.val s ∧ Matches N h b c s := by
  obtain ⟨s,hs⟩ := (contract_bij N h b ha).surjective (N.target.wedge U h n c)
  change Matches N h b c s at hs
  refine ⟨s,?_,hs⟩
  intro V i
  have H : GeneratesOn N.source.line.val (N.source.wedge U h n b) :=
    (isIso_sectionMap_iff _).mp (N.source.generates _ _ _ _)
  have K : GeneratesOn N.target.line.val (N.target.wedge U h n c) :=
    (isIso_sectionMap_iff _).mp (N.target.generates _ _ _ _)
  let f := fun x => N.contract.hom.app V (tensorSection N.line.val _ V x
    (resTo _ i (N.source.wedge U h n b)))
  have hf : Function.Bijective f :=
    (isoAt N.contract V).bijective.comp (tensor_bij (ha.restrict i) (H.restrict i))
  apply (Function.Bijective.of_comp_iff' hf _).mp
  have e : f ∘ (fun r : Γ(X,V) => r • resTo _ i s) =
      fun r : Γ(X,V) => r • resTo _ i (N.target.wedge U h n c) := by
    funext r
    unfold Matches at hs
    simp only [f,Function.comp_apply,tensor_scale,Scheme.Modules.Hom.app_smul,← hs,res_hom]
    exact congrArg (fun y => r • N.contract.hom.app V y)
      (restrictSection_tensorSection (M := N.line.val) (N := N.source.line.val)
        (homOfLE i) s (N.source.wedge U h n b)).symm
  rw [e]
  exact K V i

theorem matches_ratio (h : IsAffineOpen U) {b b' : Frame (Src q) U n}
    {c c' : Frame (Tgt q L) U n} {a a' : Γ(N.line.val,U)} (ha : GeneratesOn N.line.val a)
    (f : Matches N h b c a) (f' : Matches N h b' c' a') :
    a' = (b'.det b * c.det c') • a := by
  apply (contract_bij N h b ha).injective
  unfold Matches at *
  dsimp only
  rw [tensor_scale, Scheme.Modules.Hom.app_smul, f, N.source.change U h n b' b]
  have t := tensorSection_smul (M := N.line.val) (N := N.source.line.val)
    U 1 (b'.det b) a' (N.source.wedge U h n b')
  simp only [one_smul,one_mul] at t
  refine (congrArg (N.contract.hom.app U) t).trans ?_
  change N.contract.hom.app U (_ • tensorSection _ _ U a' (N.source.wedge U h n b')) = _
  rw [Scheme.Modules.Hom.app_smul, f', N.target.change U h n c c', smul_smul]

theorem matches_section (h : IsAffineOpen U) {b : Frame (Src q) U n}
    {c : Frame (Tgt q L) U n} {a : Γ(N.line.val,U)} (ha : GeneratesOn N.line.val a)
    (f : Matches N h b c a) (s : Γ(L.val,⊤)) :
    resTo _ le_top (N.normSection s) = c.det (fun i => multiply q L s U (b i)) • a := by
  apply (contract_bij N h b ha).injective
  unfold Matches at f
  dsimp only
  rw [tensor_scale, Scheme.Modules.Hom.app_smul, f]
  exact N.determinant s U h n b c
end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open SchemeFoundations.FiniteLocallyFreeDualTensor (finiteLocallyFree_isQuasicoherent)
open SchemeFoundations.LineBundles (pullbackSection)
variable {X Y T : Scheme.{u}} {q : Y ⟶ X} {L : LineBundle Y} {g : T ⟶ X}
    {U : X.Opens} {D : T.Opens}

theorem srcQC (hq : FiniteFree q) : (Src q).IsQuasicoherent :=
  finiteLocallyFree_isQuasicoherent _ hq.2

theorem tgtQC (hq : FiniteFree q) (L : LineBundle Y) : (Tgt q L).IsQuasicoherent := by
  apply finiteLocallyFree_isQuasicoherent
  intro x
  obtain ⟨U,hx,_,n,_,e,_⟩ := sameRank q hq L x
  exact ⟨U,hx,n,e⟩

abbrev Changed (q : Y ⟶ X) (L : LineBundle Y) (g : T ⟶ X) :=
  Norm (pullback.snd q g) (along (pullback.fst q g) L)

structure Chart (hq : FiniteFree q) (N : Norm q L) (P : Changed q L g) where
  base : X.Opens
  dom : T.Opens
  aff : IsAffineOpen base
  aff' : IsAffineOpen dom
  le : dom ≤ g ⁻¹ᵁ base
  n : ℕ
  b : Frame (Src q) base n
  c : Frame (Tgt q L) base n
  b' : Frame (Src (pullback.snd q g)) dom n
  c' : Frame (Tgt (pullback.snd q g) (along (pullback.fst q g) L)) dom n
  hb : ∀ i, chartMap g (sourceIso q g hq) le (b i) = b' i
  hc : ∀ i, chartMap g (targetIso q g hq L) le (c i) = c' i
  a : Γ(N.line.val,base)
  a' : Γ(P.line.val,dom)
  ha : GeneratesOn N.line.val a
  ha' : GeneratesOn P.line.val a'
  m : Matches N aff b c a
  m' : Matches P aff' b' c' a'

theorem chart_exists (hq : FiniteFree q) (N : Norm q L) (P : Changed q L g) (z : T) :
    ∃ w : Chart hq N P, z ∈ w.dom := by
  obtain ⟨V,hv,hV,n,_,_,⟨b⟩,⟨c⟩⟩ := N.rank (g z)
  obtain ⟨E,he,s,hs⟩ := local_generator N.line (g z)
  obtain ⟨F,hf,t,ht⟩ := local_generator P.line z
  have hz : g z ∈ V ⊓ E := ⟨hv,he⟩
  obtain ⟨U,a,hu,i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hz
  have hz' : z ∈ g ⁻¹ᵁ U ⊓ F := ⟨hu,hf⟩
  obtain ⟨D,d,hd,j⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hz'
  let h : D ≤ g ⁻¹ᵁ U := j.trans inf_le_left
  obtain ⟨u,_⟩ := res_basis (srcQC hq) hV a (i.trans inf_le_left) b
  obtain ⟨v,_⟩ := res_basis (tgtQC hq L) hV a (i.trans inf_le_left) c
  obtain ⟨u',f⟩ := chart_basis g (sourceIso q g hq) (srcQC hq) a d h u
  obtain ⟨v',f'⟩ := chart_basis g (targetIso q g hq L) (tgtQC hq L) a d h v
  obtain ⟨r,hr,m⟩ := matched_generator N a u v (hs.restrict (i.trans inf_le_right))
  obtain ⟨r',hr',m'⟩ := matched_generator P d u' v' (ht.restrict (j.trans inf_le_right))
  exact ⟨⟨U,D,a,d,h,n,u,v,u',v',f,f',r,r',hr,hr',m,m'⟩,hd⟩

namespace Chart
variable {hq : FiniteFree q} {N : Norm q L} {P : Changed q L g} (w : Chart hq N P)

def left := onChart g N.line.val w.le w.a

theorem shrink (a : IsAffineOpen U) (d : IsAffineOpen D) (h : D ≤ g ⁻¹ᵁ U)
    (i : U ≤ w.base) (j : D ≤ w.dom) :
    ∃ v : Chart hq N P, v.base = U ∧ v.dom = D ∧
      HEq v.left (resTo _ j w.left) ∧ HEq v.a' (resTo _ j w.a') := by
  obtain ⟨u,hu⟩ := res_basis (srcQC hq) w.aff a i w.b
  obtain ⟨v,hv⟩ := res_basis (tgtQC hq L) w.aff a i w.c
  obtain ⟨u',f⟩ := chart_basis g (sourceIso q g hq) (srcQC hq) a d h u
  obtain ⟨v',f'⟩ := chart_basis g (targetIso q g hq L) (tgtQC hq L) a d h v
  have m := matches_res N w.aff a i w.m u v hu hv
  have m' := matches_res P w.aff' d j w.m' u' v'
    (fun l => by rw [← w.hb, chart_res g _ i j w.le h, hu, f])
    (fun l => by rw [← w.hc, chart_res g _ i j w.le h, hv, f'])
  exact ⟨⟨U,D,a,d,h,w.n,u,v,u',v',f,f',_,_,w.ha.restrict i,w.ha'.restrict j,m,m'⟩,
    rfl,rfl,heq_of_eq (onChart_res g i j w.le h w.a).symm,HEq.rfl⟩

theorem ratio (v : Chart hq N P) [Nonempty U]
    (h₁ : w.base = U) (h₂ : w.dom = D) (h₃ : v.base = U) (h₄ : v.dom = D)
    (x y : Γ((Scheme.Modules.pullback g).obj N.line.val,D)) (x' y' : Γ(P.line.val,D))
    (hx : HEq w.left x) (hy : HEq v.left y) (hx' : HEq w.a' x') (hy' : HEq v.a' y') :
    ∃ r : Γ(T,D), y = r • x ∧ y' = r • x' := by
  rcases w with ⟨W,E,a,d,h,n,b,c,b',c',hb,hc,s,t,hs,ht,f,l⟩
  rcases v with ⟨V,F,a₁,d₁,h₁',m,u,v,u',v',hu,hv,r,p,hr,hp,k,o⟩
  dsimp only [left] at h₁ h₂ h₃ h₄ hx hy hx' hy'
  subst W E V F
  have nm : n = m := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis u)
  subst m
  rw [← eq_of_heq hx, ← eq_of_heq hy, ← eq_of_heq hx', ← eq_of_heq hy']
  refine ⟨(g.appLE U D h).hom (u.det b * c.det v), ?_, ?_⟩
  · exact (congrArg (onChart g N.line.val h) (matches_ratio N a hs f k)).trans (map_smulₛₗ _ _ _)
  · have e₁ := det_semilinear _ (chartMap g (sourceIso q g hq) h) u u' hu b
    have e₂ := det_semilinear _ (chartMap g (targetIso q g hq L) h) c c' hc v
    simp only [hb] at e₁
    simp only [hv] at e₂
    rw [map_mul, ← e₁, ← e₂]
    exact matches_ratio P d ht l o

def pair (C : T → Chart hq N P) (mem : ∀ z, z ∈ (C z).dom) :
    Paired ((Scheme.Modules.pullback g).obj N.line.val) P.line.val where
  dom x := (C x).dom
  mem := mem
  a x := (C x).left
  b x := (C x).a'
  ha x := onChart_generates g (C x).le (C x).ha
  hb x := (C x).ha'
  agree x y z hx hy := by
    have hz : g z ∈ (C x).base ⊓ (C y).base := ⟨(C x).le hx,(C y).le hy⟩
    obtain ⟨U,a,hu,i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hz
    have hz' : z ∈ ((C x).dom ⊓ (C y).dom) ⊓ g ⁻¹ᵁ U := ⟨⟨hx,hy⟩,hu⟩
    obtain ⟨D,d,hd,j⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hz'
    let h : D ≤ g ⁻¹ᵁ U := j.trans inf_le_right
    let l : D ≤ (C x).dom := j.trans (inf_le_left.trans inf_le_left)
    let k : D ≤ (C y).dom := j.trans (inf_le_left.trans inf_le_right)
    obtain ⟨w,hw,hw',u,v⟩ := (C x).shrink a d h (i.trans inf_le_left) l
    obtain ⟨w',he,he',u',v'⟩ := (C y).shrink a d h (i.trans inf_le_right) k
    let : Nonempty U := ⟨⟨g z,hu⟩⟩
    exact ⟨D,hd,l,k,ratio w w' hw hw' he he' _ _ _ _ u u' v v'⟩
end Chart

theorem pull_global (g : T ⟶ X) {A : X.Modules} (h : D ≤ g ⁻¹ᵁ U) (s : Γ(A,⊤)) :
    resTo ((Scheme.Modules.pullback g).obj A) (show D ≤ ⊤ from le_top)
      (pullbackSection g (M := A) (U := ⊤) s) =
      onChart g A h (resTo A le_top s) := by
  have e := onChart_res g (show U ≤ ⊤ from le_top) (show D ≤ g ⁻¹ᵁ ⊤ from le_top)
    le_rfl h (A := A) s
  unfold onChart at e
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at e
  rw [res_id] at e
  exact e

theorem norm_baseChange (hq : FiniteFree q) (N : Norm q L) (P : Changed q L g) :
    ∃ e : (Scheme.Modules.pullback g).obj N.line.val ≅ P.line.val,
      ∀ s, e.hom.app ⊤ (pullbackSection g (M := N.line.val) (U := ⊤) (N.normSection s)) =
        P.normSection (pullbackSection (pullback.fst q g) (M := L.val) (U := ⊤) s) := by
  choose C mem using chart_exists hq N P
  let p := Chart.pair C mem
  refine ⟨p.iso, fun s => ?_⟩
  apply P.line.val.isSheaf.section_ext
  intro z _
  let w := C z
  refine ⟨w.dom,le_top,mem z,?_⟩
  change resTo _ le_top (p.iso.hom.app ⊤ _) = resTo _ le_top (P.normSection _)
  rw [res_hom, pull_global g w.le, matches_section N w.aff w.ha w.m s, map_smulₛₗ,
    Scheme.Modules.Hom.app_smul, matches_section P w.aff' w.ha' w.m',
    determinant_chart q g hq L w.le s w.b w.c w.b' w.c' w.hb w.hc]
  exact congrArg (_ • ·) (p.iso_frame z)

theorem baseChange : Specs.GeoVolumeTwo.FiniteNorm.baseChange.{u} := by
  intro X Y T q hq L N g
  obtain ⟨hf,hu,hl⟩ := pushComparisons q g hq L
  obtain ⟨P⟩ := construction _ hf (along (pullback.fst q g) L)
  exact ⟨hf,hu,hl,(along (pullback.fst q g) L).property,P,norm_baseChange hq N P⟩

end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} {U V : X.Opens} {q : Y ⟶ X} {L : LineBundle Y} {n : ℕ}

abbrev upstairs (q : Y ⟶ X) (L : LineBundle Y) (U : X.Opens) :=
  Γ(L.val, q ⁻¹ᵁ U)

def localNorm (q : Y ⟶ X) (U : X.Opens) (a : Γ(Y,q ⁻¹ᵁ U)) : Γ(X,U) :=
  letI := (q.app U).hom.toAlgebra
  Algebra.norm Γ(X,U) a

def linGen {s : upstairs q L U} (hs : GeneratesOn L.val s) :
    Γ(Src q,U) ≃ₗ[Γ(X,U)] Γ(Tgt q L,U) :=
  LinearEquiv.ofBijective
    ({ toFun := fun r => (show Γ(Y,q ⁻¹ᵁ U) from r) • s
       map_add' := fun r t => add_smul (show Γ(Y,q ⁻¹ᵁ U) from r) (show Γ(Y,q ⁻¹ᵁ U) from t) s
       map_smul' := fun r t => mul_smul (q.app U r) (show Γ(Y,q ⁻¹ᵁ U) from t) s } : Γ(Src q,U) →ₗ[Γ(X,U)] Γ(Tgt q L,U))
    (by
      have e := hs _ le_rfl
      rw [res_id] at e
      exact e)

theorem linGen_res (i : V ≤ U) {s : upstairs q L U} (hs : GeneratesOn L.val s)
    (r : Γ(Src q,U)) :
    resTo (Tgt q L) i (linGen (q := q) (L := L) (U := U) hs r) =
      linGen (q := q) (L := L) (U := V) (hs.restrict (q.preimage_mono i)) (resTo (Src q) i r) :=
  L.val.map_smul (homOfLE (q.preimage_mono i)) (show Γ(Y,q ⁻¹ᵁ U) from r) s

def adapted (q : Y ⟶ X) (L : LineBundle Y) (U : X.Opens)
    (b : Frame (Src q) U n) {s : upstairs q L U} (hs : GeneratesOn L.val s) :
    Frame (Tgt q L) U n :=
  b.map (linGen (q := q) (L := L) (U := U) hs)

theorem adapted_ratio (b c : Frame (Src q) U n) {s t : upstairs q L U}
    (hs : GeneratesOn L.val s) (ht : GeneratesOn L.val t)
    (a : Γ(Y,q ⁻¹ᵁ U)) (e : t = a • s) :
    c.det b * (adapted q L U b hs).det (adapted q L U c ht) = localNorm q U a := by
  let := (q.app U).hom.toAlgebra
  let f := linGen (q := q) (L := L) (U := U) hs
  let g := linGen (q := q) (L := L) (U := U) ht
  have h : (b.map f).det (c.map g) = (b.map f).det (b.map g) * b.det c :=
    DFunLike.congr_fun (((b.map f).det.compLinearMap g.toLinearMap).eq_smul_basis_det b) (⇑c)
  have j := coefficient_of_generator (R := Γ(X,U)) (S := Γ(Y,q ⁻¹ᵁ U))
    (P := Γ(Tgt q L,U)) b f a
  have k : ⇑(b.map g) = fun i => f (a * (show Γ(Y,q ⁻¹ᵁ U) from b i)) := by
    funext i
    change (show Γ(Y,q ⁻¹ᵁ U) from b i) • t = (a * (show Γ(Y,q ⁻¹ᵁ U) from b i)) • s
    rw [e, mul_smul, smul_comm]
  change c.det b * (b.map f).det (c.map g) = Algebra.norm Γ(X,U) a
  have j' : (b.map f).det (b.map g) = Algebra.norm Γ(X,U) a := (congrArg (b.map f).det k).trans j
  rw [h, j', mul_left_comm, Module.Basis.det_mul_det, Module.Basis.det_self, mul_one]

/-- Triviality over inverse images of sufficiently small base opens. -/
def TrivialOverBase (q : Y ⟶ X) (L : LineBundle Y) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (s : upstairs q L U), GeneratesOn L.val s

structure NormRule (q : Y ⟶ X) (L : LineBundle Y) (A : X.Modules) where
  value : ∀ U, upstairs q L U → Γ(A,U)
  gen : ∀ U s, GeneratesOn L.val s → GeneratesOn A (value U s)
  res : ∀ U V (i : V ≤ U) s, resTo A i (value U s) =
    value V (resTo L.val (q.preimage_mono i) s)
  scale : ∀ U, IsAffineOpen U → ∀ (a : Γ(Y,q ⁻¹ᵁ U)) s,
    value U (a • s) = localNorm q U a • value U s

structure AdaptedChart (N : Norm q L) where
  dom : X.Opens
  aff : IsAffineOpen dom
  n : ℕ
  b : Frame (Src q) dom n
  s : upstairs q L dom
  hs : GeneratesOn L.val s
  a : Γ(N.line.val,dom)
  ha : GeneratesOn N.line.val a
  eq : Matches N aff b (adapted q L dom b hs) a

theorem adapted_exists (hq : FiniteFree q) (N : Norm q L) (x : X) :
    ∃ w : AdaptedChart N, x ∈ w.dom := by
  obtain ⟨V,hv,hV,n,_,_,⟨b⟩,_⟩ := N.rank x
  have ht : TrivialOverBase q L := by
    let : IsFinite q := hq.1
    exact FiniteLineTrivialization.trivialize q L
  obtain ⟨D,hd,s,hs⟩ := ht x
  obtain ⟨E,he,t,hg⟩ := local_generator N.line x
  have hx : x ∈ V ⊓ D ⊓ E := ⟨⟨hv,hd⟩,he⟩
  obtain ⟨U,a,hu,i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  obtain ⟨u,_⟩ := res_basis (srcQC hq) hV a (i.trans (inf_le_left.trans inf_le_left)) b
  have h := hs.restrict (q.preimage_mono (i.trans (inf_le_left.trans inf_le_right)))
  obtain ⟨r,hr,m⟩ := matched_generator N a u (adapted q L U u h) (hg.restrict (i.trans inf_le_right))
  exact ⟨⟨U,a,n,u,_,h,r,hr,m⟩,hu⟩

variable {N : Norm q L} {A : X.Modules}

theorem AdaptedChart.restrictMatch (w : AdaptedChart N) (hq : FiniteFree q)
    (a : IsAffineOpen U) (i : U ≤ w.dom) :
    ∃ b : Frame (Src q) U w.n, Matches N a b
      (adapted q L U b (w.hs.restrict (q.preimage_mono i))) (resTo _ i w.a) := by
  obtain ⟨b,hb⟩ := res_basis (srcQC hq) w.aff a i w.b
  refine ⟨b,matches_res N w.aff a i w.eq _ _ hb (fun j => ?_)⟩
  exact (linGen_res (q := q) (L := L) i w.hs (w.b j)).trans
    (congrArg (linGen (q := q) (L := L) (U := U) (w.hs.restrict (q.preimage_mono i))) (hb j))

theorem adapted_compare [Nonempty U] (a : IsAffineOpen U) {m : ℕ}
    (b : Frame (Src q) U n) (c : Frame (Src q) U m) {s t : upstairs q L U}
    (hs : GeneratesOn L.val s) (ht : GeneratesOn L.val t)
    {x y : Γ(N.line.val,U)} (hx : GeneratesOn N.line.val x)
    (f : Matches N a b (adapted q L U b hs) x)
    (k : Matches N a c (adapted q L U c ht) y) (r : Γ(Y,q ⁻¹ᵁ U)) (e : t = r • s) :
    y = localNorm q U r • x := by
  have nm : n = m := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c)
  subst m
  rw [matches_ratio N a hx f k, adapted_ratio b c hs ht r e]

def adaptedPair (hq : FiniteFree q) (H : NormRule q L A) (C : X → AdaptedChart N)
    (mem : ∀ x, x ∈ (C x).dom) : Paired N.line.val A where
  dom x := (C x).dom
  mem := mem
  a x := (C x).a
  b x := H.value _ (C x).s
  ha x := (C x).ha
  hb x := H.gen _ _ (C x).hs
  agree x y z hx hy := by
    have hz : z ∈ (C x).dom ⊓ (C y).dom := ⟨hx,hy⟩
    obtain ⟨U,a,hu,i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hz
    let l : U ≤ (C x).dom := i.trans inf_le_left
    let k : U ≤ (C y).dom := i.trans inf_le_right
    obtain ⟨b,f⟩ := (C x).restrictMatch hq a l
    obtain ⟨c,g⟩ := (C y).restrictMatch hq a k
    let : Nonempty U := ⟨⟨z,hu⟩⟩
    obtain ⟨r,hr⟩ := ((C x).hs _ (q.preimage_mono l)).surjective
      (resTo _ (q.preimage_mono k) (C y).s)
    refine ⟨U,hu,l,k,localNorm q U r,adapted_compare a b c _ _ ((C x).ha.restrict l) f g r hr.symm,?_⟩
    rw [H.res,H.res,← hr]
    exact H.scale U a r _

theorem AdaptedChart.coefficient (w : AdaptedChart N) (s : Γ(L.val,⊤))
    (r : Γ(Y,q ⁻¹ᵁ w.dom)) (hr : r • w.s = resTo L.val le_top s) :
    resTo _ le_top (N.normSection s) = localNorm q w.dom r • w.a := by
  rw [matches_section N w.aff w.ha w.eq]
  let := (q.app w.dom).hom.toAlgebra
  let f := linGen (q := q) (L := L) (U := w.dom) w.hs
  have h : (fun i => multiply q L s w.dom (w.b i)) =
      fun i => f (r * (show Γ(Y,q ⁻¹ᵁ w.dom) from w.b i)) := by
    funext i
    change (show Γ(Y,q ⁻¹ᵁ w.dom) from w.b i) • resTo L.val le_top s =
      (r * (show Γ(Y,q ⁻¹ᵁ w.dom) from w.b i)) • w.s
    rw [← hr,mul_smul,smul_comm]
  have j := coefficient_of_generator (R := Γ(X,w.dom)) (S := Γ(Y,q ⁻¹ᵁ w.dom))
    (P := Γ(Tgt q L,w.dom)) w.b f r
  exact congrArg (fun a : Γ(X,w.dom) => a • w.a) ((congrArg (w.b.map f).det h).trans j)

theorem normRule_iso (hq : FiniteFree q) (N : Norm q L)
    (H : NormRule q L A) :
    ∃ e : N.line.val ≅ A, ∀ s, e.hom.app ⊤ (N.normSection s) = H.value ⊤ s := by
  choose C mem using adapted_exists hq N
  let p := adaptedPair hq H C mem
  refine ⟨p.iso,fun s => ?_⟩
  apply A.isSheaf.section_ext
  intro z _
  let w := C z
  obtain ⟨r,hr⟩ := (w.hs _ le_rfl).surjective (resTo L.val le_top s)
  rw [res_id] at hr
  refine ⟨w.dom,le_top,mem z,?_⟩
  change resTo A le_top (p.iso.hom.app ⊤ _) = resTo A le_top (H.value ⊤ s)
  rw [res_hom,w.coefficient s r hr,Scheme.Modules.Hom.app_smul,H.res]
  change _ = H.value w.dom (resTo L.val le_top s)
  rw [← hr,H.scale _ w.aff]
  exact congrArg (_ • ·) (p.iso_frame z)
end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open private tensorSection_smul tensor_frame isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (restrictSection_tensorSection sectionsAsMaps)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
variable {X Y : Scheme.{u}} {U V : X.Opens} {q : Y ⟶ X} {L : LineBundle Y} {n : ℕ}
    {A B : X.Modules}

structure Rule (q : Y ⟶ X) (L : LineBundle Y) (A : X.Modules) where
  value : ∀ U, upstairs q L U → Γ(A,U)
  weight : ∀ U, Γ(Y,q ⁻¹ᵁ U) → Γ(X,U)
  gen : ∀ U s, GeneratesOn L.val s → GeneratesOn A (value U s)
  res : ∀ U V (i : V ≤ U) s, resTo A i (value U s) =
    value V (resTo L.val (q.preimage_mono i) s)
  scale : ∀ U (a : Γ(Y,q ⁻¹ᵁ U)) s, value U (a • s) = weight U a • value U s

def Rule.toNorm (H : Rule q L A)
    (h : ∀ U, IsAffineOpen U → ∀ a, H.weight U a = localNorm q U a) : NormRule q L A where
  value := H.value
  gen := H.gen
  res := H.res
  scale U a r s := (H.scale U r s).trans (congrArg (· • _) (h U a r))

def Rule.one (q : Y ⟶ X) (L : LineBundle Y) : Rule q L (unit X) where
  value U _ := (1 : Γ(X,U))
  weight _ _ := 1
  gen U _ _ V i := by
    change Function.Bijective (fun r : Γ(X,V) => r * X.presheaf.map (homOfLE i).op (1 : Γ(X,U)))
    simp only [map_one,mul_one]
    exact Function.bijective_id
  res _ _ i _ := map_one (X.presheaf.map (homOfLE i).op).hom
  scale _ _ _ := (one_smul _ _).symm

def Rule.mul (H : Rule q L A) (J : Rule q L B) : Rule q L (tensor A B) where
  value U s := tensorSection _ _ U (H.value U s) (J.value U s)
  weight U r := H.weight U r * J.weight U r
  gen U s h := (isIso_sectionMap_iff _).mp (tensor_frame
    ((isIso_sectionMap_iff _).mpr (H.gen U s h)) ((isIso_sectionMap_iff _).mpr (J.gen U s h)))
  res U V i s := by
    refine (tensorRes (homOfLE i) _ _).trans ?_
    exact congrArg₂ (tensorSection _ _ V) (H.res U V i s) (J.res U V i s)
  scale U a s := by
    rw [H.scale,J.scale]
    exact tensorSection_smul (M := A) (N := B) U _ _ _ _

def Rule.pow (H : Rule q L A) : (m : ℕ) → Rule q L (tensorPower A m)
  | 0 => Rule.one q L
  | m+1 => (H.pow m).mul H

theorem Rule.pow_weight (H : Rule q L A) (m : ℕ) (r : Γ(Y,q ⁻¹ᵁ U)) :
    (H.pow m).weight U r = H.weight U r ^ m := by
  induction m with
  | zero => exact (pow_zero _).symm
  | succ m ih => exact (congrArg (· * H.weight U r) ih).trans (pow_succ _ m).symm

def Rule.transport (H : Rule q L A) (e : A = B) : Rule q L B := e ▸ H

theorem Rule.transport_weight (H : Rule q L A) (e : A = B) :
    (H.transport e).weight = H.weight := by subst B; rfl

theorem Rule.transport_value (H : Rule q L A) (e : A = B) (s : upstairs q L U) :
    HEq ((H.transport e).value U s) (H.value U s) := by subst B; rfl

def Rule.product : ∀ {n : ℕ} (M : Fin n → X.Modules),
    (∀ i, Rule q L (M i)) → Rule q L (productLine (List.ofFn M))
  | 0, _, _ => Rule.one q L
  | _n+1, M, H =>
    ((H 0).mul (Rule.product (fun i => M i.succ) (fun i => H i.succ))).transport
      (congrArg productLine (List.ofFn_succ (f := M)).symm)

theorem Rule.product_weight (M : Fin n → X.Modules) (H : ∀ i, Rule q L (M i))
    (U : X.Opens) (r : Γ(Y,q ⁻¹ᵁ U)) :
    (Rule.product M H).weight U r = ∏ i, (H i).weight U r := by
  induction n with
  | zero => simp [product,one]
  | succ n ih =>
    rw [Fin.prod_univ_succ,product,transport_weight]
    exact congrArg ((H 0).weight U r * ·) (ih _ _)

theorem tensor_heq {C : X.Modules} (a : Γ(A,⊤)) {b : Γ(B,⊤)} {c : Γ(C,⊤)}
    (e : B = C) (h : HEq b c) :
    HEq (tensorSection A B ⊤ a b) (tensorSection A C ⊤ a c) := by
  subst C
  rw [eq_of_heq h]

theorem Rule.product_value (M : Fin n → X.Modules) (H : ∀ i, Rule q L (M i))
    (s : Γ(L.val,⊤)) :
    HEq ((Rule.product M H).value ⊤ s)
      (productSection (List.ofFn fun i => ⟨M i, (H i).value ⊤ s⟩)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product,List.ofFn_succ (f := fun i => (⟨M i, (H i).value ⊤ s⟩ : Σ A : X.Modules, Γ(A,⊤)))]
    apply HEq.trans (transport_value _ _ _)
    exact tensor_heq ((H 0).value ⊤ s) (by simp [Function.comp_def])
      (ih (fun i => M i.succ) (fun i => H i.succ))

theorem section_le (j : X ⟶ Y) (e : j ≫ q = 𝟙 X) (U : X.Opens) : U ≤ j ⁻¹ᵁ q ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage,e]
  exact le_rfl

def Rule.sectionOf (L : LineBundle Y) (j : X ⟶ Y) (e : j ≫ q = 𝟙 X) :
    Rule q L ((Scheme.Modules.pullback j).obj L.val) where
  value U s := onChart j L.val (section_le j e U) s
  weight U r := j.appLE _ _ (section_le j e U) r
  gen _ _ h := onChart_generates j _ h
  res _ _ i s := onChart_res j (q.preimage_mono i) i _ _ s
  scale _ _ _ := map_smulₛₗ _ _ _

theorem Rule.sectionOf_top (j : X ⟶ Y) (e : j ≫ q = 𝟙 X) (s : Γ(L.val,⊤)) :
    (Rule.sectionOf L j e).value ⊤ s = pullSection j (M := L.val) (V := ⊤) s :=
  res_id (A := (Scheme.Modules.pullback j).obj L.val) (U := ⊤) _


def evalSection (j : X ⟶ Y) (e : j ≫ q = 𝟙 X) (U : X.Opens) :=
  j.appLE _ _ (section_le j e U)

theorem split_of_local (hq : FiniteFree q) (N : Norm q L) (j : Fin n → (X ⟶ Y))
    (e : ∀ i, j i ≫ q = 𝟙 X)
    (hn : ∀ U, IsAffineOpen U → ∀ a : Γ(Y,q ⁻¹ᵁ U),
      (∏ i, evalSection (j i) (e i) U a) = localNorm q U a) :
      ∃ e : N.line.val ≅ productLine (List.ofFn fun i => (Scheme.Modules.pullback (j i)).obj L.val),
        ∀ s, e.hom.app ⊤ (N.normSection s) =
          (by
            let l : List (Σ M : X.Modules, Γ(M, ⊤)) := List.ofFn fun i =>
              ⟨_, pullSection (j i) (M := L.val) (V := ⊤) s⟩
            have t := productSection l
            simp only [l, List.map_ofFn, Function.comp_def] at t
            exact t)
    := by
  let M := fun i => (Scheme.Modules.pullback (j i)).obj L.val
  let H : ∀ i, Rule q L (M i) := fun i => Rule.sectionOf L (j i) (e i)
  have h := fun U hu a => (Rule.product_weight M H U a).trans (hn U hu a)
  obtain ⟨f,hf⟩ := normRule_iso hq N ((Rule.product M H).toNorm h)
  refine ⟨f,fun s => (hf s).trans ?_⟩
  have t := Rule.product_value M H s
  simp only [H,M] at t
  apply eq_of_heq
  refine t.trans ?_
  simp
  have eq : (fun i => (⟨M i,(H i).value ⊤ s⟩ : Σ A : X.Modules, Γ(A,⊤))) =
      fun i => ⟨M i,pullSection (j i) (M := L.val) (V := ⊤) s⟩ := by
    funext i
    exact congrArg (Sigma.mk (β := fun A : X.Modules => ↥Γ(A,⊤)) (M i))
      (Rule.sectionOf_top (L := L) (j i) (e i) s)
  exact (show ∀ {l k : List (Σ A : X.Modules, Γ(A,⊤))}, l = k →
    HEq (productSection l) (productSection k) from fun h => by cases h; rfl) (congrArg _ eq)

theorem weighted_of_local (hq : FiniteFree q) (N : Norm q L) (j : Fin n → (X ⟶ Y))
    (e : ∀ i, j i ≫ q = 𝟙 X) (m : Fin n → ℕ)
    (hn : ∀ U, IsAffineOpen U → ∀ a : Γ(Y,q ⁻¹ᵁ U),
      (∏ i, (evalSection (j i) (e i) U a) ^ m i) = localNorm q U a) :
    Nonempty (N.line.val ≅ productLine (List.ofFn fun i =>
      tensorPower ((Scheme.Modules.pullback (j i)).obj L.val) (m i))) := by
  let M := fun i => tensorPower ((Scheme.Modules.pullback (j i)).obj L.val) (m i)
  let H : ∀ i, Rule q L (M i) := fun i => (Rule.sectionOf L (j i) (e i)).pow (m i)
  have h (U : X.Opens) (hu : IsAffineOpen U) (a : Γ(Y,q ⁻¹ᵁ U)) :
      (Rule.product M H).weight U a = localNorm q U a := by
    rw [Rule.product_weight, ← hn U hu a]
    exact Finset.prod_congr rfl (fun i _ => Rule.pow_weight _ _ _)
  obtain ⟨f,_⟩ := normRule_iso hq N ((Rule.product M H).toNorm h)
  exact ⟨f⟩
end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace
variable {X Y : Scheme.{u}} {V : Y.Opens} {n : ℕ}

structure Partition (V : Y.Opens) (F : Fin n → Y.Opens) : Prop where
  le : ∀ i, F i ≤ V
  cov : ∀ y ∈ V, ∃ i, y ∈ F i
  sep : ∀ i j, ∀ y ∈ F i, y ∈ F j → i = j

namespace Partition
variable {F : Fin n → Y.Opens} (p : Partition V F)
include p in
theorem glue (A : Y.Modules) (s : ∀ i, Γ(A,F i)) :
    ∃ t : Γ(A,V), ∀ i, resTo A (p.le i) t = s i := by
  have hc : V ≤ iSup F := by
    intro y hy
    obtain ⟨i,hi⟩ := p.cov y hy
    exact (le_iSup F i) hi
  have h : TopCat.Presheaf.IsCompatible A.presheaf F s := by
    intro i j
    by_cases e : i = j
    · subst j; rfl
    apply A.isSheaf.section_ext
    intro y hy
    exact (e (p.sep i j y hy.1 hy.2)).elim
  exact (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf Y.ringCatSheaf).obj A)
    F V (fun i => homOfLE (p.le i)) hc s h).exists

theorem inj (A : Y.Modules) {a b : Γ(A,V)}
    (h : ∀ i, resTo A (p.le i) a = resTo A (p.le i) b) : a = b := by
  apply A.isSheaf.section_ext
  intro y hy
  obtain ⟨i,hi⟩ := p.cov y hy
  exact ⟨_,p.le i,hi,h i⟩

end Partition

variable {q : Y ⟶ X} (j : Fin n → (X ⟶ Y)) (e : ∀ i, j i ≫ q = 𝟙 X)

theorem pieces (hc : Nonempty (IsColimit (Cofan.mk (f := fun _ : Fin n => X) Y j))) :
    (∀ i, IsOpenImmersion (j i)) ∧ (∀ y : Y, ∃ i x, j i x = y) ∧
      ∀ i k x z, j i x = j k z → i = k := by
  let D := fun _ : Fin n => X
  have : IsIso (Sigma.desc (f := D) j) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk (f := D) Y j)).mp hc
  let a := Sigma.desc (f := D) j
  have ha : ∀ i x, a (Sigma.ι D i x) = j i x :=
    fun i x => by rw [← Scheme.Hom.comp_apply]; simp [a]; rfl
  refine ⟨fun i => ?_,fun y => ?_,fun i k x z h => ?_⟩
  · rw [← Sigma.ι_comp_desc (f := D) j i]
    infer_instance
  · obtain ⟨t,rfl⟩ := a.homeomorph.surjective y
    obtain ⟨x,hx⟩ := (sigmaOpenCover D).covers t
    exact ⟨_,x,(ha _ x).symm.trans (congrArg a hx)⟩
  · rw [← ha,← ha] at h
    exact congrArg Sigma.fst ((sigmaι_eq_iff D i k x z).mp (a.homeomorph.injective h))

include e in
theorem piecePartition [∀ i, IsOpenImmersion (j i)]
    (hc : ∀ y : Y, ∃ i x, j i x = y) (hd : ∀ i k x z, j i x = j k z → i = k)
    (U : X.Opens) : Partition (q ⁻¹ᵁ U) (fun i => j i ''ᵁ U) := by
  have he (i : Fin n) (x : X) : q (j i x) = x := by rw [← Scheme.Hom.comp_apply,e]; rfl
  constructor
  · rintro i _ ⟨x,hx,rfl⟩
    change q (j i x) ∈ U
    rwa [he]
  · intro y hy
    obtain ⟨i,x,rfl⟩ := hc y
    change q (j i x) ∈ U at hy
    rw [he] at hy
    exact ⟨i,x,hy,rfl⟩
  · rintro i k _ ⟨x,_,rfl⟩ ⟨z,_,hz⟩
    exact hd i k x z hz.symm

theorem eval_app (i : X ⟶ Y) (h : i ≫ q = 𝟙 X) (U : X.Opens) :
    q.app U ≫ evalSection i h U = 𝟙 _ := by
  unfold evalSection
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  suffices ∀ (f : X ⟶ X), f = 𝟙 X → ∀ k, f.appLE U U k = 𝟙 _ from this _ h _
  rintro _ rfl k
  exact (Scheme.Hom.app_eq_appLE (𝟙 X) (U := U)).symm.trans (Scheme.Hom.id_app U)

theorem eval_iso (i : X ⟶ Y) [IsOpenImmersion i] (h : i ≫ q = 𝟙 X) (U : X.Opens)
    (k : i ''ᵁ U ≤ q ⁻¹ᵁ U) :
    evalSection i h U = Y.presheaf.map (homOfLE k).op ≫ (i.appIso U).hom := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rfl

theorem eval_bij [∀ i, IsOpenImmersion (j i)] (U : X.Opens)
    (p : Partition (q ⁻¹ᵁ U) (fun i => j i ''ᵁ U)) :
    Function.Bijective (fun r : Γ(Y,q ⁻¹ᵁ U) => fun i => evalSection (j i) (e i) U r) := by
  constructor
  · intro a b h
    apply p.inj (unit Y)
    intro i
    have f := congrFun h i
    dsimp only at f
    rw [eval_iso _ _ U (p.le i)] at f
    exact (ConcreteCategory.bijective_of_isIso ((j i).appIso U).hom).injective f
  · intro b
    obtain ⟨a,ha⟩ := p.glue (unit Y) (fun i => ((j i).appIso U).inv (b i))
    refine ⟨a,funext fun i => ?_⟩
    dsimp only
    rw [eval_iso _ _ U (p.le i)]
    exact (congrArg ((j i).appIso U).hom (ha i)).trans
      (ConcreteCategory.congr_hom ((j i).appIso U).inv_hom_id (b i))

theorem split_local [∀ i, IsOpenImmersion (j i)] (U : X.Opens)
    (p : Partition (q ⁻¹ᵁ U) (fun i => j i ''ᵁ U)) (a : Γ(Y,q ⁻¹ᵁ U)) :
    (∏ i, evalSection (j i) (e i) U a) = localNorm q U a := by
  let := (q.app U).hom.toAlgebra
  let f : Γ(Y,q ⁻¹ᵁ U) →ₐ[Γ(X,U)] (Fin n → Γ(X,U)) :=
    { toFun := fun r i => evalSection (j i) (e i) U r
      map_one' := funext fun i => map_one (evalSection (j i) (e i) U).hom
      map_zero' := funext fun i => map_zero (evalSection (j i) (e i) U).hom
      map_add' := fun r s => funext fun i => map_add (evalSection (j i) (e i) U).hom r s
      map_mul' := fun r s => funext fun i => map_mul (evalSection (j i) (e i) U).hom r s
      commutes' := fun r => funext fun i => ConcreteCategory.congr_hom (eval_app (j i) (e i) U) r }
  let g := AlgEquiv.ofBijective f (eval_bij j e U p)
  exact (norm_split (g a)).symm.trans (Algebra.norm_eq_of_algEquiv g a)

theorem split : Specs.GeoVolumeTwo.FiniteNorm.split.{u} := by
  intro X Y q hq L N n j e hc
  obtain ⟨ho,ha,hd⟩ := pieces j hc
  have p := piecePartition j e ha hd
  exact split_of_local hq N j e (fun U _ => split_local j e U (p U))
end GeoVolumeTwo.FiniteNorm
end
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs Specs.GeoVolumeTwo.FiniteNorm
open SchemeFoundations.LineBundles (tensorIso)
open scoped TensorProduct
noncomputable section
namespace GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false

variable {k K C : Type u} [Field k] [Field K] [Field C] [Algebra k K]
  [FiniteDimensional k K] [Algebra k C] [IsAlgClosure k C]
  {X Z T : Scheme.{u}} {n : ℕ}

def powerIso {A B : X.Modules} (e : A ≅ B) : ∀ m : ℕ, tensorPower A m ≅ tensorPower B m
  | 0 => Iso.refl _
  | m + 1 => tensorIso (powerIso e m) e

def productLineIso (A B : Fin n → X.Modules) (e : ∀ i, A i ≅ B i) :
    productLine (List.ofFn A) ≅ productLine (List.ofFn B) := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := B)]
    exact tensorIso (e 0) (ih (fun i => A i.succ) (fun i => B i.succ) (fun i => e i.succ))

/-- In coordinates over an algebraic closure, the determinant is a product of
residue evaluations with exponents given by the dimensions of the local factors. -/
theorem scalarNorm (c : T ⟶ Spec (CommRingCat.of C)) (q : Z ⟶ T)
    (d : Z ⟶ Spec (CommRingCat.of K))
    (hp : IsPullback q d (c ≫ scalars k C) (scalars k K))
    (σ : Fin n ≃ (K →ₐ[k] C)) (j : Fin n → (T ⟶ Z))
    (e : ∀ i, j i ≫ q = 𝟙 T)
    (v : ∀ i, j i ≫ d = c ≫ Spec.map (CommRingCat.ofHom (σ i).toRingHom))
    (U : T.Opens) (hU : IsAffineOpen U) (a : Γ(Z,q ⁻¹ᵁ U)) :
    (∏ i, (evalSection (j i) (e i) U a) ^ multiplicity (σ i)) = localNorm q U a := by
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  let : Algebra C Γ(T,U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ c.appLE ⊤ U le_top).hom.toAlgebra
  let := (q.app U).hom.toAlgebra
  obtain ⟨E,hE⟩ := ScalarExtensionCoordinates.coordinates k K C c q d hp U hU
  obtain ⟨x,rfl⟩ := E.surjective a
  refine Eq.trans ?_ (Algebra.norm_eq_of_algEquiv E x).symm
  rw [norm_conjugates Γ(T,U) σ]
  exact Finset.prod_congr rfl fun i _ => congrArg (· ^ multiplicity (σ i))
    (hE (σ i) (j i) (e i) (v i) x)

theorem fieldExtension : Specs.GeoVolumeTwo.FiniteNorm.fieldExtension.{u} := by
  intro k K _ _ _ _ X p
  have hf := extension_finiteFree k K p
  refine ⟨hf,?_⟩
  intro L N C _ _ _ n σ
  let f := pullback.fst p (scalars k K)
  let g := pullback.fst p (scalars k C)
  let c := pullback.snd p (scalars k C)
  let a := pullback.fst f g
  let q := pullback.snd f g
  let d := a ≫ pullback.snd p (scalars k K)
  have hp : IsPullback q d (c ≫ scalars k C) (scalars k K) := by
    rw [← show g ≫ p = c ≫ scalars k C from pullback.condition]
    exact (IsPullback.of_hasPullback f g).flip.paste_vert
      (IsPullback.of_hasPullback p (scalars k K))
  have lifts (i : Fin n) : conjugate p (σ i) ≫ f = 𝟙 _ ≫ g := by
    unfold conjugate f
    rw [pullback.lift_fst, Category.id_comp]
  let j := fun i => pullback.lift (conjugate p (σ i)) (𝟙 _) (lifts i)
  have e (i : Fin n) : j i ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have w (i : Fin n) : j i ≫ a = conjugate p (σ i) := pullback.lift_fst _ _ _
  have v (i : Fin n) : j i ≫ d = c ≫ Spec.map (CommRingCat.ofHom (σ i).toRingHom) := by
    unfold d
    rw [← Category.assoc, w]
    exact pullback.lift_snd _ _ _
  have hq := finiteFree_snd f g hf
  let M := along a L
  obtain ⟨P⟩ := construction q hq M
  obtain ⟨α,_⟩ := norm_baseChange (g := g) hf N P
  obtain ⟨β⟩ := weighted_of_local hq P j e (fun i => multiplicity (σ i))
    (scalarNorm c q d hp σ j e v)
  refine ⟨α ≪≫ β ≪≫ productLineIso _ _ (fun i => powerIso ?_ (multiplicity (σ i)))⟩
  exact (Scheme.Modules.pullbackComp (j i) a).app L.val ≪≫
    (Scheme.Modules.pullbackCongr (w i)).app L.val

end GeoVolumeTwo.FiniteNorm
end
end
