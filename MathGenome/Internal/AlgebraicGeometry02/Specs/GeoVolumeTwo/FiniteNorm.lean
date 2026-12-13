import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.LinearAlgebra.Determinant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open scoped TensorProduct
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.FiniteNorm
set_option backward.isDefEq.respectTransparency false
variable {X Y T : Scheme.{u}}

abbrev push (q : Y ⟶ X) := Scheme.Modules.pushforward q
abbrev Frame (M : X.Modules) (U : X.Opens) (n : ℕ) :=
  Module.Basis (Fin n) Γ(X, U) Γ(M, U)

/-- Top exterior line in local frames. Transition functions are determinants. -/
structure Volume (M : X.Modules) where
  line : LineBundle X
  wedge : ∀ (U : X.Opens) (_ : IsAffineOpen U) (n : ℕ), Frame M U n → Γ(line.val, U)
  generates : ∀ U h n b, IsIso (sectionMap (M := line.val) (U := U) (wedge U h n b))
  change : ∀ U h n b c, wedge U h n c = b.det c • wedge U h n b
  restrict : ∀ (U V : X.Opens) (i : V ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen V) n (b : Frame M U n) (c : Frame M V n),
    (∀ j, restrictSection (M := M) i (b j) = c j) →
    restrictSection (M := line.val) i (wedge U h n b) = wedge V k n c

def SameRank (M N : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U) (n : ℕ),
    Nonempty (M.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n))) ∧
    Nonempty (N.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n))) ∧
    Nonempty (Frame M U n) ∧ Nonempty (Frame N U n)

def FiniteFree (q : Y ⟶ X) : Prop :=
  IsFinite q ∧ IsFiniteLocallyFree ((push q).obj (unit Y))

def multiply (q : Y ⟶ X) (L : LineBundle Y) (s : Γ(L.val, ⊤)) (U : X.Opens)
    (a : Γ((push q).obj (unit Y), U)) : Γ((push q).obj L.val, U) :=
  (show Γ(Y, q ⁻¹ᵁ U) from a) •
    restrictSection (M := L.val) (homOfLE (show q ⁻¹ᵁ U ≤ ⊤ from le_top)) s

structure Norm (q : Y ⟶ X) (L : LineBundle Y) where
  rank : SameRank ((push q).obj (unit Y)) ((push q).obj L.val)
  source : Volume ((push q).obj (unit Y))
  target : Volume ((push q).obj L.val)
  line : LineBundle X
  formula : line.val ≅ tensor target.line.val (dual source.line.val)
  contract : tensor line.val source.line.val ≅ target.line.val
  normSection : Γ(L.val, ⊤) → Γ(line.val, ⊤)
  determinant : ∀ (s : Γ(L.val, ⊤)) (U : X.Opens) (h : IsAffineOpen U) (n : ℕ)
      (b : Frame ((push q).obj (unit Y)) U n) (c : Frame ((push q).obj L.val) U n),
    contract.hom.app U (tensorSection _ _ U
      (restrictSection (M := line.val) (homOfLE le_top) (normSection s)) (source.wedge U h n b)) =
    c.det (fun i => multiply q L s U (b i)) • target.wedge U h n c

def construction : Prop :=
  ∀ {X Y : Scheme.{u}} (q : Y ⟶ X), FiniteFree q →
    ∀ L : LineBundle Y, Nonempty (Norm q L)

def PushComparison (q : Y ⟶ X) (g : T ⟶ X) (M : Y.Modules) : Prop :=
  ∃ e : (Scheme.Modules.pullback g).obj ((push q).obj M) ≅
      (push (pullback.snd q g)).obj ((Scheme.Modules.pullback (pullback.fst q g)).obj M),
    ∀ (U : X.Opens) (s : Γ(M, q ⁻¹ᵁ U)),
      e.hom.app (g ⁻¹ᵁ U) (pullSection g (M := (push q).obj M) (V := U) s) =
        restrictSection (M := (Scheme.Modules.pullback (pullback.fst q g)).obj M)
          (homOfLE (show pullback.snd q g ⁻¹ᵁ g ⁻¹ᵁ U ≤ pullback.fst q g ⁻¹ᵁ q ⁻¹ᵁ U by
            rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]))
          (pullSection (pullback.fst q g) (M := M) s)

def baseChange : Prop :=
  ∀ {X Y T : Scheme.{u}} (q : Y ⟶ X), FiniteFree q →
    ∀ (L : LineBundle Y) (N : Norm q L) (g : T ⟶ X),
      FiniteFree (pullback.snd q g) ∧ PushComparison q g (unit Y) ∧ PushComparison q g L.val ∧
      ∃ (h : IsLineBundle ((Scheme.Modules.pullback (pullback.fst q g)).obj L.val))
        (P : Norm (pullback.snd q g) ⟨_, h⟩)
        (e : (Scheme.Modules.pullback g).obj N.line.val ≅ P.line.val),
        ∀ s, e.hom.app ⊤ (pullSection g (M := N.line.val) (N.normSection s)) =
          P.normSection (pullSection (pullback.fst q g) (M := L.val) s)

def productLine : List X.Modules → X.Modules
  | [] => unit X
  | A :: l => tensor A (productLine l)

def productSection : (l : List (Σ M : X.Modules, Γ(M, ⊤))) →
    Γ(productLine (l.map Sigma.fst), ⊤)
  | [] => (show Γ(X, ⊤) from 1)
  | ⟨M,s⟩ :: l => tensorSection M _ ⊤ s (productSection l)

def split : Prop :=
  ∀ {X Y : Scheme.{u}} (q : Y ⟶ X), FiniteFree q →
    ∀ (L : LineBundle Y) (N : Norm q L) (n : ℕ) (j : Fin n → (X ⟶ Y)),
      (∀ i, j i ≫ q = 𝟙 X) →
      Nonempty (IsColimit (Cofan.mk (f := fun _ : Fin n => X) Y j)) →
      ∃ e : N.line.val ≅ productLine (List.ofFn fun i => (Scheme.Modules.pullback (j i)).obj L.val),
        ∀ s, e.hom.app ⊤ (N.normSection s) =
          (by
            let l : List (Σ M : X.Modules, Γ(M, ⊤)) := List.ofFn fun i =>
              ⟨_, pullSection (j i) (M := L.val) (V := ⊤) s⟩
            have t := productSection l
            simp only [l, List.map_ofFn, Function.comp_def] at t
            exact t)

variable {k K C : Type u} [Field k] [Field K] [Field C] [Algebra k K] [Algebra k C]

def place (σ : K →ₐ[k] C) :=
  (⟨RingHom.ker (AlgHom.liftEquiv k C K C σ).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum (C ⊗[k] K))

abbrev factor (σ : K →ₐ[k] C) := Localization.AtPrime (place σ).asIdeal

def multiplicity (σ : K →ₐ[k] C) := Module.finrank C (factor σ)

abbrev scalars (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

def conjugate (p : X ⟶ Spec (CommRingCat.of k)) (σ : K →ₐ[k] C) :
    pullback p (scalars k C) ⟶ pullback p (scalars k K) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
      rw [pullback.condition, Category.assoc, ← Spec.map_comp]
      apply congrArg (pullback.snd p (scalars k C) ≫ ·)
      apply congrArg Spec.map
      ext x
      exact (σ.commutes x).symm)

def fieldExtension : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)),
    FiniteFree (pullback.fst p (scalars k K)) ∧
    ∀ (L : LineBundle (pullback p (scalars k K))) (N : Norm (pullback.fst p (scalars k K)) L)
      (C : Type u) [Field C] [Algebra k C] [IsAlgClosure k C]
      (n : ℕ) (σ : Fin n ≃ (K →ₐ[k] C)),
      Nonempty ((Scheme.Modules.pullback (pullback.fst p (scalars k C))).obj N.line.val ≅
        productLine (List.ofFn fun i =>
          tensorPower ((Scheme.Modules.pullback (conjugate p (σ i))).obj L.val)
            (multiplicity (σ i))))

end Specs.GeoVolumeTwo.FiniteNorm
