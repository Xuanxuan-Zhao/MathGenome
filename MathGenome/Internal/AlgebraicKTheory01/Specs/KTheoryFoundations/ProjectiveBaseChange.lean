import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import MathGenome.AlgebraCore.Topics.P103.Ch01

/-! Right-module extension of scalars and its universal characterization on K₀. -/

noncomputable section

universe u v w z

namespace KTheoryFoundations.Specs.BaseChange

open CategoryTheory MulOpposite
open P103 P103.BalancedTensor

variable {R : Type u} {S : Type w} [Ring R] [Ring S]

/-- The left action on the scalar bimodule, through the given ring homomorphism. -/
abbrev scalarAction (f : R →+* S) : Module R S :=
  Module.compHom S f

theorem scalarActionsCommute (f : R →+* S) :
    letI := scalarAction f
    SMulCommClass Sᵐᵒᵖ R S := by
  let := scalarAction f
  exact ⟨fun s r x => mul_assoc (f r) x (unop s)⟩

/-- The right S-module \(P \otimes_R S\). -/
def obj (f : R →+* S) (P : RightModuleCat.{u,v} R) : RightModuleCat.{w,max v w} S :=
  letI := scalarAction f
  letI := scalarActionsCommute f
  letI := rightModule (R := R) (A := P) (B := S) (S := Sᵐᵒᵖ)
  ModuleCat.of Sᵐᵒᵖ (Tensor R P S)

def tmul (f : R →+* S) {P : RightModuleCat.{u,v} R} (p : P) (s : S) : obj f P :=
  letI := scalarAction f
  BalancedTensor.tmul R p s

def map (f : R →+* S) {P Q : RightModuleCat.{u,v} R} (a : P ⟶ Q) :
    obj f P ⟶ obj f Q :=
  letI := scalarAction f
  letI := scalarActionsCommute f
  letI := rightModule (R := R) (A := P) (B := S) (S := Sᵐᵒᵖ)
  letI := rightModule (R := R) (A := Q) (B := S) (S := Sᵐᵒᵖ)
  ModuleCat.ofHom (mapRightLinear a.hom (LinearMap.id (R := R)) (fun _ _ => rfl))

@[simp]
theorem map_tmul (f : R →+* S) {P Q : RightModuleCat.{u,v} R}
    (a : P ⟶ Q) (p : P) (s : S) : map f a (tmul f p s) = tmul f (a p) s := rfl

theorem hom_ext (f : R →+* S) {P : RightModuleCat.{u,v} R}
    {N : RightModuleCat S} {a b : obj f P ⟶ N}
    (h : ∀ p s, a (tmul f p s) = b (tmul f p s)) : a = b := by
  let := scalarAction f
  apply ModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  exact BalancedTensor.hom_ext h

def functor (f : R →+* S) : RightModuleCat.{u,v} R ⥤ RightModuleCat.{w,max v w} S where
  obj := obj f
  map := map f
  map_id P := hom_ext f (fun _ _ => rfl)
  map_comp a b := hom_ext f (fun p s => by
    rw [map_tmul]
    change tmul f (b (a p)) s = map f b (map f a (tmul f p s))
    rw [map_tmul, map_tmul])

set_option linter.checkUnivs false in
def FunctorType :=
  ∀ {R : Type u} {S : Type w} [Ring R] [Ring S] (_ : R →+* S),
    RightModuleCat.{u,v} R ⥤ RightModuleCat.{w,max v w} S

def FunctorAdditive : Prop :=
  ∀ {R : Type u} {S : Type w} [Ring R] [Ring S] (f : R →+* S),
    (functor.{u,v,w} f).Additive

def PreservesFiniteProjective : Prop :=
  ∀ {R : Type u} {S : Type w} [Ring R] [Ring S] (f : R →+* S)
    (P : FiniteProjective.{u,v} R), IsFiniteProjective S (obj f P.obj)

/-- An additive restriction of the canonical tensor functor to finite projectives. -/
def ProjectiveRestriction : Prop :=
  ∀ {R : Type u} {S : Type w} [Ring R] [Ring S] (f : R →+* S),
    ∃ F : FiniteProjective.{u,v} R ⥤ FiniteProjective.{w,max v w} S,
      F.Additive ∧ F ⋙ inclusion S = inclusion R ⋙ functor f

def FunctorIdentity : Prop :=
  ∀ (R : Type u) [Ring R],
    Nonempty (functor (RingHom.id R) ≅ 𝟭 (RightModuleCat.{u,max u v} R))

def FunctorComposition : Prop :=
  ∀ {R : Type u} {S : Type w} {T : Type z} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T),
    Nonempty ((functor f : RightModuleCat.{u,max u v w z} R ⥤ _) ⋙ functor g ≅
      functor (g.comp f))

/-- The image of each projective generator is its scalar extension class. -/
def KZeroMapFormula (f : R →+* S) (F : KZero R →+ KZero S) : Prop :=
  ∀ P : FiniteProjective.{u,u} R,
    ∃ h : IsFiniteProjective S (obj f P.obj),
      F (KZero.of P) = KZero.of (⟨obj f P.obj, h⟩ : FiniteProjective S)

def KZeroExtension : Prop :=
  ∀ {R : Type u} {S : Type w} [Ring R] [Ring S] (f : R →+* S),
    ∃ F : KZero R →+ KZero S, KZeroMapFormula f F

def KZeroIdentity : Prop :=
  ∀ (R : Type u) [Ring R] (F : KZero R →+ KZero R),
    KZeroMapFormula (RingHom.id R) F → F = AddMonoidHom.id _

def KZeroComposition : Prop :=
  ∀ {R : Type u} {S : Type w} {T : Type z} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T)
    (F : KZero R →+ KZero S) (G : KZero S →+ KZero T) (H : KZero R →+ KZero T),
    KZeroMapFormula f F → KZeroMapFormula g G → KZeroMapFormula (g.comp f) H →
      G.comp F = H

end KTheoryFoundations.Specs.BaseChange
