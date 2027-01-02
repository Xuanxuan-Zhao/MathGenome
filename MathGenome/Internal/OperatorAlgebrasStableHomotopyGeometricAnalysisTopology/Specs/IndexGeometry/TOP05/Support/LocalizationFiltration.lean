import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredBordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableCones

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.StrictBordismLocalization
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Sequential StructuredBordismSpec
set_option backward.isDefEq.respectTransparency false
variable {R : Sp.{0}} (P : Pairing R R R) {n k : ℕ}
def circleLoop (e : R.val.level 0) : CubicalLoop 1 (R.val.level 1) :=
  ⟨⟨fun w => R.val.act (circle 0 (w 0)) e, (R.property.continuous _ _).comp
    (((continuous_circle 0).comp (continuous_apply (0 : Fin 1))).prodMk (continuous_const (y := e)))⟩, by
    rintro w ⟨i,hi⟩
    have hi' : w 0 = 0 ∨ w 0 = 1 := Subsingleton.elim i 0 ▸ hi
    change R.val.act (circle 0 (w 0)) e = _
    have z : circle 0 (w 0) = ∞ := by rcases hi' with h|h <;> rw [h] <;> norm_num [circle]
    rw [z,R.property.infinity]⟩

def copies {X : BasedSpace.{0}} (b : CubicalLoop 1 X) : ℕ → CubicalLoop 1 X
  | 0 => GenLoop.const
  | q+1 => GenLoop.transAt 0 b (copies b q)

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
def generator (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (R : Sp.{0}) [MonObj R] : R.val.level 0 :=
  (show Map _ _ from MonObj.one (X := R)).level 0 (s 0 ⟨unit 0⟩)

namespace Attachment
section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open JointGeometry.StableExact.Specs

abbrev K := sphereSpectrum.{0}.stage 1
abbrev idLoop : CubicalLoop 1 K := sphereIdentityLoop 1

def fromLoop {X : BasedSpace.{0}} (a : CubicalLoop 1 X) : BasedMap K X :=
  suspDesc (X := based (ULift.{0} Bool) (ULift.up false))
    ⟨fun z => if z.2.down then a (fun _ => z.1) else X.point, by
      letI : DiscreteTopology (based (ULift.{0} Bool) (ULift.up false)) :=
        inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
      apply continuous_prod_of_discrete_right.mpr
      rintro ⟨b⟩
      cases b
      · exact continuous_const
      · exact a.1.continuous.comp (continuous_pi fun _ => continuous_id)⟩ (by
        rintro ⟨t,⟨b⟩⟩ h
        cases b
        · rfl
        · apply GenLoop.boundary a (fun _ => t)
          refine ⟨0,?_⟩
          rcases h with h|h|h
          · exact Or.inl h
          · exact Or.inr h
          · cases h)

def degMap (q : ℕ) := fromLoop (copies idLoop q)

abbrev Raw := (I × K) ⊕ K
inductive Rel (q : ℕ) : Raw → Raw → Prop
  | glue (x : K) : Rel q (.inl (0,x)) (.inr (degMap q x))
  | base (t : I) : Rel q (.inl (t,K.point)) (.inr K.point)

def Y (q : ℕ) := based (Quot (Rel q)) (Quot.mk _ (.inr K.point))

def track (q : ℕ) (t : I) : BasedMap K (Y q) :=
  ⟨⟨fun x => Quot.mk (Rel q) (.inl (t,x)), continuous_quot_mk.comp
    (continuous_inl.comp (continuous_const.prodMk continuous_id))⟩,Quot.sound (.base t)⟩

def tip (q : ℕ) : BasedMap K (Y q) :=
  ⟨⟨fun x => Quot.mk (Rel q) (.inr x),continuous_quot_mk.comp continuous_inr⟩,rfl⟩

end
end Attachment

namespace Extension
open Attachment
variable (d s) (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ)

def unitCircle : BasedMap K (A.val.level 1) :=
  fromLoop (circleLoop (generator s A))

/-- An algebra under A with specified extensions over the reduced cylinders. -/
structure Model where
  X : Sp.{0}
  [mon : MonObj X]
  [comm : IsCommMonObj X]
  k : A ⟶ X
  [hom : IsMonHom k]
  attach : ∀ q : ℕ, (q : ℤ) ∈ S → BasedMap (Y q) (X.val.level 1)
  edge : ∀ q h, (attach q h).comp (track q 1) =
    ((show Map A X from k).level 1).comp (unitCircle s A)

attribute [instance] Model.mon Model.comm Model.hom

inductive Word : ℕ → Type
  | old {n : ℕ} (x : A.val.level n) : Word n
  | letter (q : ℕ) (h : (q : ℤ) ∈ S) (y : Y q) : Word 1
  | move {a b : ℕ} (i : J a b) (x : Word a) : Word b
  | mul {a b : ℕ} (x : Word a) (y : Word b) : Word (a+b)

variable {s A S} (M : Model s A S)

def interpret : ∀ {n}, Word A S n → M.X.val.level n
  | _, .old x => (show Map _ _ from M.k).level _ x
  | _, .letter q h y => M.attach q h y
  | _, .move i x => M.X.val.act i (interpret x)
  | _, .mul x y => (show Map _ _ from MonObj.mul (X := M.X)).level _
      ((d M.X M.X).p _ _ (interpret x) (interpret y))

def weight : ∀ {n : ℕ}, Word A S n → ℕ
  | _, .old _ => 0
  | _, .letter _ _ _ => 1
  | _, .move _ w => weight w
  | _, .mul u v => weight u + weight v

def Torsion (S : Submonoid ℤ) (X : Spectrum.{0}) : Prop :=
  ∀ (j : ℤ) (x : stablePi X j), ∃ z : S, z.val • x = 0


def Preserves (N : Model s A S) (f : M.X ⟶ N.X) : Prop :=
  IsMonHom f ∧ M.k ≫ f = N.k ∧
    ∀ q hq, ((show Map _ _ from f).level 1).comp (M.attach q hq) = N.attach q hq

variable (s A S)

/-- The topology is detected after inclusion for maps from compactly generated spaces.
Together with injectivity and the image condition this identifies each level with
the kification of the indicated subspace. -/
structure FilteredFree where
  model : Model s A S
  initial : ∀ N : Model s A S, ∃! f : model.X ⟶ N.X, Preserves model N f
  F : ℕ → Sp.{0}
  inc : ∀ r, Map (F r) model.X
  step : ∀ r, Map (F r) (F (r+1))
  compat : ∀ r, (show F r ⟶ F (r+1) from step r) ≫
    (show F (r+1) ⟶ model.X from inc (r+1)) = inc r
  injective : ∀ r n, Function.Injective ((inc r).level n)
  image : ∀ r n (x : model.X.val.level n), x ∈ Set.range ((inc r).level n) ↔
    ∃ w : Word A S n, weight w ≤ r ∧ interpret d model w = x
  subspace : ∀ r n {B : Type} [TopologicalSpace B] [UCompactlyGeneratedSpace.{0} B]
    (f : B → (F r).val.level n), Continuous (fun x => (inc r).level n (f x)) → Continuous f

def result : Prop :=
  ∀ [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    Coherent d s → ∀ (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime),
    ∃ G : FilteredFree d s A (LocalizationSpec.away p hp),
      (∀ r, Torsion (LocalizationSpec.away p hp)
        (convenientMappingCofiber (restriction.map (G.step r))).obj) →
      ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
        (((stableGroupFunctor j).map (restriction.map G.model.k)).hom.toIntLinearMap)
end Extension

namespace Moore
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open JointGeometry.StableModels.Specs (suspendedSpectrum suspendedSpectrum_structure_mk)
open JointGeometry.StableExcision JointGeometry.StableExcision.Specs

def front (t : I) : I := Set.projIcc 0 1 zero_le_one (2*t.val)
def back (t : I) : I := Set.projIcc 0 1 zero_le_one (2*t.val-1)

lemma front_zero : front 0 = 0 := Set.projIcc_of_le_left _ (by simp)
lemma front_mid {t : I} (h : t.val = 1/2) : front t = 1 :=
  Set.projIcc_of_right_le _ (by linarith)
lemma back_mid {t : I} (h : t.val = 1/2) : back t = 0 :=
  Set.projIcc_of_le_left _ (by linarith)
lemma back_one : back 1 = 1 := Set.projIcc_of_right_le _ (by norm_num)

variable (X : BasedSpace.{0})
def prepend (f : BasedMap (suspension X) (suspension X)) :
    BasedMap (suspension X) (suspension X) :=
  suspDesc ⟨fun z => if z.1.val ≤ 1/2 then suspMk X (front z.1) z.2
    else f (suspMk X (back z.1) z.2), by
      have hc : Continuous front := by unfold front; fun_prop
      have hd : Continuous back := by unfold back; fun_prop
      refine Continuous.if_le
        ((continuous_suspMk X).comp ((hc.comp continuous_fst).prodMk continuous_snd))
        (f.hom.continuous.comp ((continuous_suspMk X).comp
          ((hd.comp continuous_fst).prodMk continuous_snd)))
        (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      rintro ⟨t,x⟩ e
      change suspMk X (front t) x = f (suspMk X (back t) x)
      rw [front_mid e,back_mid e,suspMk_eq_point (Or.inr (Or.inl rfl)),
        suspMk_eq_point (Or.inl rfl),f.point_eq]⟩ (by
      rintro ⟨t,x⟩ hy
      change t = 0 ∨ t = 1 ∨ x = X.point at hy
      change (if t.val ≤ 1/2 then suspMk X (front t) x
        else f (suspMk X (back t) x)) = _
      rcases hy with rfl|rfl|rfl
      · rw [ite_eq_left (by norm_num),front_zero,suspMk_eq_point (Or.inl rfl)]
      · rw [ite_eq_right (by norm_num),back_one,suspMk_eq_point (Or.inr (Or.inl rfl)),f.point_eq]
      · split
        · exact suspMk_eq_point (Or.inr (Or.inr rfl))
        · rw [suspMk_eq_point (Or.inr (Or.inr rfl)),f.point_eq])

def scale : ℕ → BasedMap (suspension X) (suspension X)
  | 0 => BasedMap.const _ _
  | q+1 => prepend X (scale q)

lemma scale_succ (q : ℕ) (t : I) (x : X) :
    scale X (q+1) (suspMk X t x) = if t.val ≤ 1/2 then suspMk X (front t) x
      else scale X q (suspMk X (back t) x) := rfl

def degreeMap (E : Spectrum.{0}) (q : ℕ) : suspendedSpectrum E ⟶ suspendedSpectrum E where
  level n := scale (E.stage n) q
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨u,x⟩
    change scale (E.stage (n+1)) q
        (suspMk _ u (E.structureMap n (suspMk _ t x))) =
      (suspendedSpectrum E).structureMap n
        (suspMk _ t (scale (E.stage n) q (suspMk _ u x)))
    induction q generalizing u with
    | zero =>
      change _ = (suspendedSpectrum E).structureMap n
        (suspMk _ t ((suspendedSpectrum E).stage n).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)),BasedMap.point_eq]
      rfl
    | succ q ih =>
      rw [scale_succ,scale_succ]
      split
      · rfl
      · exact ih _


def torsionResult : Prop :=
  ∀ {S : Submonoid ℤ} (E : Spectrum.{0}) {q : ℕ}, (q : ℤ) ∈ S →
    Extension.Torsion S (mappingCofiber (degreeMap E q))
end Moore
end IndexGeometry.TOP05.StrictBordismLocalization
