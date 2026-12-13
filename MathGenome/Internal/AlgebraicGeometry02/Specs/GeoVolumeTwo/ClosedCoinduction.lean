import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.ClosedCoinduction
variable {Z X : Scheme.{u}} (i : Z ⟶ X) (M : X.Modules)

abbrev res {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) :=
  Y.presheaf.map (homOfLE h).op

abbrev rest {Y : Scheme.{u}} (N : Y.Modules) {U V : Y.Opens} (h : V ≤ U) :=
  N.presheaf.map (homOfLE h).op

abbrev pre {U V : X.Opens} (h : V ≤ U) : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U :=
  ((Opens.map i.base).map (homOfLE h)).le

/-- Sectionwise description of O_X-linear maps from i_*O_Z to M on a
downward closed collection of opens. -/
def maps (P : X.Opens → Prop) : AddSubgroup
    (∀ V : X.Opens, PLift (P V) → Γ(Z, i ⁻¹ᵁ V) → Γ(M, V)) where
  carrier := {f | (∀ V h a b, f V h (a + b) = f V h a + f V h b) ∧
    (∀ V h r a, f V h (i.app V r * a) = r • f V h a) ∧
    ∀ V h W k (e : W ≤ V) a, rest M e (f V h a) = f W k (res (pre i e) a)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨fa,fs,fr⟩ ⟨ga,gs,gr⟩
    exact ⟨fun V h a b => by simp [fa,ga,add_add_add_comm],
      fun V h r a => by simp [fs,gs,smul_add], fun V h W k e a => by simp [fr V h W k e,gr V h W k e]⟩
  neg_mem' := by
    rintro f ⟨fa,fs,fr⟩
    exact ⟨fun V h a b => by simp [fa,add_comm], fun V h r a => by simp [fs],
      fun V h W k e a => by simp [fr V h W k e]⟩

abbrev LocalHom (U : X.Opens) := ↥(maps i M (· ≤ U))

open Scheme.Modules

/-- The section comparisons for the pushed right adjoint, with restriction,
target naturality, additivity, multiplication action and evaluation. -/
structure Comparison (H : X.Modules ⥤ Z.Modules) (A : pushforward i ⊣ H) where
  equiv (N : X.Modules) (U : X.Opens) :
    Γ(H.obj N, i ⁻¹ᵁ U) ≃+ LocalHom i N U
  restrict (N : X.Modules) (U V : X.Opens) (e : V ≤ U) (s : Γ(H.obj N, i ⁻¹ᵁ U))
    (W : X.Opens) (h : W ≤ V) (a : Γ(Z, i ⁻¹ᵁ W)) :
    (equiv N V (rest (H.obj N) (pre i e) s)).val W ⟨h⟩ a =
      (equiv N U s).val W ⟨h.trans e⟩ a
  natural {N L : X.Modules} (f : N ⟶ L) (U : X.Opens) (s : Γ(H.obj N, i ⁻¹ᵁ U))
    (V : X.Opens) (h : V ≤ U) (a : Γ(Z, i ⁻¹ᵁ V)) :
    (equiv L U ((H.map f).app _ s)).val V ⟨h⟩ a = f.app V ((equiv N U s).val V ⟨h⟩ a)
  action (N : X.Modules) (U : X.Opens) (b : Γ(Z, i ⁻¹ᵁ U)) (s : Γ(H.obj N, i ⁻¹ᵁ U))
    (V : X.Opens) (h : V ≤ U) (a : Γ(Z, i ⁻¹ᵁ V)) :
    (equiv N U (b • s)).val V ⟨h⟩ a = (equiv N U s).val V ⟨h⟩ (a * res (pre i h) b)
  counit (N : X.Modules) (U : X.Opens) (s : Γ(H.obj N, i ⁻¹ᵁ U)) :
    (A.counit.app N).app U s = (equiv N U s).val U ⟨le_rfl⟩ 1

def assertion : Prop := ∀ {Z X : Scheme.{u}} (i : Z ⟶ X), IsClosedImmersion i →
  ∃ H : X.Modules ⥤ Z.Modules, ∃ A : pushforward i ⊣ H, Nonempty (Comparison i H A)

end GeoVolumeTwo.ClosedCoinduction
