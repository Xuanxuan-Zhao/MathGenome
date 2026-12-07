import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Statements of S04 for the canonical ring and module localizations. -/

open PrimeSpectrum

namespace SchemeFoundations.PrincipalLocalizationGluing

universe u v

variable {A : Type u} [CommRing A]

/-- The canonical ring map for an inclusion (D(g) \subseteq D(f)). -/
noncomputable def ringRes {f g : A} (h : basicOpen g ≤ basicOpen f) :
    Localization.Away f →ₐ[A] Localization.Away g :=
  IsLocalization.Away.liftAlgHom f (f := Algebra.ofId A (Localization.Away g))
    ((basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := Localization.Away g)).mp h)

/-- All powers of the source generator act invertibly on the target module. -/
theorem moduleRes_units (M : Type v) [AddCommGroup M] [Module A M]
    {f g : A} (h : basicOpen g ≤ basicOpen f) (s : Submonoid.powers f) :
    IsUnit (algebraMap A (Module.End A (LocalizedModule.Away g M)) s) := by
  let B := Localization.Away g
  let N := LocalizedModule.Away g M
  let : Module B N := LocalizedModule.moduleOfIsLocalization (T := B)
  have : IsScalarTower A B N := inferInstance
  have hu : IsUnit (algebraMap A B f) :=
    (basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := B)).mp h
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  apply IsUnit.pow
  rw [Module.End.isUnit_iff]
  let e : N ≃ N := MulAction.toPerm hu.unit
  change Function.Bijective (fun x : N => f • x)
  have he : (e : N → N) = (fun x : N => f • x) := by
    funext x
    change (↑hu.unit : B) • x = f • x
    rw [hu.unit_spec, IsScalarTower.algebraMap_smul B]
  exact he ▸ e.bijective

/-- The canonical module map for an inclusion (D(g) \subseteq D(f)). -/
noncomputable def moduleRes (M : Type v) [AddCommGroup M] [Module A M]
    {f g : A} (h : basicOpen g ≤ basicOpen f) :
    LocalizedModule.Away f M →ₗ[A] LocalizedModule.Away g M :=
  IsLocalizedModule.lift (.powers f) (LocalizedModule.mkLinearMap (.powers f) M)
    (LocalizedModule.mkLinearMap (.powers g) M) (moduleRes_units M h)

end SchemeFoundations.PrincipalLocalizationGluing

namespace Specs.SchemeFoundations.PrincipalLocalizationGluing

open _root_.SchemeFoundations.PrincipalLocalizationGluing

universe u v w

/-- The restrictions preserve the base maps and obey identity and composition. -/
def ring_restrictions : Prop :=
  ∀ {A : Type u} [CommRing A],
    (∀ {f g : A} (h : basicOpen g ≤ basicOpen f) (a : A),
      ringRes h (algebraMap A (Localization.Away f) a) = algebraMap A (Localization.Away g) a) ∧
    (∀ f : A, ringRes (le_refl (basicOpen f)) = AlgHom.id A (Localization.Away f)) ∧
    (∀ {f g k : A} (h : basicOpen g ≤ basicOpen f) (l : basicOpen k ≤ basicOpen g),
      (ringRes l).comp (ringRes h) = ringRes (l.trans h))

def module_restrictions : Prop :=
  ∀ {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M],
    (∀ {f g : A} (h : basicOpen g ≤ basicOpen f) (m : M),
      moduleRes M h (LocalizedModule.mkLinearMap (.powers f) M m) =
        LocalizedModule.mkLinearMap (.powers g) M m) ∧
    (∀ f : A, moduleRes M (le_refl (basicOpen f)) = LinearMap.id) ∧
    (∀ {f g k : A} (h : basicOpen g ≤ basicOpen f) (l : basicOpen k ≤ basicOpen g),
      (moduleRes M l).comp (moduleRes M h) = moduleRes M (l.trans h))

/-- Equal generators of principal opens give inverse canonical restriction maps. -/
def ring_generator_independence : Prop :=
  ∀ {A : Type u} [CommRing A],
    ∀ {f g : A} (h : basicOpen f = basicOpen g),
      ∃ e : Localization.Away f ≃ₐ[A] Localization.Away g,
        e.toAlgHom = ringRes h.ge ∧ e.symm.toAlgHom = ringRes h.le

def module_generator_independence : Prop :=
  ∀ {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M],
    ∀ {f g : A} (h : basicOpen f = basicOpen g),
      ∃ e : LocalizedModule.Away f M ≃ₗ[A] LocalizedModule.Away g M,
        e.toLinearMap = moduleRes M h.ge ∧ e.symm.toLinearMap = moduleRes M h.le

/-- Unique gluing on a principal open for any principal cover, including the empty cover. -/
def module_gluing : Prop :=
  ∀ {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M],
    ∀ (f : A) {ι : Type w} (g : ι → A) (leU : ∀ i, basicOpen (g i) ≤ basicOpen f),
      basicOpen f ≤ ⨆ i, basicOpen (g i) →
      ∀ (s : ∀ i, LocalizedModule.Away (g i) M),
        (∀ i j,
          moduleRes M (basicOpen_mul_le_left (g i) (g j)) (s i) =
            moduleRes M (basicOpen_mul_le_right (g i) (g j)) (s j)) →
        ∃! t : LocalizedModule.Away f M, ∀ i, moduleRes M (leU i) t = s i

def ring_gluing : Prop :=
  ∀ {A : Type u} [CommRing A],
    ∀ (f : A) {ι : Type w} (g : ι → A) (leU : ∀ i, basicOpen (g i) ≤ basicOpen f),
      basicOpen f ≤ ⨆ i, basicOpen (g i) →
      ∀ (s : ∀ i, Localization.Away (g i)),
        (∀ i j,
          ringRes (basicOpen_mul_le_left (g i) (g j)) (s i) =
            ringRes (basicOpen_mul_le_right (g i) (g j)) (s j)) →
        ∃! t : Localization.Away f, ∀ i, ringRes (leU i) t = s i

/-- The diagonal from (M) lands in the equalizer and bijects onto it for a finite cover. -/
def finite_module_equalizer : Prop :=
  ∀ {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M],
    ∀ {ι : Type w} [Finite ι] (f : ι → A), (⨆ i, basicOpen (f i)) = ⊤ →
      let compatible := fun (s : ∀ i, LocalizedModule.Away (f i) M) =>
        ∀ i j,
          moduleRes M (basicOpen_mul_le_left (f i) (f j)) (s i) =
            moduleRes M (basicOpen_mul_le_right (f i) (f j)) (s j)
      let diagonal := fun (m : M) (i : ι) => LocalizedModule.mkLinearMap (.powers (f i)) M m
      (∀ m, compatible (diagonal m)) ∧
        ∀ s, compatible s → ∃! m, diagonal m = s

end Specs.SchemeFoundations.PrincipalLocalizationGluing
