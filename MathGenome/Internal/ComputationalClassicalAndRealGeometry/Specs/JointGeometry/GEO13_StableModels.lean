import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

noncomputable section

open CategoryTheory
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs

universe u

namespace JointGeometry.StableModels.Specs

/-- A based homotopy through strict maps of sequential spectra. -/
structure SpectrumHomotopy {E F : Spectrum.{u}} (f g : E ⟶ F) where
  level (n : ℕ) :
    (f.level n).hom.HomotopyRel (g.level n).hom {(E.stage n).point}
  commute (n : ℕ) (s t : I) (x : E.stage n) :
    level (n + 1) (s, E.structureMap n (suspMk (E.stage n) t x)) =
      F.structureMap n (suspMk (F.stage n) t (level n (s, x)))

/-- The strict extension of a map on the zeroth stage of a suspension spectrum. -/
def suspensionSpectrumExtension {X : BasedSpace.{u}} {E : Spectrum.{u}}
    (f : BasedMap X (E.stage 0)) : suspensionSpectrum X ⟶ E where
  level := fun n => Nat.rec (motive := fun k => BasedMap ((suspensionSpectrum X).stage k)
    (E.stage k)) f (fun k g => (E.structureMap k).comp (suspMap g)) n
  commute _ _ _ := rfl

/-- The structure map of the levelwise reduced suspension, with its circle
coordinate passed through to the next level. -/
private def suspendedStructureOnCylinder (E : Spectrum.{u}) (n : ℕ) :
    C(I × suspension (E.stage n), suspension (E.stage (n + 1))) :=
  liftInterval
    ⟨fun p : I × (I × E.stage n) =>
      suspMk (E.stage (n + 1)) p.2.1
        (E.structureMap n (suspMk (E.stage n) p.1 p.2.2)), by
      exact (continuous_suspMk _).comp
        (continuous_snd.fst.prodMk ((E.structureMap n).hom.continuous.comp
          ((continuous_suspMk _).comp (continuous_fst.prodMk continuous_snd.snd))))⟩
    (by
      intro t a b h
      have collapse (x : I × E.stage n)
          (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = (E.stage n).point) :
          suspMk (E.stage (n + 1)) x.1
            (E.structureMap n (suspMk (E.stage n) t x.2)) =
            (suspension (E.stage (n + 1))).point := by
        rcases hx with h | h | h
        · exact suspMk_eq_point (Or.inl h)
        · exact suspMk_eq_point (Or.inr (Or.inl h))
        · rw [suspMk_eq_point (Or.inr (Or.inr h)), BasedMap.point_eq]
          exact suspMk_eq_point (Or.inr (Or.inr rfl))
      exact (collapse a h.1).trans (collapse b h.2).symm)

/-- Levelwise reduced suspension, with commuting structure maps given by
interchanging the two suspension coordinates. -/
def suspendedSpectrum (E : Spectrum.{u}) : Spectrum.{u} where
  stage n := suspension (E.stage n)
  structureMap n := suspDesc (suspendedStructureOnCylinder E n)
    (by
      rintro ⟨t, y⟩ (ht | ht | hy)
      · induction y using Quot.ind with
        | mk x =>
          change suspMk (E.stage (n + 1)) x.1
            (E.structureMap n (suspMk (E.stage n) t x.2)) = _
          rw [suspMk_eq_point (Or.inl ht), BasedMap.point_eq]
          exact suspMk_eq_point (Or.inr (Or.inr rfl))
      · induction y using Quot.ind with
        | mk x =>
          change suspMk (E.stage (n + 1)) x.1
            (E.structureMap n (suspMk (E.stage n) t x.2)) = _
          rw [suspMk_eq_point (Or.inr (Or.inl ht)), BasedMap.point_eq]
          exact suspMk_eq_point (Or.inr (Or.inr rfl))
      · change y = (suspension (E.stage n)).point at hy
        rw [hy]
        exact suspMk_eq_point (Or.inl rfl))

@[simp] theorem suspendedSpectrum_structure_mk (E : Spectrum.{u}) (n : ℕ) (t s : I)
    (x : E.stage n) :
    (suspendedSpectrum E).structureMap n (suspMk _ t (suspMk _ s x)) =
      suspMk _ s (E.structureMap n (suspMk _ t x)) := rfl

namespace Expected

/-- Localization identifies exactly the maps related by a spectrum homotopy,
and every localized map between the indicated models has a strict representative. -/
def cwOmegaMaps : Prop :=
  ∀ (C F : ConvenientSpectrum.{u}), HasCWStructure C.obj → IsOmegaSpectrum F.obj →
    Function.Surjective (fun f : C ⟶ F => stableLocalization.map f) ∧
      ∀ f g : C ⟶ F, stableLocalization.map f = stableLocalization.map g ↔
        Nonempty (SpectrumHomotopy f.hom g.hom)

/-- Stable equivalences of Ω-spectra are exactly the level weak equivalences. -/
def omegaStableEquivalence_iff_levelWeakEquivalence : Prop :=
  ∀ {E F : Spectrum.{u}} (f : E ⟶ F), IsOmegaSpectrum E → IsOmegaSpectrum F →
    (stableEquivalence f ↔
      ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.level n).hom)

/-- The suspension spectrum adjunction with an Ω-spectrum target, using
its own zeroth space. -/
def suspensionSpectrumAdjunctionOmega : Prop :=
  ∀ (X : BasedCW.{u}) (F : ConvenientSpectrum.{u}), IsOmegaSpectrum F.obj →
    ∃ e : basedHomotopyClasses X.toBasedSpace (F.obj.stage 0) ≃
        stableMap (convenientSuspensionSpectrum X) F,
      ∀ a : BasedMap X.toBasedSpace (F.obj.stage 0),
        e (Quotient.mk _ a) = stableLocalization.map ⟨suspensionSpectrumExtension a⟩

/-- The derived suspension spectrum adjunction, with comparison induced by
strict extension and postcomposition with the stable replacement unit. -/
def suspensionSpectrumAdjunction : Prop :=
  ∀ (Q : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}) (η : 𝟭 _ ⟶ Q),
    (∀ E, IsOmegaSpectrum (Q.obj E).obj) →
    (∀ E, convenientStableEquivalence (η.app E)) →
    ∀ (X : BasedCW.{u}) (E : ConvenientSpectrum.{u}),
      ∃ e : basedHomotopyClasses X.toBasedSpace ((Q.obj E).obj.stage 0) ≃
          stableMap (convenientSuspensionSpectrum X) E,
        ∀ a : BasedMap X.toBasedSpace ((Q.obj E).obj.stage 0),
          e (Quotient.mk _ a) ≫ stableLocalization.map (η.app E) =
            stableLocalization.map ⟨suspensionSpectrumExtension a⟩

/-- The level shift induces a self-equivalence of the stable category, with
the reverse shift as inverse and levelwise suspension as a model. -/
def suspensionShiftEquivalence : Prop :=
  ∃ (S T U : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}),
    (∀ E, (S.obj E).obj = suspendedSpectrum E.obj) ∧
    (∀ E, (T.obj E).obj = forwardShift E.obj) ∧
    (∀ E, (U.obj E).obj = backwardShift E.obj) ∧
    (∀ {E F} (f : E ⟶ F) n,
      HEq ((S.map f).hom.level n) (suspMap (f.hom.level n))) ∧
    (∀ {E F} (f : E ⟶ F) n,
      HEq ((T.map f).hom.level n) (f.hom.level (n + 1))) ∧
    (∀ {E F} (f : E ⟶ F) n,
      HEq ((U.map f).hom.level (n + 1)) (f.hom.level n)) ∧
    ∃ (e : stableCategory.{u} ≌ stableCategory.{u}),
      Nonempty ((S ⋙ stableLocalization) ≅ stableLocalization ⋙ e.functor) ∧
      Nonempty ((T ⋙ stableLocalization) ≅ stableLocalization ⋙ e.functor) ∧
      Nonempty ((U ⋙ stableLocalization) ≅ stableLocalization ⋙ e.inverse)

end Expected
end JointGeometry.StableModels.Specs
