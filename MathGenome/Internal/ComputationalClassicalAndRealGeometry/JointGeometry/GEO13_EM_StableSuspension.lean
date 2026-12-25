import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM_StableSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StablePreadditivity
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.EM.Specs
open JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs

universe u

namespace JointGeometry.EM.StableSuspension

private def suspensionStages (A : ℕ → BasedSpace.{u})
    (e : ∀ k, suspension (A k) = A (k + 1)) : Spectrum.{u} :=
  ⟨A, fun k => e k ▸ BasedMap.id (suspension (A k))⟩

private theorem suspensionStages_congr {A B : ℕ → BasedSpace.{u}}
    (e : ∀ k, suspension (A k) = A (k + 1))
    (e' : ∀ k, suspension (B k) = B (k + 1)) (h : A = B) :
    suspensionStages A e = suspensionStages B e' := by
  cases h
  rfl

private theorem forward_free (X : BasedSpace.{u}) :
    suspensionSpectrum (suspension X) = forwardShift (suspensionSpectrum X) := by
  change suspensionStages _ (fun _ => rfl) = suspensionStages _ (fun _ => rfl)
  apply suspensionStages_congr
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg suspension ih

private theorem source_eq {X Y : BasedCW.{u}}
    (h : Y.toBasedSpace = suspension X.toBasedSpace) :
    convenientSuspensionSpectrum Y = forwardShiftFunctor.obj (convenientSuspensionSpectrum X) := by
  apply ObjectProperty.FullSubcategory.ext
  exact (congrArg suspensionSpectrum h).trans (forward_free X.toBasedSpace)

private theorem target_eq (E : ConvenientSpectrum.{u}) (n : ℕ) :
    forwardShiftFunctor.obj (convenientShift (n : ℤ) E) = convenientShift ((n : ℤ) + 1) E := by
  apply ObjectProperty.FullSubcategory.ext
  change forwardShift (forwardShift^[n] E.obj) = forwardShift^[n + 1] E.obj
  rw [Function.iterate_succ_apply']

private theorem iterate_structure (E : Spectrum.{u}) (n k : ℕ) :
    HEq ((forwardShift^[n] E).structureMap k) (E.structureMap (k + n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change HEq ((forwardShift^[n] E).structureMap (k + 1)) (E.structureMap (k + (n + 1)))
    have hk : k + 1 + n = k + (n + 1) := by omega
    rw [← hk]
    exact ih (k + 1)

private theorem shift_structure (D : Family.{u}) (n : ℕ) :
    HEq ((convenientShift (n : ℤ) (spectrum D)).obj.structureMap 0) (D.sigma n) := by
  exact (iterate_structure (spectrum D).obj n 0).trans
    (Eq.rec (motive := fun k _ =>
      HEq ((spectrum D).obj.structureMap (0 + n)) ((spectrum D).obj.structureMap k))
      HEq.rfl (Nat.zero_add n))

private theorem comp_suspMap_heq {A B C A' B' C' : BasedSpace.{u}}
    (ha : A = A') (hb : B = B') (hc : C = C')
    {f : BasedMap A B} {f' : BasedMap A' B'}
    {g : BasedMap (suspension B) C} {g' : BasedMap (suspension B') C'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (g.comp (suspMap f)) (g'.comp (suspMap f')) := by
  subst A'
  subst B'
  subst C'
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

private theorem comp_source_transport {A B C E : BasedSpace.{u}}
    (h : A = B) (f : BasedMap B C) (g : BasedMap C E) :
    HEq (g.comp (h ▸ f)) (g.comp f) := by
  cases h
  rfl

private theorem level_zero_transport {A A' B B' : ConvenientSpectrum.{u}}
    (a : A' = A) (b : B = B') (f : A ⟶ B) :
    HEq ((eqToHom a ≫ f ≫ eqToHom b).hom.level 0) (f.hom.level 0) := by
  subst A'
  subst B'
  simp

private def strictRepresentative (D : Family.{u}) (X : BasedCW.{u}) (n : ℕ)
    (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace) :
    convenientSuspensionSpectrum X ⟶ convenientShift (n : ℤ) (spectrum D) :=
  ⟨suspensionSpectrumExtension ((stage_zero_shift_nat D n).symm ▸ f)⟩

private theorem shift_strictRepresentative (D : Family.{u}) {X Y : BasedCW.{u}}
    (h : Y.toBasedSpace = suspension X.toBasedSpace) (n : ℕ)
    (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace) :
    eqToHom (source_eq h) ≫ forwardShiftFunctor.map (strictRepresentative D X n f) ≫
        eqToHom (target_eq (spectrum D) n) =
      strictRepresentative D Y (n + 1) ((D.sigma n).comp (h ▸ suspMap f)) := by
  apply ObjectProperty.hom_ext convenientStages
  rw [← JointGeometry.StableModels.extension_of_level_zero
    ((eqToHom (source_eq h) ≫ forwardShiftFunctor.map (strictRepresentative D X n f) ≫
      eqToHom (target_eq (spectrum D) n)).hom)]
  apply congrArg (suspensionSpectrumExtension (X := Y.toBasedSpace))
  apply eq_of_heq
  refine (level_zero_transport (source_eq h) (target_eq (spectrum D) n) _).trans ?_
  have hc : (convenientShift (n : ℤ) (spectrum D)).obj.stage 1 = (D.K (n + 1)).toBasedSpace :=
    (congrArg (fun T : ConvenientSpectrum.{u} => T.obj.stage 0)
      (target_eq (spectrum D) n)).trans (stage_zero_shift_nat D (n + 1))
  have hs := comp_suspMap_heq rfl (stage_zero_shift_nat D n) hc
    (eqRec_heq (stage_zero_shift_nat D n).symm f) (shift_structure D n)
  exact hs.trans (((eqRec_heq (stage_zero_shift_nat D (n + 1)).symm
    ((D.sigma n).comp (h ▸ suspMap f))).trans
      (comp_source_transport h (suspMap f) (D.sigma n))).symm)

/-- Applying the forward-shift equivalence to localized maps gives stable
suspension, and the strict representatives exhibit its action at each stage. -/
theorem existsAddEquiv : Specs.Expected.existsAddEquiv.{u} := by
  intro P D X Y h n
  let _ : Preadditive stableCategory.{u} := P
  let _ : HasBinaryProducts stableCategory.{u} := SpectrumProducts.stableHasBinaryProducts
  let Q := stableLocalization.{u}
  let e := JointGeometry.StableModels.stableShiftEquivalence.{u}
  let T := forwardShiftFunctor.{u}
  let _ : e.functor.IsEquivalence := inferInstance
  let _ : e.functor.Additive := e.functor.additive_of_preserves_binary_products
  obtain ⟨i⟩ := JointGeometry.StableModels.stableShiftEquivalence_forward.{u}
  let A := convenientSuspensionSpectrum X
  let A' := convenientSuspensionSpectrum Y
  let B := convenientShift (n : ℤ) (spectrum D)
  let B' := convenientShift ((n : ℤ) + 1) (spectrum D)
  let a : Q.obj A' ≅ e.functor.obj (Q.obj A) :=
    Q.mapIso (eqToIso (source_eq h)) ≪≫ i.app A
  let b : e.functor.obj (Q.obj B) ≅ Q.obj B' :=
    (i.app B).symm ≪≫ Q.mapIso (eqToIso (target_eq (spectrum D) n))
  let s : (Q.obj A ⟶ Q.obj B) ≃+ (Q.obj A' ⟶ Q.obj B') :=
    { toEquiv := e.fullyFaithfulFunctor.homEquiv.trans
        ((a.symm.homFromEquiv).trans b.homToEquiv)
      map_add' := by
        intro f g
        change (a.hom ≫ e.functor.map (f + g)) ≫ b.hom =
          (a.hom ≫ e.functor.map f) ≫ b.hom + (a.hom ≫ e.functor.map g) ≫ b.hom
        rw [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp] }
  refine ⟨s, ?_⟩
  intro m hm f
  have hmn : m = n := Int.ofNat.inj hm.symm
  subst m
  let g := strictRepresentative D X n f
  change (a.hom ≫ e.functor.map (Q.map g)) ≫ b.hom =
    Q.map (strictRepresentative D Y (n + 1) ((D.sigma n).comp (h ▸ suspMap f)))
  have hi : Q.map (T.map g) ≫ (i.app B).hom =
      (i.app A).hom ≫ e.functor.map (Q.map g) := i.hom.naturality g
  change ((Q.map (eqToHom (source_eq h)) ≫ (i.app A).hom) ≫ e.functor.map (Q.map g)) ≫
      ((i.app B).inv ≫ Q.map (eqToHom (target_eq (spectrum D) n))) = _
  simp only [Category.assoc, ← hi, Iso.hom_inv_id_assoc, ← Q.map_comp]
  exact congrArg Q.map (shift_strictRepresentative D h n f)

end JointGeometry.EM.StableSuspension
