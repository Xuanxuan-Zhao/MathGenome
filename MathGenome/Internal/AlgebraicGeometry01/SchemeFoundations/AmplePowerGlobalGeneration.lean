import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmplePowerGlobalGeneration
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SectionDenominators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Topology.Sets.OpenCover
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.AmplePowerGlobalGeneration

open LineBundleSpecs
open Specs.SchemeFoundations.SectionDenominators (twist advance advance_self advance_succ)
open SchemeFoundations.LineBundles
  (generationCover ampleOpenCoverQuasiSeparated sectionEquiv restrictFrame powerIsLineBundle
    tensorIsLineBundle tensorRestrictIso tensorIso tensorPowerAddIso restrictSection_self
    nonvanishingLe nonvanishingGerm nonvanishingTrivializes nonvanishing_tensor)

open private germ_restrict nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

noncomputable section

variable {X : Scheme.{u}}

set_option maxHeartbeats 400000 in
private def frameGenerators {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) :
    {g : (M.over U).GeneratingSections // IsIso g.π} := by
  let E := Scheme.Modules.overEquiv U
  let c := (Scheme.Modules.overFunctorEquiv U).app M
  let d := (Scheme.Modules.overFunctorEquiv U).app (unit X)
  let i : E.functor.obj (M.over U) ≅ E.functor.obj ((unit X).over U) :=
    c ≪≫ e ≪≫ (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫ d.symm
  let frame := E.fullyFaithfulFunctor.preimageIso i
  let f : SheafOfModules.free (R := X.ringCatSheaf.over U) (PUnit.{u + 1}) ≅ M.over U :=
    coproductUniqueIso (fun _ : PUnit.{u + 1} ↦ SheafOfModules.unit (X.ringCatSheaf.over U))
      ≪≫ frame.symm
  let generators := SheafOfModules.free.generatingSections (R := X.ringCatSheaf.over U)
    (PUnit.{u + 1})
  refine ⟨generators.ofEpi f.hom, ?_⟩
  rw [SheafOfModules.GeneratingSections.ofEpi_π,
    show generators.π = 𝟙 _ from SheafOfModules.free.generatingSections_π _]
  exact (congrArg (fun g : _ ⟶ _ ↦ IsIso g) (Category.id_comp f.hom)).mpr inferInstance

private theorem quasicoherent_of_frames {M : X.Modules}
    (U : X → X.Opens) (cover : IsOpenCover U)
    (e : ∀ x, M.restrict (U x).ι ≅ unit (U x).toScheme) :
    M.IsQuasicoherent := by
  let frames (x : X) : {g : (M.over (U x)).GeneratingSections // IsIso g.π} :=
    frameGenerators (e x)
  let q : SheafOfModules.LocalGeneratorsData.{u} M := {
    I := X
    X := U
    coversTop := (Opens.coversTop_iff X U).mpr cover
    generators := fun x ↦ (frames x).1 }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (frames (show X from x)).1.π
    exact (frames x).2
  exact SheafOfModules.QuasicoherentData.isQuasicoherent.{u, u, u} (M := M)
    (SheafOfModules.LocalGeneratorsData.quasiCoherentData.{u, u, u} q)

private theorem lineBundle_quasicoherent {M : X.Modules} (hM : IsLineBundle M) :
    M.IsQuasicoherent := by
  classical
  choose U hx e using hM
  exact quasicoherent_of_frames U
    (top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩)) (fun x ↦ (e x).some)

private def restrictPowerFrame {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (a : ℕ) :
    (tensorPower M a).restrict U.ι ≅ unit U.toScheme :=
  match a with
  | 0 => Scheme.Modules.restrictUnitIso U.ι
  | n + 1 => tensorRestrictIso U.ι _ M ≪≫
      tensorIso (restrictPowerFrame e n) e ≪≫
      SchemeFoundations.LineBundles.tensorUnitLeft (unit U.toScheme)

private theorem nonvanishing_of_frame {M : X.Modules} {U : X.Opens} (v : Section M U)
    (hv : IsIso (sectionMap v)) : nonvanishing v = U := by
  refine le_antisymm (nonvanishingLe X M U v) (le_sSup ⟨le_rfl, ?_⟩)
  exact (congrArg (fun z : Section M U ↦ IsIso (sectionMap z))
    (restrictSection_self v)).mpr hv

private theorem mem_nonvanishing_restrict {M : X.Modules} (hM : IsLineBundle M)
    {U V : X.Opens} (i : V ⟶ U) (s : Section M U) (x : X) (hx : x ∈ V) :
    x ∈ nonvanishing (restrictSection i s) ↔ x ∈ nonvanishing s := by
  rw [nonvanishingGerm X M hM V _ x hx, nonvanishingGerm X M hM U s x (leOfHom i hx)]
  unfold GermGenerates
  rw [germ_restrict]

private theorem twist_isLineBundle {F M : X.Modules}
    (hF : IsLineBundle F) (hM : IsLineBundle M) (n : ℕ) :
    IsLineBundle (twist F M n) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact tensorIsLineBundle X _ _ ih hM

private theorem mem_nonvanishing_advance {F M : X.Modules} (hF : IsLineBundle F)
    (hM : IsLineBundle M) {U : X.Opens} {t : Section M U} {x : X}
    (ht : x ∈ nonvanishing t) {m n : ℕ} (h : m ≤ n)
    {v : Section (twist F M m) U} (hv : x ∈ nonvanishing v) :
    x ∈ nonvanishing (advance t m n h v) := by
  induction h with
  | refl => simpa only [advance_self] using hv
  | @step n h ih =>
    rw [advance_succ]
    change x ∈ nonvanishing (tensorSection (twist F M n) M U (advance t m n h v) t)
    have he := nonvanishing_tensor (twist_isLineBundle hF hM n) hM (advance t m n h v) t
    exact (congrArg (fun W : X.Opens ↦ x ∈ W) he).mpr ⟨ih, ht⟩

private def twistPowerIso (M : X.Modules) (a r : ℕ) (k : ℕ) :
    twist (tensorPower M a) (tensorPower M r) k ≅ tensorPower M (a + k * r) :=
  match k with
  | 0 => eqToIso (by simp [twist])
  | k + 1 => tensorIso (twistPowerIso M a r k) (Iso.refl _) ≪≫
      tensorPowerAddIso M (a + k * r) r ≪≫ eqToIso (by rw [Nat.succ_mul, Nat.add_assoc])

private theorem eventually_on_chart [CompactSpace X] [QuasiSeparatedSpace X]
    (denominators : Specs.SchemeFoundations.SectionDenominators.Denominators.{u})
    (L : LineBundle X) {r : ℕ} (hr : 0 < r) (s : Section (tensorPower L.val r) ⊤)
    (e : L.val.restrict (nonvanishing s).ι ≅ unit (nonvanishing s).toScheme) :
    ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
      ∃ w : Section (tensorPower L.val m) ⊤, nonvanishing s ≤ nonvanishing w := by
  classical
  let U := nonvanishing s
  let t := restrictSection U.leTop s
  have hp (n : ℕ) : IsLineBundle (tensorPower L.val n) :=
    powerIsLineBundle X L.val L.property (Int.ofNat n)
  have ht : nonvanishing t = U :=
    nonvanishing_of_frame t (nonvanishingTrivializes X _ ⊤ s le_top)
  have hseed (a : Fin r) :
      ∃ (n : ℕ) (w : Section (twist (tensorPower L.val a) (tensorPower L.val r) n) ⊤),
        U ≤ nonvanishing w := by
    let F := tensorPower L.val a
    let f := restrictPowerFrame e a
    let v : Section F U := (sectionEquiv F U).symm f.inv
    have hv : IsIso (sectionMap v) := by
      change IsIso ((sectionEquiv F U) ((sectionEquiv F U).symm f.inv))
      rw [Equiv.apply_symm_apply]
      infer_instance
    obtain ⟨n, w, hw⟩ := (denominators X ⟨tensorPower L.val r, hp r⟩ s F
      (lineBundle_quasicoherent (hp a))).2.1 v
    refine ⟨n, w, fun x hx ↦ ?_⟩
    apply (mem_nonvanishing_restrict (twist_isLineBundle (hp a) (hp r) n) U.leTop w x hx).mp
    rw [hw]
    exact mem_nonvanishing_advance (hp a) (hp r) (ht.symm ▸ hx) (Nat.zero_le n)
      ((nonvanishing_of_frame v hv).symm ▸ hx)
  choose n w hw using hseed
  let N := Finset.univ.sup n
  refine ⟨N * r, fun m hm ↦ ?_⟩
  let a : Fin r := ⟨m % r, Nat.mod_lt m hr⟩
  let k := m / r
  have hnk : n a ≤ k :=
    (Finset.le_sup (f := n) (Finset.mem_univ a)).trans ((Nat.le_div_iff_mul_le hr).mpr hm)
  let v := advance s (n a) k hnk (w a)
  have hdeg : a.val + k * r = m := by
    simpa only [Nat.mul_comm k r] using Nat.mod_add_div m r
  let i := twistPowerIso L.val a r k ≪≫ eqToIso (congrArg (tensorPower L.val) hdeg)
  refine ⟨i.hom.app ⊤ v, ?_⟩
  intro x hx
  have hi := nonvanishing_iso (twist_isLineBundle (hp a) (hp r) k) (hp m) i v
  exact (congrArg (fun W : X.Opens ↦ x ∈ W) hi).mpr
    (mem_nonvanishing_advance (hp a) (hp r) hx hnk (hw a hx))

/-- The denominator extension for twists implies finite global generation in all
sufficiently large degrees. The ample basis gives charts trivializing the line bundle,
so each residue power needs just one local frame per chart. -/
theorem eventualGlobalGeneration_conditional
    (denominators : Specs.SchemeFoundations.SectionDenominators.Denominators.{u}) :
    Specs.SchemeFoundations.AmplePowerGlobalGeneration.EventualGlobalGeneration.{u} := by
  classical
  intro X _ L hL
  have hcharts (x : X) : ∃ (U : X.Opens), U ∈ ampleOpens L.val ∧ x ∈ U ∧
      Nonempty (L.val.restrict U.ι ≅ unit U.toScheme) := by
    obtain ⟨V, hxV, ⟨e⟩⟩ := L.property x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := hL.exists_subset_of_mem_open hxV V.isOpen
    exact ⟨U, hU, hxU, ⟨restrictFrame hUV e⟩⟩
  choose U hU hxU hf using hcharts
  let _ : QuasiSeparatedSpace X := ampleOpenCoverQuasiSeparated X L
    (fun x ↦ ⟨U x, hU x, hxU x⟩)
  have hbound (x : X) : ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
      ∃ w : Section (tensorPower L.val m) ⊤, U x ≤ nonvanishing w := by
    obtain ⟨_, r, hr, s, hs⟩ := hU x
    have e : Nonempty (L.val.restrict (nonvanishing s).ι ≅ unit (nonvanishing s).toScheme) :=
      hs.symm ▸ hf x
    simpa only [hs] using eventually_on_chart denominators L hr s e.some
  choose B hB using hbound
  have hcov : IsOpenCover U :=
    top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩)
  obtain ⟨c, hc⟩ := hcov.exists_finite_of_compactSpace
  refine ⟨max 1 (c.sup B), le_max_left _ _, fun m hm ↦ ?_⟩
  have hmc (i : c) : B i ≤ m :=
    (Finset.le_sup (f := B) i.property).trans ((le_max_right 1 _).trans hm)
  choose w hw using fun i : c ↦ hB i m (hmc i)
  let p : ULift.{u} (Fin (Fintype.card ↥c)) ≃ ↥c :=
    Equiv.ulift.trans (Fintype.equivFin ↥c).symm
  let Lm : LineBundle X :=
    ⟨tensorPower L.val m, powerIsLineBundle X L.val L.property (Int.ofNat m)⟩
  refine ⟨Fintype.card ↥c, w ∘ p, (generationCover X Lm _ _).2 ?_⟩
  refine top_unique (fun x _ ↦ Opens.mem_iSup.mpr ?_)
  obtain ⟨i, hi⟩ := hc.exists_mem x
  exact ⟨p.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hw i hi⟩

end

end SchemeFoundations.AmplePowerGlobalGeneration

universe v8_closure_972b409ed89fbf43_u0
theorem _root_.«SchemeFoundations».«AmplePowerGlobalGeneration».«eventualGlobalGeneration» : _root_.«Specs».«SchemeFoundations».«AmplePowerGlobalGeneration».«EventualGlobalGeneration».{v8_closure_972b409ed89fbf43_u0} :=
  @_root_.«SchemeFoundations».«AmplePowerGlobalGeneration».«eventualGlobalGeneration_conditional».{v8_closure_972b409ed89fbf43_u0} (@_root_.«SchemeFoundations».«SectionDenominators».«denominators».{v8_closure_972b409ed89fbf43_u0})
