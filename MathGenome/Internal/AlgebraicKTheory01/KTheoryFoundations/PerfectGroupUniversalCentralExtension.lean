import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.PerfectGroupUniversalCentralExtension
import Batteries.Tactic.OpenPrivate

namespace KTheoryFoundations.PerfectGroupUniversalCentralExtension

open ALG02GroupTheory ALG02GroupTheory.Extensions ALG02GroupTheory.IntegralBar
open ALG02GroupTheory.BarProjectionKernel ALG02GroupTheory.Transgression
open CategoryTheory
open scoped commutatorElement

open private hom_over_eq from
  MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Extensions.UniversalCentral
open private inl_preimage from
  MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Homology.HopfFormula
open private map_tuple_two from
  MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Homology.BarProjectionKernel
open private kernelClass_eq_classOf from
  MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Homology.Transgression

universe u

noncomputable section

variable {R F N E G N' E' G' : Type u}
variable [Group R] [Group F] [Group N] [Group E] [Group G]
variable [Group N'] [Group E'] [Group G']

theorem exists_universal : Spec.ExistsUniversal.{u} := by
  intro G _ h
  exact (UniversalCentral.exists_universal_iff_perfect.{u, 0} G).mpr h

/-- A lift to a central extension kills the commutators with the relators. -/
private def descendPresentation {P : GroupExtension R F G} {S : GroupExtension N E G'}
    (f : ExtensionHom P S) (hS : IsCentralExtension S) :
    CentralPresentation.PresentationGroup P →* E :=
  QuotientGroup.lift _ (f.middle.comp (commutator F).subtype) (by
    have hkill : HopfFormula.denominator P.inl.range ≤ f.middle.ker := by
      apply Subgroup.commutator_le.mpr
      rintro a _ _ ⟨r, rfl⟩
      have hr : f.middle (P.inl r) ∈ Subgroup.center E := by
        apply hS
        exact ⟨f.kernel r, (DFunLike.congr_fun f.inl_comm r).symm⟩
      apply MonoidHom.mem_ker.mpr
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp hr (f.middle a))
    exact fun x hx => hkill hx)

private theorem descendPresentation_over {P : GroupExtension R F G}
    {S : GroupExtension N E G'} (f : ExtensionHom P S) (hS : IsCentralExtension S) :
    S.rightHom.comp (descendPresentation f hS) =
      f.quotient.comp (CentralPresentation.projection P) := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ a => exact DFunLike.congr_fun f.right_comm a.val

theorem lifts_base_maps : Spec.LiftsBaseMaps.{u} := by
  intro N E G N' E' G' _ _ _ _ _ _ S T hS hT b
  let _ := (UniversalCentral.perfect_of_universal.{u, u, u, 0} hS).1
  let _ := (UniversalCentral.perfect_of_universal.{u, u, u, 0} hS).2
  let P := UniversalCentral.Spec.freePresentation G
  have hP := UniversalCentral.presentation_isUniversal.{u, u, u, 0} P
  obtain ⟨e, he, _⟩ :=
    UniversalCentral.universal_comparison.{u, u, u, 0, u, u, 0} hP hS
  obtain ⟨f, hf⟩ := HopfFormula.lift_exists P T b
  let a := (descendPresentation f hT.1).comp e.symm.toMonoidHom
  have ha : T.rightHom.comp a = b.comp S.rightHom := by
    have he' : (CentralPresentation.projection P).comp e.symm.toMonoidHom = S.rightHom := by
      apply MonoidHom.ext
      intro x
      have hx := DFunLike.congr_fun he (e.symm x)
      change S.rightHom (e (e.symm x)) = CentralPresentation.projection P (e.symm x) at hx
      change CentralPresentation.projection P (e.symm x) = S.rightHom x
      simpa only [e.apply_symm_apply] using hx.symm
    change T.rightHom.comp ((descendPresentation f hT.1).comp e.symm.toMonoidHom) = _
    rw [← MonoidHom.comp_assoc, descendPresentation_over, hf, MonoidHom.comp_assoc, he']
  exact ⟨a, ha, fun a' ha' => hom_over_eq hT.1 (ha'.trans ha.symm)⟩

private theorem central_relations_eq_bot (S : GroupExtension N E G) (hS : IsCentralExtension S) :
    pulledBackCommutator S.inl = ⊥ := by
  change (⁅(⊤ : Subgroup E), S.inl.range⁆ : Subgroup E).comap S.inl = ⊥
  rw [Subgroup.commutator_top_left_eq_bot_iff_le_center.mpr hS]
  exact (MonoidHom.ker_eq_bot_iff S.inl).mpr S.inl_injective

private def coinvariantsKernel (S : GroupExtension N E G) (hS : IsCentralExtension S) :
    KernelQuotient S ≃* S.rightHom.ker :=
  (QuotientGroup.quotientMulEquivOfEq (central_relations_eq_bot S hS)).trans
    ((QuotientGroup.quotientBot (G := N)).trans ((MonoidHom.ofInjective S.inl_injective).trans
      (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)))

private theorem coinvariantsKernel_mk (S : GroupExtension N E G) (hS : IsCentralExtension S)
    (n : N) : (coinvariantsKernel S hS (QuotientGroup.mk n)).val = S.inl n := by
  simp [coinvariantsKernel, QuotientGroup.quotientBot]
  rfl

private theorem coinvariantsKernel_natural {S : GroupExtension N E G}
    {T : GroupExtension N' E' G'} (hS : IsCentralExtension S) (hT : IsCentralExtension T)
    (f : ExtensionHom S T) (x : KernelQuotient S) :
    (coinvariantsKernel T hT (quotientMap f x)).val =
      f.middle (coinvariantsKernel S hS x).val := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change (coinvariantsKernel T hT (QuotientGroup.mk (f.kernel x))).val =
      f.middle (coinvariantsKernel S hS (QuotientGroup.mk x)).val
    rw [coinvariantsKernel_mk, coinvariantsKernel_mk]
    exact (DFunLike.congr_fun f.inl_comm x).symm

private def kernelTransgression (S : GroupExtension N E G) (hS : IsCentralExtension S) :
    Multiplicative (homology G 2) →* S.rightHom.ker :=
  (coinvariantsKernel S hS).toMonoidHom.comp (integralTransgression S)

private theorem kernelTransgression_natural {S : GroupExtension N E G}
    {T : GroupExtension N' E' G'} (hS : IsCentralExtension S) (hT : IsCentralExtension T)
    (f : ExtensionHom S T) (x : homology G 2) :
    (kernelTransgression T hT (Multiplicative.ofAdd (homologyMap f.quotient 2 x))).val =
      f.middle (kernelTransgression S hS (Multiplicative.ofAdd x)).val := by
  change (coinvariantsKernel T hT
    (integralTransgression T (Multiplicative.ofAdd (homologyMap f.quotient 2 x)))).val = _
  rw [integralTransgression_natural]
  exact coinvariantsKernel_natural hS hT f _

/-- For a map from a free presentation to a central extension, the map on
relator coinvariants restricts to the descended map on the Hopf quotient. -/
private theorem descended_relator {P : GroupExtension R F G} {S : GroupExtension N E G'}
    (f : ExtensionHom P S) (hS : IsCentralExtension S)
    (z : HopfFormula.PresentationQuotient P.inl.range) :
    (coinvariantsKernel S hS (quotientMap f (HopfFormula.toKernelQuotient P z))).val =
      descendPresentation f hS (CentralPresentation.kernelInclusion P z) := by
  induction z using QuotientGroup.induction_on with
  | _ r =>
    rw [HopfFormula.toKernelQuotient_mk, CentralPresentation.kernelInclusion_mk]
    change (coinvariantsKernel S hS (QuotientGroup.mk (f.kernel
      ((MonoidHom.ofInjective P.inl_injective).symm (Subgroup.inclusion inf_le_left r))))).val =
      f.middle r.val
    rw [coinvariantsKernel_mk]
    exact (DFunLike.congr_fun f.inl_comm _).symm.trans
      (congrArg f.middle (inl_preimage P r))

/-- Compare the actual transgression with Hopf's isomorphism via a lift of
the free presentation. The descended map is the universal comparison. -/
private theorem kernelTransgression_bijective (S : GroupExtension N E G)
    (hS : IsUniversalCentralExtension.{u, u, u, 0} S) :
    Function.Bijective (kernelTransgression S hS.1) := by
  let _ := (UniversalCentral.perfect_of_universal.{u, u, u, 0} hS).2
  let P := UniversalCentral.Spec.freePresentation G
  have hP := UniversalCentral.presentation_isUniversal.{u, u, u, 0} P
  obtain ⟨e, he, _⟩ :=
    UniversalCentral.universal_comparison.{u, u, u, 0, u, u, 0} hP hS
  obtain ⟨f, hf⟩ := HopfFormula.lift_exists P S (MonoidHom.id G)
  have hOver : S.rightHom.comp (descendPresentation f hS.1) =
      CentralPresentation.projection P := by
    rw [descendPresentation_over, hf, MonoidHom.id_comp]
  have ha : descendPresentation f hS.1 = e.toMonoidHom :=
    (hP.2 S hS.1).unique hOver he
  have hKer : (CentralPresentation.projection P).ker.map e.toMonoidHom = S.rightHom.ker := by
    change S.rightHom.comp e.toMonoidHom = CentralPresentation.projection P at he
    rw [← he, ← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective e.surjective]
  let eKer := (e.subgroupMap (CentralPresentation.projection P).ker).trans
    (MulEquiv.subgroupCongr hKer)
  let iso := (CentralPresentation.homologyKernelEquiv P).trans eKer
  suffices heq : (kernelTransgression S hS.1 : Multiplicative (homology G 2) → _) = iso by
    rw [heq]
    exact iso.bijective
  funext x
  apply Subtype.ext
  have h := integralTransgression_natural f x.toAdd
  rw [hf, homologyMap_id, ModuleCat.id_apply] at h
  change integralTransgression S x = quotientMap f (integralTransgression P x) at h
  change (coinvariantsKernel S hS.1 (integralTransgression S x)).val =
    e (CentralPresentation.kernelInclusion P (HopfFormula.hopfEquiv P x))
  rw [h, ← HopfFormula.hopfEquiv_transgression P, descended_relator, ha]
  rfl


/-- The signed boundary on the antisymmetrized bar is `[ba] - [ab]`.
It records the inverse of the lift commutator. -/
private theorem kernelTransgression_commuting (S : GroupExtension N E G)
    (hS : IsCentralExtension S) {g h : G} (c : g * h = h * g)
    (a b : E) (ha : S.rightHom a = g) (hb : S.rightHom b = h) :
    (kernelTransgression S hS (Multiplicative.ofAdd (Spec.commutingBarClass c))).val =
      (a * b * a⁻¹ * b⁻¹)⁻¹ := by
  let z := normalizedBar 2 ![g, h] - normalizedBar 2 ![h, g]
  have hz : barBoundary G 1 z = 0 := by
    calc
      _ = (normalizedChains G).d 2 1 (normalizedBar 2 ![g, h]) -
          (normalizedChains G).d 2 1 (normalizedBar 2 ![h, g]) :=
        map_sub ((normalizedChains G).d 2 1).hom _ _
      _ = 0 := by
        rw [normalizedBar_d_two, normalizedBar_d_two, c]
        abel
  have hclass : HomologicalComplex.homologyMap (normalization G) 2 (Spec.commutingBarClass c) =
      classOf (normalizedChains G) z hz :=
    ModuleCat.hom_inv_apply (normalizationHomologyIso G 2 le_rfl) _
  let x := normalizedBar 2 ![a, b] - normalizedBar 2 ![b, a]
  have hx : (normalizedChainsMap S.rightHom).f 2 x = z := by
    have hab : (normalizedChainsMap S.rightHom).f 2 (normalizedBar 2 ![a, b]) =
        normalizedBar 2 ![g, h] := by
      rw [normalizedChainsMap_bar, map_tuple_two, ha, hb]
    have hba : (normalizedChainsMap S.rightHom).f 2 (normalizedBar 2 ![b, a]) =
        normalizedBar 2 ![h, g] := by
      rw [normalizedChainsMap_bar, map_tuple_two, ha, hb]
    exact (map_sub ((normalizedChainsMap S.rightHom).f 2).hom
      (normalizedBar 2 ![a, b]) (normalizedBar 2 ![b, a])).trans
      (congrArg₂ (fun s t : NormalizedModule G 2 => s - t) hab hba)
  have hrel : b * a * (a * b)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, ha, hb, ← c, mul_inv_cancel]
  obtain ⟨n, hn⟩ := hrel
  have htranslate : S.inl n * (a * b) = b * a := by
    rw [hn, mul_assoc, inv_mul_cancel, mul_one]
  have hbd : liftBoundary S z hz x hx = translateDifference S n (a * b) := by
    apply Subtype.ext
    change barBoundary E 1 x =
      normalizedBar 1 ![S.inl n * (a * b)] - normalizedBar 1 ![a * b]
    calc
      _ = (normalizedChains E).d 2 1 (normalizedBar 2 ![a, b]) -
          (normalizedChains E).d 2 1 (normalizedBar 2 ![b, a]) :=
        map_sub ((normalizedChains E).d 2 1).hom _ _
      _ = _ := by
        rw [normalizedBar_d_two, normalizedBar_d_two, htranslate]
        abel
  have hd := integral_lift_formula S (projection_shortExact S) (homologyEquiv S)
    (Spec.commutingBarClass c) z hz hclass x hx
  change integralTransgression S (Multiplicative.ofAdd (Spec.commutingBarClass c)) = _ at hd
  have hd' : integralTransgression S (Multiplicative.ofAdd (Spec.commutingBarClass c)) =
      homologyEquiv S (Multiplicative.ofAdd (kernelClass S (liftBoundary S z hz x hx))) :=
    hd.trans (congrArg (fun v => homologyEquiv S (Multiplicative.ofAdd v))
      (kernelClass_eq_classOf S _ (liftBoundary_isCycle S (projection_shortExact S) z hz x hx)).symm)
  rw [hbd, homologyEquiv_translate] at hd'
  change (coinvariantsKernel S hS
    (integralTransgression S (Multiplicative.ofAdd (Spec.commutingBarClass c)))).val = _
  rw [hd', coinvariantsKernel_mk, hn]
  group

/-- The kernel identification, with the positive commutator convention of SB01. -/
noncomputable def homologyKernelEquiv (S : GroupExtension N E G)
    (hS : IsUniversalCentralExtension.{u, u, u, 0} S) :
    Multiplicative (homology G 2) ≃* S.rightHom.ker :=
  (MulEquiv.inv _).trans
    (MulEquiv.ofBijective (kernelTransgression S hS.1) (kernelTransgression_bijective S hS))

private theorem homologyKernelEquiv_val (S : GroupExtension N E G)
    (hS : IsUniversalCentralExtension.{u, u, u, 0} S) (x : Multiplicative (homology G 2)) :
    (homologyKernelEquiv S hS x).val = (kernelTransgression S hS.1 x).val⁻¹ := by
  change (kernelTransgression S hS.1 x⁻¹).val = _
  rw [map_inv]
  rfl

theorem signed_kernel_identification : Spec.SignedKernelIdentification.{u} := by
  refine ⟨fun S hS => homologyKernelEquiv S hS, ?_, ?_⟩
  · intro N E G _ _ _ S hS g h c a b ha hb
    rw [homologyKernelEquiv_val, kernelTransgression_commuting S hS.1 c a b ha hb, inv_inv]
  · intro N E G N' E' G' _ _ _ _ _ _ S T hS hT f x
    rw [homologyKernelEquiv_val, homologyKernelEquiv_val,
      kernelTransgression_natural hS.1 hT.1 f x, map_inv]

end

end KTheoryFoundations.PerfectGroupUniversalCentralExtension
