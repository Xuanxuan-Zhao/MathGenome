import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalGeneration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalSuccessors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA11
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Nakayama
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open Scheme.Modules (pullbackPushforwardAdjunction pushforward)
open SchemeFoundations.LineBundleSpecs (unit GloballyGenerated)
open Specs.SchemeFoundations.AffineBaseChangeTensorSections (baseSection)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (multiply)
open SchemeFoundations.DerivedSchemeSections (sections)
open GeoVolumeTwo.ExceptionalDual
universe u
noncomputable section
namespace GeoVolumeTwo.SURA11
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open private closed_pullback_coherent coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private generates_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open SchemeFoundations.CoherentModules (coherent_kernel_cokernel closed_pushforward_coherent)

variable {A : CommRingCat.{u}} [IsLocalRing A] {X Y : Scheme.{u}}
  {p : X ⟶ Spec A} {i : Y ⟶ X} {q : Y ⟶ Spec (.of (ResidueField A))}
  (sq : IsPullback i q p (point A)) [IsClosedImmersion i]
  {F G : X.Modules}

abbrev red (i : Y ⟶ X) (F : X.Modules) := (pullbackPushforwardAdjunction i).unit.app F
abbrev reduced (i : Y ⟶ X) (F : X.Modules) :=
  (pushforward i).obj ((Scheme.Modules.pullback i).obj F)

include sq in
lemma reduction [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Module A Γ(F,U) := Module.compHom _ (baseSection p U).hom
    Function.Surjective ((red i F).app U) ∧
    ∀ x : Γ(F,U), (red i F).app U x = 0 ↔
      x ∈ maximalIdeal A • (⊤ : Submodule A Γ(F,U)) := by
  let : Module A Γ(F,U) := Module.compHom _ (baseSection p U).hom
  obtain ⟨e,he⟩ := SchemeFoundations.AffineBaseChangeTensorSections.baseChangeSections
    (φ := CommRingCat.ofHom (residue A)) sq hU F inferInstance
  let t := TensorProduct.quotTensorEquivQuotSMul Γ(F,U) (maximalIdeal A)
  let b := e.trans t.toAddEquiv
  have hb (x : Γ(F,U)) : b ((red i F).app U x) = Submodule.Quotient.mk x := by
    have h := he 1 x
    rw [map_one, one_smul] at h
    exact (congrArg t h).trans (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ _)
  constructor
  · intro y
    obtain ⟨x,hx⟩ := Submodule.mkQ_surjective _ (b y)
    exact ⟨x,b.injective ((hb x).trans hx)⟩
  · intro x
    rw [← b.map_eq_zero_iff, hb, Submodule.Quotient.mk_eq_zero]

lemma onAffines {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ x, f.app U x = g.app U x) : f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply N.isSheaf.section_ext
  intro x hx
  obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨V,hVU,hxV,(PresheafOfModules.naturality_apply f.val (homOfLE hVU).op s).symm.trans
    ((h V hV _).trans (PresheafOfModules.naturality_apply g.val (homOfLE hVU).op s))⟩

include sq in
lemma redEpi [F.IsQuasicoherent] : Epi (red i F) where
  left_cancellation g k h := by
    apply onAffines
    intro U hU y
    obtain ⟨x,rfl⟩ := (reduction sq (F := F) hU).1 y
    exact congrArg (fun t : F ⟶ _ => t.app U x) h

include sq in
lemma scalarZero [F.IsQuasicoherent] (a : A) (ha : a ∈ maximalIdeal A) :
    multiply (Over.mk p) a F ≫ red i F = 0 := by
  apply onAffines
  intro U hU x
  let : Module A Γ(F,U) := Module.compHom _ (baseSection p U).hom
  exact (reduction sq (F := F) hU).2 (a • x) |>.mpr (Submodule.smul_mem_smul ha trivial)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

include sq in
/-- Present the kernel of reduction by finitely many scalar multiplications. -/
lemma kernelPresentation [F.IsQuasicoherent] [IsNoetherianRing A] :
    ∃ (n : ℕ) (a : Fin n → A) (b : biproduct (fun _ : Fin n => F) ⟶ kernel (red i F)),
      Epi b ∧ ∀ j, a j ∈ maximalIdeal A ∧
        biproduct.ι _ j ≫ b ≫ kernel.ι (red i F) = multiply (Over.mk p) (a j) F := by
  obtain ⟨n,a,ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (maximalIdeal A))
  have hm (j) : a j ∈ maximalIdeal A := ha ▸ Submodule.subset_span (Set.mem_range_self j)
  let R := red i F
  let D := fun _ : Fin n => F
  let b := biproduct.desc (f := D) fun j =>
    kernel.lift R (multiply (Over.mk p) (a j) F) (scalarZero sq _ (hm j))
  have hb (j) : biproduct.ι D j ≫ b ≫ kernel.ι R = multiply (Over.mk p) (a j) F := by
    simp [b]
  refine ⟨n,a,b,?_,fun j => ⟨hm j,hb j⟩⟩
  have : Epi R := redEpi sq
  let c := cokernel.π (b ≫ kernel.ι R)
  have hc : kernel.ι R ≫ c = 0 := by
    apply onAffines
    intro U hU z
    let : Module A Γ(F,U) := Module.compHom _ (baseSection p U).hom
    let : Module A Γ(cokernel (b ≫ kernel.ι R),U) := Module.compHom _ (baseSection p U).hom
    let l : Γ(F,U) →ₗ[A] Γ(cokernel (b ≫ kernel.ι R),U) :=
      { toFun := fun x => c.app U x
        map_add' := fun x y => map_add (c.app U).hom x y
        map_smul' := fun r x => Scheme.Modules.Hom.app_smul c (baseSection p U r) x }
    have hle : maximalIdeal A • (⊤ : Submodule A Γ(F,U)) ≤ l.ker := by
      apply Submodule.smul_le.mpr
      intro r hr x _
      rw [← ha] at hr
      have hsub : Submodule.span A (Set.range a) ≤
          (l.comp (LinearMap.toSpanSingleton A Γ(F,U) x)).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        have h : multiply (Over.mk p) (a j) F ≫ c = 0 := by
          rw [← hb, Category.assoc, cokernel.condition, comp_zero]
        exact congrArg (fun t : F ⟶ _ => t.app U x) h
      exact hsub hr
    exact hle (((reduction sq (F := F) hU).2 ((kernel.ι R).app U z)).mp
      (congrArg (fun t : kernel R ⟶ _ => t.app U z) (kernel.condition R)))
  constructor
  intro Z g k hg
  let t := pushout (kernel.ι R) (g-k)
  let u : F ⟶ t := pushout.inl _ _
  let v : Z ⟶ t := pushout.inr _ _
  have hv : Mono v := by unfold v; infer_instance
  have he : kernel.ι R ≫ u = (g-k) ≫ v := pushout.condition
  have hz : (b ≫ kernel.ι R) ≫ u = 0 := by
    rw [Category.assoc,he,← Category.assoc,Preadditive.comp_sub,hg,sub_self,zero_comp]
  apply sub_eq_zero.mp
  apply (cancel_mono v).mp
  rw [← he,zero_comp,← cokernel.π_desc _ u hz,← Category.assoc,hc,zero_comp]

open private affine_span_of_generates finite_global_generators from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators

lemma pushGen [IsLocallyNoetherian X] [IsProper q] {M : Y.Modules}
    (hM : IsCoherent M) (hg : GloballyGenerated M)
    (hf : Module.Finite (ResidueField A) ((baseCohomology q ⊤ 0).obj M)) :
    GloballyGenerated ((pushforward i).obj M) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian i
  have := coherent_isQuasicoherent hM
  obtain ⟨n,s,hs⟩ := finite_global_generators q hg hf
  apply (generates_iff _).mpr
  intro Z f g he
  apply onAffines
  intro U hU x
  let V := i ⁻¹ᵁ U
  have ht := affine_span_of_generates _ hs (hU.preimage i)
  change Γ(M,V) at x
  have hx : x ∈ Submodule.span Γ(Y,V) (Set.range fun j : ULift.{u} (Fin (n+1)) =>
      (SchemeFoundations.LineBundleSpecs.restrictSection V.leTop (s j.down))) := by
    erw [ht]
    trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact (PresheafOfModules.naturality_apply f.val U.leTop.op (s j.down)).trans
      ((congrArg _ (he (s j.down))).trans
        (PresheafOfModules.naturality_apply g.val U.leTop.op (s j.down)).symm)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx =>
    obtain ⟨b,rfl⟩ := i.app_surjective U hU a
    exact (Scheme.Modules.Hom.app_smul f b x).trans
      ((congrArg (b • ·) hx).trans (Scheme.Modules.Hom.app_smul g b x).symm)

open private globallyGenerated_of_epi globallyGenerated_biproduct from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private closed_pushforward_epi from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

include sq in
lemma kernelGen [IsNoetherianRing A] [F.IsQuasicoherent]
    (hg : GloballyGenerated (reduced i F)) :
    GloballyGenerated (reduced i (kernel (red i F))) := by
  obtain ⟨n,a,b,hb,_⟩ := kernelPresentation sq (F := F)
  let T := Scheme.Modules.pullback i ⋙ pushforward i
  have he : Epi (T.map b) := closed_pushforward_epi i ((Scheme.Modules.pullback i).map b)
  apply globallyGenerated_of_epi (T.map b)
  let e := T.mapBiproduct (fun _ : Fin n => F)
  exact globallyGenerated_of_epi e.inv (globallyGenerated_biproduct _ (fun _ => hg))


variable [IsNoetherianRing A] [IsAlgClosed (ResidueField A)] [IsLocallyNoetherian X]
  [IsProper p]
  (hp : ClassicallyProjective p) (hd : schemeDimension (p.fiber (closedPoint A)) ≤ 1)
  (ho : Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X)))

lemma redCoh (i : Y ⟶ X) [IsClosedImmersion i] (hf : IsCoherent F) :
    IsCoherent (reduced i F) :=
  closed_pushforward_coherent i _ (closed_pullback_coherent i F hf)

include sq hp hd ho in
/-- Multiplication by generators of the maximal ideal surjects onto the kernel.
Since H² vanishes, the resulting map on H¹ is still surjective. -/
lemma firstZero (hf : IsCoherent F) (hg : GloballyGenerated (reduced i F)) :
    Subsingleton ((baseCohomology p ⊤ 1).obj F) := by
  let H := baseCohomology p ⊤ 1
  have := coherent_isQuasicoherent hf
  have := redEpi sq (F := F)
  let r := red i F
  let S := ShortComplex.mk (kernel.ι r) r (kernel.condition r)
  have hs : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel r) }
  obtain ⟨_,he⟩ := ZCoh.boundaries.1.2.2 p ⊤
  have : H.Additive := he.additive 1
  have hv : Subsingleton (H.obj (reduced i F)) :=
    ModelVanishing.first p hp hd ho _ (redCoh i hf) hg
  have hι : Epi (H.map (kernel.ι r)) :=
    (he.exact₂ hs 1).exact.epi_f ((ModuleCat.isZero_iff_subsingleton.mpr hv).eq_of_tgt _ _)
  obtain ⟨n,a,b,hb,ha⟩ := kernelPresentation sq (F := F)
  let D := fun _ : Fin n => F
  have hk := (coherent_kernel_cokernel r hf (redCoh i hf)).1
  have hc := (coherent_kernel_cokernel b
    (SchemeFoundations.FiniteTwistPresentations.biproduct_coherent D (fun _ => hf)) hk).1
  let T := ShortComplex.mk (kernel.ι b) b (kernel.condition b)
  have ht : T.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel b) }
  have hz : Subsingleton ((baseCohomology p ⊤ 2).obj (kernel b)) :=
    ModelVanishing.higher p hp hd _ hc 2 le_rfl
  have hbe : Epi (H.map b) :=
    (he.exact₃ ht 1).exact.epi_f ((ModuleCat.isZero_iff_subsingleton.mpr hz).eq_of_tgt _ _)
  let N := maximalIdeal A • (⊤ : Submodule A (H.obj F))
  let l := ModuleCat.ofHom N.mkQ
  have hl : H.map b ≫ H.map (kernel.ι r) ≫ l = 0 := by
    apply (isColimitOfPreserves H (biproduct.isColimit D)).hom_ext
    intro j
    change H.map (biproduct.ι D j.as) ≫ _ = H.map (biproduct.ι D j.as) ≫ 0
    rw [← Category.assoc,← Category.assoc,← H.map_comp,← H.map_comp,
      Category.assoc,(ha j.as).2,comp_zero]
    change (baseCohomology p ⊤ 1).map _ ≫ l = 0
    rw [ZCoh.scalarAction]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero N).mpr
      (Submodule.smul_mem_smul (ha j.as).1 (Submodule.mem_top (x := x)))
  have hl' : l = 0 := by
    apply (cancel_epi (H.map (kernel.ι r))).mp
    apply (cancel_epi (H.map b)).mp
    rw [hl,comp_zero,comp_zero]
  have hle : (⊤ : Submodule A (H.obj F)) ≤ N := by
    intro x _
    exact (Submodule.Quotient.mk_eq_zero N).mp (congrArg (fun t => ModuleCat.Hom.hom t x) hl')
  have : Module.Finite A (H.obj F) := (ProperCoh.affineFiniteness p F hf 1).1
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _
    Module.Finite.fg_top hle (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  have h : x - y ∈ (⊤ : Submodule A (H.obj F)) := trivial
  rw [hbot] at h
  exact h

include sq hp hd ho in
lemma liftSections (hf : IsCoherent F) (hg : GloballyGenerated (reduced i F)) :
    Function.Surjective ((red i F).app ⊤) := by
  have := coherent_isQuasicoherent hf
  have := redEpi sq (F := F)
  let r := red i F
  have hk := (coherent_kernel_cokernel r hf (redCoh i hf)).1
  have hv := firstZero sq hp hd ho hk (kernelGen sq hg)
  let S := ShortComplex.mk (kernel.ι r) r (kernel.condition r)
  have hs : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel r) }
  obtain ⟨_,he⟩ := ZCoh.boundaries.1.2.2 p ⊤
  have h : Epi ((baseCohomology p ⊤ 0).map r) :=
    (he.exact₃ hs 0).exact.epi_f ((ModuleCat.isZero_iff_subsingleton.mpr hv).eq_of_tgt _ _)
  obtain ⟨e,_⟩ := ZCoh.degreeZero.2 p ⊤
  have hepi : Epi ((sections ⊤ ⋙ SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤).map r) :=
    epi_of_epi_fac (e.hom.naturality r).symm
  have sur := (ModuleCat.epi_iff_surjective _).mp hepi
  exact sur

open SchemeFoundations.LineBundleSpecs (restrictSection)
open scoped Pointwise

include sq in
omit [IsClosedImmersion i] [IsNoetherianRing A] [IsAlgClosed (ResidueField A)] [IsLocallyNoetherian X] [IsProper p] in
lemma baseKill (U : X.Opens) (a : A) (ha : a ∈ maximalIdeal A) :
    i.app U (baseSection p U a) = 0 := by
  have he : (Scheme.ΓSpecIso A).inv ≫ p.appTop ≫ i.appTop =
      CommRingCat.ofHom (residue A) ≫ (Scheme.ΓSpecIso (.of (ResidueField A))).inv ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop,sq.w,Scheme.Hom.comp_appTop,point,
      ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
  have hz : i.app ⊤ (p.appTop ((Scheme.ΓSpecIso A).inv a)) = 0 := by
    change ((Scheme.ΓSpecIso A).inv ≫ p.appTop ≫ i.appTop) a = 0
    rw [he]
    have h : residue A a = 0 := by
      change a ∈ RingHom.ker (residue A)
      rwa [ker_residue]
    change q.appTop ((Scheme.ΓSpecIso (.of (ResidueField A))).inv (residue A a)) = 0
    rw [h,map_zero,map_zero]
  change i.app U (X.presheaf.map U.leTop.op (p.appTop ((Scheme.ΓSpecIso A).inv a))) = 0
  rw [← CommRingCat.comp_apply,i.naturality,CommRingCat.comp_apply,hz,map_zero]

lemma extendSmul {R T M : Type u} [CommRing R] [CommRing T]
    [AddCommGroup M] [Module T M] (φ : R →+* T) (J : Ideal R) (I : Ideal T)
    (h : ∀ a ∈ J, φ a ∈ I) (x : M) :
    letI := Module.compHom M φ
    x ∈ J • (⊤ : Submodule R M) → x ∈ I • (⊤ : Submodule T M) := by
  let : Module R M := Module.compHom M φ
  let N := I • (⊤ : Submodule T M)
  let P : Submodule R M :=
    { N.toAddSubmonoid with smul_mem' := fun c _ h => N.smul_mem (φ c) h }
  have hle : J • (⊤ : Submodule R M) ≤ P := by
    apply Submodule.smul_le.mpr
    intro a ha z _
    change φ a • z ∈ I • (⊤ : Submodule T M)
    exact Submodule.smul_mem_smul (h a ha) trivial
  exact fun hx => hle hx

include sq in
omit [IsAlgClosed (ResidueField A)] in
/-- Agreement on lifted sections implies agreement after multiplication by
a function restricting to one along the fibre. -/
lemma determinant (hf : IsCoherent F) (hg : GloballyGenerated (reduced i F))
    (hl : Function.Surjective ((red i F).app ⊤))
    (f g : F ⟶ G) (he : ∀ s, f.app ⊤ s = g.app ⊤ s)
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ a : Γ(X,U), i.app U a = 1 ∧ ∀ x, a • f.app U x = a • g.app U x := by
  have := coherent_isQuasicoherent hf
  have hc := redCoh i hf
  have := coherent_isQuasicoherent hc
  obtain ⟨n,s,hs⟩ := finite_global_generators p hg (ProperCoh.affineFiniteness p _ hc 0).1
  have ht := affine_span_of_generates _ hs hU
  let K : Submodule Γ(X,U) Γ(F,U) := LinearMap.ker ((f.val.app (.op U)).hom - (g.val.app (.op U)).hom)
  let l : Γ(F,U) →ₗ[Γ(X,U)] Γ(reduced i F,U) := ((red i F).val.app (.op U)).hom
  have him : K.map l = ⊤ := by
    apply top_unique
    rw [← ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨v,hv⟩ := hl (s j.down)
    refine ⟨restrictSection U.leTop v, sub_eq_zero.mpr ?_,?_⟩
    · exact (PresheafOfModules.naturality_apply f.val U.leTop.op v).trans
        ((congrArg _ (he v)).trans (PresheafOfModules.naturality_apply g.val U.leTop.op v).symm)
    · change l (restrictSection U.leTop v) = restrictSection U.leTop (s j.down)
      rw [← hv]
      exact PresheafOfModules.naturality_apply (red i F).val U.leTop.op v
  let I : Ideal Γ(X,U) := RingHom.ker (i.app U).hom
  have hle : (⊤ : Submodule Γ(X,U) Γ(F,U)) ≤ K ⊔ I • (⊤ : Submodule Γ(X,U) Γ(F,U)) := by
    intro x _
    have hx : l x ∈ K.map l := him.symm ▸ Submodule.mem_top
    obtain ⟨y,hy,hyx⟩ := hx
    refine Submodule.mem_sup.mpr ⟨y,hy,x-y,?_,add_sub_cancel _ _⟩
    let : Module A Γ(F,U) := Module.compHom _ (baseSection p U).hom
    have hm : x-y ∈ maximalIdeal A • (⊤ : Submodule A Γ(F,U)) := by
      apply ((reduction sq (F := F) hU).2 _).mp
      change l (x-y) = 0
      rw [map_sub,hyx,sub_self]
    exact extendSmul (baseSection p U).hom (maximalIdeal A) I
      (fun a ha => baseKill sq U a ha) (x-y) hm
  have : Module.Finite Γ(X,U) Γ(F,U) :=
    (((SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections X F).mp hf) U hU).2
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl hle
  change i.app U (a-1) = 0 at ha
  rw [map_sub,map_one,sub_eq_zero] at ha
  refine ⟨a,ha,fun x => ?_⟩
  rw [← Scheme.Modules.Hom.app_smul,← Scheme.Modules.Hom.app_smul]
  exact sub_eq_zero.mp (ha' (Submodule.smul_mem_pointwise_smul x a _ Submodule.mem_top))

open SchemeFoundations.LineBundleSpecs (HomOn)
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction

lemma cancelNear [F.IsQuasicoherent] (f g : F ⟶ G)
    (U : X.Opens) (hU : IsAffineOpen U) (a : Γ(X,U))
    (ha : ∀ x, a • f.app U x = a • g.app U x)
    (V : X.Opens) (hV : V ≤ X.basicOpen a) (x : Γ(F,V)) :
    f.app V x = g.app V x := by
  let t (k : F ⟶ G) := a • HomOn.restrict U.leTop (globalHomEquiv F G k)
  have ht : t f = t g := by
    apply chartExt U hU.fromSpec U (by rw [Scheme.Hom.image_top_eq_opensRange,
      hU.opensRange_fromSpec])
    intro z
    change X.presheaf.map (𝟙 U).op a • f.app U z =
      X.presheaf.map (𝟙 U).op a • g.app U z
    simpa using ha z
  let j := homOfLE (hV.trans (X.basicOpen_le a))
  have hu : IsUnit (X.presheaf.map j.op a) := by
    have h := (X.toRingedSpace.isUnit_res_basicOpen a).map
      (X.presheaf.map (homOfLE hV).op).hom
    change IsUnit (X.presheaf.map _ (X.presheaf.map _ a)) at h
    rw [← CommRingCat.comp_apply,← Functor.map_comp] at h
    exact h
  apply hu.smul_left_cancel.mp
  exact congrArg (fun w : HomOn F G U => w.val.apply (Over.mk j) x) ht

include sq hp hd ho in
/-- Properness lets every point specialize to the closed fibre. -/
lemma fullGeneration (hr : ∀ x, p x = closedPoint A → x ∈ Set.range i)
    (hf : IsCoherent F) (hg : GloballyGenerated (reduced i F)) :
    GloballyGenerated F := by
  have := coherent_isQuasicoherent hf
  have hl := liftSections sq hp hd ho hf hg
  apply (generates_iff _).mpr
  intro G f g he
  apply RationalSections.localExt
  intro W x hx
  have hc := (specializes_closedPoint (p x)).mem_closed
    (p.isClosedMap (closure {x}) isClosed_closure)
    (show p x ∈ p '' closure {x} from ⟨x,subset_closure (Set.mem_singleton _),rfl⟩)
  obtain ⟨y,hy,hpy⟩ := hc
  obtain ⟨z,rfl⟩ := hr y hpy
  obtain ⟨U,hU,hyU,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show i z ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨a,ha,ha'⟩ := determinant sq hf hg hl f g he U hU
  have hz : i z ∈ X.basicOpen a := by
    change z ∈ i ⁻¹ᵁ X.basicOpen a
    rw [Scheme.preimage_basicOpen,ha,Scheme.basicOpen_one]
    exact hyU
  have hx' : x ∈ X.basicOpen a := (specializes_iff_mem_closure.mpr hy).mem_open
    (X.basicOpen a).isOpen hz
  obtain ⟨V,hV,hxV,hVW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ W ⊓ X.basicOpen a from ⟨hx,hx'⟩)
  exact ⟨⟨V,hV⟩,hVW.trans inf_le_left,hxV,cancelNear f g U hU a ha' V (hVW.trans inf_le_right)⟩

omit [IsLocalRing A] [IsNoetherianRing A] [IsAlgClosed (ResidueField A)] [IsLocallyNoetherian X] in
lemma evaluationEpi (p : X ⟶ Spec A) (V : (Spec A).Modules)
    (e : V ≅ (pushforward p).obj F) (hg : GloballyGenerated F) :
    Epi (((pullbackPushforwardAdjunction p).homEquiv V F).symm e.hom) := by
  let adj := pullbackPushforwardAdjunction p
  let u := (adj.homEquiv V F).symm e.hom
  constructor
  intro Z f g he
  have h : e.hom ≫ (pushforward p).map f = e.hom ≫ (pushforward p).map g := by
    simpa only [adj,Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply] using
      congrArg (adj.homEquiv V Z) he
  have h' := (cancel_epi e.hom).mp h
  apply (generates_iff (fun s : Γ(F,⊤) => s)).mp hg
  intro s
  exact congrArg (fun k : (pushforward p).obj F ⟶ _ => k.app ⊤ s) h'

open private tensorRight tensorRightComp tensorRightCongr tensorRightUnit from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open SchemeFoundations.LineBundleSpecs (IsLineBundle dual)

omit [IsLocallyNoetherian X] in
lemma untwist {D M : X.Modules} (hm : IsLineBundle M)
    (e : D ≅ SchemeFoundations.LineBundleSpecs.tensor F (dual M))
    (hg : GloballyGenerated (SchemeFoundations.LineBundleSpecs.tensor D M)) :
    GloballyGenerated F := by
  obtain ⟨v,_,hv⟩ := SchemeFoundations.LineBundles.dualEvaluation X M hm
  let t := tensorRightComp (dual M) M ≪≫ tensorRightCongr (asIso v) ≪≫ tensorRightUnit X
  exact globallyGenerated_of_epi (((tensorRight M).mapIso e ≪≫ t.app F).hom) hg

/-- SUR-A11. The lifting step uses Nakayama on first cohomology over the local base. -/
theorem result : Specs.GeoVolumeTwo.SURA11.result.{u} := by
  intro A _ _ _ _ _ hd hn hs hr
  obtain ⟨_,_,_,_,hm,hsec,hcoh,hgr⟩ := RationalBlowup.result A hd hs hr
  refine ⟨hm,RationalSuccessors.result A hd hs hr,hsec,hgr,?_⟩
  obtain ⟨S,hS,alg,ha,d,N,M,j,W,D,hdS,hle,he,hW,hD,⟨e,_⟩,hi,hext,hL,⟨adj⟩,ht⟩ :=
    ExceptionalDual.result A hd hs hr
  refine ⟨S,hS,alg,ha,d,N,M,j,W,D,hdS,hle,he,hW,hD,⟨e,?_⟩,hi,hext,hL,⟨adj⟩⟩
  have : IsProper (B A).hom := hm.1.2.2.1
  have : IsLocallyNoetherian (B A).left := LocallyOfFiniteType.isLocallyNoetherian (B A).hom
  have : IsProper (E A).hom := inferInstanceAs (IsProper (pullback.snd (B A).hom (point A)))
  have gen := (ExceptionalGeneration.result A hd hn hs hr).2.2 D hD.2.1 ht
  have hf := closed_pullback_coherent (inc A) W hW.2.1
  have hg : GloballyGenerated (reduced (inc A) W) :=
    pushGen (i := inc A) (q := (E A).hom) hf (untwist hL adj gen)
      (ProperCoh.affineFiniteness (E A).hom _ hf 0).1
  have sq : IsPullback (inc A) (E A).hom (B A).hom (point A) := IsPullback.of_hasPullback _ _
  apply evaluationEpi _ _ e
  apply fullGeneration sq (RationalSections.projectiveBlowup (RationalSections.center A))
    (RationalSections.fiberBound A hd hs _ hm.1) (hcoh 1 (by decide)) _ hW.2.1 hg
  intro x hx
  change x ∈ Set.range (pullback.fst (B A).hom (point A))
  rw [Scheme.Pullback.range_fst]
  exact ⟨closedPoint (ResidueField A), (PrimeSpectrum.comap_residue A _).trans hx.symm⟩

end GeoVolumeTwo.SURA11
