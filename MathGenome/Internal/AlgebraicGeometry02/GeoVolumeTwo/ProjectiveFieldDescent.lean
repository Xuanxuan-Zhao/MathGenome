import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjectiveFieldDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Batteries.Tactic.OpenPrivate

/-!
# Projectivity over the ground field

The determinant norm gives a line on X that is ample after extending scalars
to an algebraic closure. To descend ampleness, choose an affine trivializing
neighborhood V of a point and a section upstairs supported in the sense that
its nonvanishing locus lies over V. On each chart of a finite affine cover,
a power of its coefficient belongs to the extended ideal of the complement.
A common power therefore has scalar components vanishing off V. These
components glue, and some component is nonzero at the original point.
Its nonvanishing locus is principal in V. This yields the affine-open
criterion downstairs and hence the desired embedding by properness.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SchemeFoundations SchemeFoundations.LineBundleSpecs AmpleLemmas
open Specs.GeoVolumeTwo.FiniteNorm
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private nonvanishing_iso positiveSectionPower positiveSectionPower_nonvanishing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing pullbackPowerIso powerIsLineBundle
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

universe u
noncomputable section
namespace FieldDescent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
variable {X Y : Scheme.{u}}

lemma affinePull (f : Y ⟶ X) [IsAffineHom f] [CompactSpace X] [CompactSpace Y]
    (L : LineBundle X) (h : IsAmple L) :
    IsAmple (LineBundles.pullbackLineBundle f L) := by
  apply SectionDenominators.ampleBasis
  intro y
  obtain ⟨_,⟨ha,n,hn,s,rfl⟩,hy,_⟩ :=
    Opens.isBasis_iff_nbhd.mp h (U := ⊤) (x := f y) trivial
  exact ⟨_, ⟨ha.preimage f,n,hn,_, (nonvanishing_iso
    (LineBundles.pullbackIsLineBundle f _ (powerIsLineBundle L n))
    (powerIsLineBundle (LineBundles.pullbackLineBundle f L) n)
    (pullbackPowerIso f L n) (pullSection f s)).trans
      (pullSection_nonvanishing f (powerIsLineBundle L n) s)⟩,hy⟩

lemma tensorAmple [X.IsSeparated] [CompactSpace X] (L M : LineBundle X)
    (a : IsAmple L) (b : IsAmple M) : IsAmple (LineBundles.tensorLineBundle L M) := by
  apply SectionDenominators.ampleBasis
  intro x
  obtain ⟨_,⟨ha,_|m,hm,s,rfl⟩,hx,_⟩ :=
    Opens.isBasis_iff_nbhd.mp a (U := ⊤) (x := x) trivial
  · exact False.elim (by omega)
  obtain ⟨_,⟨hb,_|n,hn,t,rfl⟩,hy,_⟩ :=
    Opens.isBasis_iff_nbhd.mp b (U := ⊤) (x := x) trivial
  · exact False.elim (by omega)
  let A := linePower L ((n+1)*(m+1))
  let B := linePower M ((m+1)*(n+1))
  let D := linePower (LineBundles.tensorLineBundle L M) ((n+1)*(m+1))
  have he : picClass (LineBundles.tensorLineBundle A B) = picClass D := by
    change picClass A * picClass B = picClass D
    unfold A B D
    rw [classPower,classPower,classPower,Nat.mul_comm (m+1) (n+1)]
    exact (mul_pow (picClass L) (picClass M) _).symm
  obtain ⟨e⟩ := Quotient.exact (s := lineBundleIso X)
    (a := LineBundles.tensorLineBundle A B) (b := D) he
  refine ⟨_,⟨ha.inf hb,_,Nat.mul_pos hn hm,e.hom.app ⊤ (tensorSection A.val B.val ⊤ (positiveSectionPower _ s n) (positiveSectionPower _ t m)),?_⟩,hx,hy⟩
  exact (nonvanishing_iso (LineBundles.tensorLineBundle A B).property D.property e
    (tensorSection A.val B.val ⊤ (positiveSectionPower _ s n) (positiveSectionPower _ t m))).trans
      ((LineBundles.nonvanishing_tensor A.property B.property _ _).trans
        (congrArg₂ (· ⊓ ·) (positiveSectionPower_nonvanishing L.property _ s n)
          (positiveSectionPower_nonvanishing M.property _ t m)))

def AmpleModule [CompactSpace X] (A : X.Modules) : Prop :=
  ∃ h : IsLineBundle A, IsAmple (X := X) ⟨A,h⟩

lemma productAmple [X.IsSeparated] [CompactSpace X] (l : List X.Modules)
    (hne : l ≠ []) (h : ∀ A ∈ l, AmpleModule A) : AmpleModule (productLine l) := by
  induction l with
  | nil => contradiction
  | cons A l ih =>
    obtain ⟨ha,a⟩ := h A (by simp)
    let L : LineBundle X := ⟨A,ha⟩
    by_cases e : l = []
    · subst l
      let D := LineBundles.tensorLineBundle L (LineBundles.trivialLineBundle X)
      exact ⟨D.property,(ampleIso (M := D) (L := L) (LineBundles.tensorUnitRight A)).mpr a⟩
    obtain ⟨hb,b⟩ := ih e (fun B hB => h B (List.mem_cons_of_mem _ hB))
    let M : LineBundle X := ⟨_,hb⟩
    exact ⟨(LineBundles.tensorLineBundle L M).property,tensorAmple L M a b⟩

variable {k K C : Type u} [Field k] [Field K] [Field C] [Algebra k K] [Algebra k C]

/-- Each factor in the determinant formula occurs with its positive Artinian length. -/
lemma geometricNorm (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
    [FiniteDimensional k K] [IsAlgClosure k C]
    (L : LineBundle (pullback p (scalars k K))) :
    letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
    (∀ σ : K →ₐ[k] C, IsAmple (LineBundles.pullbackLineBundle (conjugate p σ) L)) →
    ∃ N : LineBundle X, IsAmple (LineBundles.pullbackLineBundle (pullback.fst p (scalars k C)) N) := by
  classical
  letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
  intro h
  haveI : (pullback p (scalars k C)).IsSeparated :=
    ⟨by rw [← terminal.comp_from (pullback.snd p (scalars k C))]; infer_instance⟩
  obtain ⟨hf,hw⟩ := GeoVolumeTwo.FiniteNorm.fieldExtension k K p
  obtain ⟨N⟩ := GeoVolumeTwo.FiniteNorm.construction _ hf L
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  letI : Nonempty (K →ₐ[k] C) := ⟨IsAlgClosed.lift⟩
  letI := Fintype.ofFinite (K →ₐ[k] C)
  let σ := (Fintype.equivFin (K →ₐ[k] C)).symm
  obtain ⟨e⟩ := hw L N C _ σ
  let D := fun i => linePower (LineBundles.pullbackLineBundle (conjugate p (σ i)) L)
    (multiplicity (σ i))
  have ha : AmpleModule (productLine (List.ofFn fun i => (D i).val)) := by
    apply productAmple
    · intro he
      have hh := congrArg List.length he
      simp at hh
    · intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact ⟨(D i).property,(GeoVolumeTwo.Ample.powers _ (D i) _
        (GeoVolumeTwo.FiniteNorm.multiplicity_pos (σ i)) ⟨Iso.refl _⟩).mpr (h (σ i))⟩
  obtain ⟨hl,al⟩ := ha
  exact ⟨N.line,(ampleIso (M := LineBundles.pullbackLineBundle _ N.line)
    (L := ⟨_,hl⟩) e).mpr al⟩

lemma conjugateAffine (p : X ⟶ Spec (CommRingCat.of k)) (σ : K →ₐ[k] C) :
    IsAffineHom (conjugate p σ) := by
  have : IsAffineHom (pullback.fst p (scalars k K)) := MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom (scalars k K)))
  rw [← IsAffineHom.comp_iff (g := pullback.fst p (scalars k K)), conjugate, pullback.lift_fst]
  exact MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom (scalars k C)))

/-- Spread out to a finite subextension and extend each embedding back to the closure. -/
lemma fromClosure (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsAlgClosure k C]
    (L : LineBundle (pullback p (scalars k C))) :
    letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
    IsAmple L →
    ∃ N : LineBundle X, IsAmple (LineBundles.pullbackLineBundle (pullback.fst p (scalars k C)) N) := by
  letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
  intro a
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  let : Algebra.IsAlgebraic k C := IsAlgClosure.isAlgebraic
  have : IsProper (Over.mk p).hom := inferInstanceAs (IsProper p)
  obtain ⟨A,fg,M,⟨e⟩⟩ := GeoVolumeTwo.MODA02.descent k C (Over.mk p) L
  haveI : Algebra.IsAlgebraic k A := A.isAlgebraic_iff.mp (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  let E := Algebra.IsAlgebraic.toIntermediateField A
  haveI : FiniteDimensional k E :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance,A.fg_iff_finiteType.mp fg⟩
  haveI : Algebra.IsAlgebraic E C := Algebra.IsAlgebraic.tower_top (K := k) E
  apply geometricNorm (K := E) p M
  intro σ
  obtain ⟨τ,hτ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := k) (L := E) (M := C) (E := C) σ
  let f := conjugate p τ
  let g := Specs.GeoVolumeTwo.MODA02.change (Over.mk p) A
  have w : f ≫ g = conjugate p σ := by
    have gf : g ≫ pullback.fst p (scalars k E) = pullback.fst p (scalars k C) := by
      exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have gs : g ≫ pullback.snd p (scalars k E) = pullback.snd p (scalars k C) ≫ Spec.map (CommRingCat.ofHom E.val.toRingHom) := by
      exact pullback.lift_snd _ _ _
    apply pullback.hom_ext (f := p) (g := scalars k E)
    · rw [Category.assoc,gf]; simp [f,conjugate]
    · rw [Category.assoc,gs]
      change conjugate p τ ≫ _ = conjugate p σ ≫ pullback.snd p (scalars k E)
      rw [conjugate,conjugate,pullback.lift_snd_assoc,pullback.lift_snd,Category.assoc,← Spec.map_comp]
      apply congrArg (pullback.snd p (scalars k C) ≫ ·)
      apply congrArg Spec.map
      ext x
      exact DFunLike.congr_fun (show τ.domRestrict E = σ from hτ) x
  haveI : IsAffineHom f := conjugateAffine p τ
  exact (ampleIso (M := LineBundles.pullbackLineBundle (conjugate p σ) M)
    (L := LineBundles.pullbackLineBundle f L)
    ((Scheme.Modules.pullbackCongr w.symm).app M.val ≪≫
      (Scheme.Modules.pullbackComp f g).symm.app M.val ≪≫
      (Scheme.Modules.pullback f).mapIso e)).mpr (affinePull f L a)

lemma geometricReduction (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (ext : FiniteDimensional k K ∨ IsAlgClosure k K)
    (L : LineBundle (pullback p (scalars k K))) :
    letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k K))
    IsAmple L → ∃ (C : Type u) (_ : Field C) (_ : Algebra k C) (_ : IsAlgClosure k C),
      letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
      ∃ N : LineBundle X,
        IsAmple (LineBundles.pullbackLineBundle (pullback.fst p (scalars k C)) N) := by
  letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k K))
  intro a
  rcases ext with h | h
  · let C := AlgebraicClosure k
    letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
    refine ⟨C,inferInstance,inferInstance,inferInstance,geometricNorm (C := C) p L ?_⟩
    intro σ
    have := conjugateAffine p σ
    exact affinePull _ L a
  · exact ⟨K,inferInstance,inferInstance,h,fromClosure p L a⟩

open scoped TensorProduct
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open GeoVolumeTwo.MODA02 (Frames)
open private restrictModule_comp restrictModule_smul restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private nonvanishing_criterion tensorSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles


abbrev LocalBasis (f : Y ⟶ X) (U : X.Opens) (I : Type u) :=
  letI := (f.app U).hom.toAlgebra
  Module.Basis I Γ(X,U) Γ(Y,f ⁻¹ᵁ U)

/-- Bases of the rings on inverse images of affine opens, compatible with restriction. -/
structure Coordinates (f : Y ⟶ X) (I : Type u) where
  basis : ∀ (U : X.Opens), IsAffineOpen U → LocalBasis f U I
  res : ∀ {U V : X.Opens} (h : V ≤ U) (a : IsAffineOpen U) (b : IsAffineOpen V) (i : I),
    restrictRing (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hy => h hy) (basis U a i) = basis V b i

variable {I : Type u}

lemma basisOfPushout {R S : CommRingCat.{u}} (a : CommRingCat.of k ⟶ R)
    (b : CommRingCat.of K ⟶ S) (c : R ⟶ S)
    (hp : IsPushout a (CommRingCat.ofHom (algebraMap k K)) c b) (B : Module.Basis I k K) :
    letI := c.hom.toAlgebra
    ∃ D : Module.Basis I R S, ∀ i, D i = b (B i) := by
  letI := c.hom.toAlgebra
  letI := a.hom.toAlgebra
  let p := CommRingCat.isPushout_tensorProduct k R K
  let j := p.isoIsPushout _ _ hp
  let e : R ⊗[k] K ≃ₐ[R] S :=
    { j.commRingCatIsoToRingEquiv with
      commutes' := fun r => DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (p.inl_isoIsPushout_hom _ _ hp)) r }
  refine ⟨(B.baseChange R).map e.toLinearEquiv,fun i => ?_⟩
  rw [Module.Basis.map_apply,Module.Basis.baseChange_apply]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (p.inr_isoIsPushout_hom _ _ hp)) (B i)

lemma scalarCoordinates (p : X ⟶ Spec (CommRingCat.of k)) (B : Module.Basis I k K) :
    Nonempty (Coordinates (pullback.fst p (scalars k K)) I) := by
  let f := pullback.fst p (scalars k K)
  let d := pullback.snd p (scalars k K)
  let b := fun U : X.Opens => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    d.appLE ⊤ (f ⁻¹ᵁ U) le_top
  have ex (U : X.Opens) (a : IsAffineOpen U) :
      ∃ D : LocalBasis f U I, ∀ i, D i = b U (B i) := by
    apply basisOfPushout ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ U le_top) (b U) (f.app U) _ B
    have H : IsPullback f d p (scalars k K) := IsPullback.of_hasPullback _ _
    have he : f ⁻¹ᵁ U = f ⁻¹ᵁ U ⊓ d ⁻¹ᵁ ⊤ := (inf_eq_left.mpr le_top).symm
    have h := (isIso_pushoutSection_iff H (US := ⊤) le_top le_top he).mp
      (isIso_pushoutSection_of_isAffineOpen H le_top le_top he
        (isAffineOpen_top _) (isAffineOpen_top _) a)
    refine h.of_iso (Scheme.ΓSpecIso _) (.refl _) (Scheme.ΓSpecIso _) (.refl _) ?_ ?_ ?_ ?_
    · simp
    · erw [Scheme.Hom.appLE_eq_app]
      exact Scheme.ΓSpecIso_naturality _
    · simp [Scheme.Hom.appLE_eq_app]
    · simp [b]
  choose D hD using ex
  refine ⟨D,?_⟩
  intro U V h a c i
  rw [hD,hD]
  let l : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ hy => h hy
  have e : b U ≫ (pullback p (scalars k K)).presheaf.map (homOfLE l).op = b V := by
    simp only [b,Category.assoc,Scheme.Hom.appLE_map]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (B i)

variable {f : Y ⟶ X} {U V : X.Opens}
namespace Coordinates
variable (D : Coordinates f I)

def component (a : IsAffineOpen U) (i : I) : Γ(Y,f ⁻¹ᵁ U) →+ Γ(X,U) :=
  letI := (f.app U).hom.toAlgebra
  ((D.basis U a).coord i).toAddMonoidHom

lemma mul (a : IsAffineOpen U) (i : I) (r : Γ(X,U)) (z : Γ(Y,f ⁻¹ᵁ U)) :
    D.component a i (f.app U r * z) = r * D.component a i z := by
  letI := (f.app U).hom.toAlgebra
  exact map_smul ((D.basis U a).coord i) r z

lemma restrict (h : V ≤ U) (a : IsAffineOpen U) (b : IsAffineOpen V) (i : I)
    (z : Γ(Y,f ⁻¹ᵁ U)) :
    restrictRing h (D.component a i z) =
      D.component b i (restrictRing (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hy => h hy) z) := by
  classical
  letI := (f.app U).hom.toAlgebra
  letI := (f.app V).hom.toAlgebra
  let l : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ hy => h hy
  have hz : z ∈ Submodule.span Γ(X,U) (Set.range (D.basis U a)) := by
    rw [Module.Basis.span_eq]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [D.res h a b]
    by_cases hj : j = i <;> simp [component,Module.Basis.coord_apply,restrictRing,hj]
  | zero => simp [restrictRing]
  | add x y _ _ hx hy => simp only [restrictRing,map_add] at *; rw [hx,hy]
  | smul r x _ hx =>
    change restrictRing h (D.component a i (f.app U r * x)) =
      D.component b i (restrictRing l (f.app U r * x))
    have hr : restrictRing l (f.app U r) = f.app V (restrictRing h r) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE h).op).symm) r
    rw [D.mul,show restrictRing l (f.app U r * x) = restrictRing l (f.app U r) * restrictRing l x from
      map_mul (Y.presheaf.map (homOfLE l).op).hom _ _,hr,D.mul,← hx]
    exact map_mul (X.presheaf.map (homOfLE h).op).hom _ _

lemma detect (a : IsAffineOpen U) (z : Γ(Y,f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ Y.basicOpen z) :
    ∃ i, f y ∈ X.basicOpen (D.component a i z) := by
  letI := (f.app U).hom.toAlgebra
  by_contra! h
  have hz : z ∈ Submodule.span Γ(Y,f ⁻¹ᵁ U)
      (Set.range fun i => f.app U (D.component a i z)) := by
    have H := (D.basis U a).linearCombination_repr z
    conv_rhs => rw [← H,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro i _
    change f.app U (D.component a i z) * D.basis U a i ∈ _
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  have H : y ∈ Y.zeroLocus (U := f ⁻¹ᵁ U)
      (Ideal.span (Set.range fun i => f.app U (D.component a i z))) := by
    rw [Y.zeroLocus_span,Y.mem_zeroLocus_iff]
    rintro _ ⟨i,rfl⟩
    rw [← f.preimage_basicOpen]
    exact h i
  exact (Y.mem_zeroLocus_iff _ _).mp H z hz hy
end Coordinates

def vanishing (U V : X.Opens) : Ideal Γ(X,U) :=
  Ideal.span {r | X.basicOpen (U := U) r ≤ V}

lemma supported {r : Γ(X,U)} (h : r ∈ vanishing U V) : X.basicOpen r ≤ V := by
  intro x hx
  by_contra e
  have hv : x ∈ X.zeroLocus (U := U) (vanishing U V) := by
    rw [vanishing,X.zeroLocus_span,X.mem_zeroLocus_iff]
    exact fun _ ha he => e (ha he)
  exact (X.mem_zeroLocus_iff _ _).mp hv _ h hx

/-- Passing from set-theoretic vanishing to ideal membership can require a power. -/
lemma supportPower [IsAffineHom f] (a : IsAffineOpen U) {r : Γ(Y,f ⁻¹ᵁ U)}
    (h : Y.basicOpen r ≤ f ⁻¹ᵁ V) :
    ∃ n : ℕ, r^n ∈ Ideal.map (f.app U).hom (vanishing U V) := by
  change r ∈ (Ideal.map (f.app U).hom (vanishing U V)).radical
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,PrimeSpectrum.mem_vanishingIdeal]
  intro z hz
  by_contra e
  have b := a.preimage f
  have hy : b.fromSpec z ∈ Y.basicOpen r := by
    change z ∈ b.fromSpec ⁻¹ᵁ Y.basicOpen r
    rw [b.fromSpec_preimage_basicOpen]
    exact e
  obtain ⟨s,hs,hs'⟩ := a.exists_basicOpen_le (V := V) ⟨_,h hy⟩ (Y.basicOpen_le r hy)
  have hh : z ∈ b.fromSpec ⁻¹ᵁ f ⁻¹ᵁ X.basicOpen s := hs'
  rw [f.preimage_basicOpen,b.fromSpec_preimage_basicOpen] at hh
  exact hh (hz (Ideal.mem_map_of_mem _ (Ideal.subset_span hs)))

lemma Coordinates.support (D : Coordinates f I) (a : IsAffineOpen U) (i : I)
    {r : Γ(Y,f ⁻¹ᵁ U)} (h : r ∈ Ideal.map (f.app U).hom (vanishing U V)) :
    X.basicOpen (D.component a i r) ≤ V := by
  change r ∈ Ideal.span ((f.app U).hom '' (vanishing U V : Set Γ(X,U))) at h
  suffices ∀ t, D.component a i (r * t) ∈ vanishing U V by
    apply supported
    simpa using this 1
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    intro t
    rw [show (f.app U).hom s = f.app U s from rfl,D.mul]
    exact Ideal.mul_mem_right _ _ hs
  | zero => simp
  | add _ _ _ _ ha hb => intro t; rw [add_mul,map_add]; exact Ideal.add_mem _ (ha t) (hb t)
  | smul s x _ hx =>
    intro t
    rw [smul_eq_mul,mul_comm s x,mul_assoc]
    exact hx _

section Glue
variable {J : Type u} {W : J → X.Opens} {M : X.Modules}

def localCoeff (A : Frames M W) (s : Γ(M,⊤)) (j : J) : Γ(X,W j) :=
  (A.act j le_rfl).symm (restrictModule le_top s)

lemma coeffEq (A : Frames M W) (s : Γ(M,⊤)) (j : J) :
    restrictModule le_top s = localCoeff A s j • A.sec j := by
  have h := (A.act j le_rfl).apply_symm_apply (restrictModule le_top s)
  rw [Frames.act_apply,restrictModule_refl] at h
  exact h.symm

lemma coeffChange (A : Frames M W) (s : Γ(M,⊤)) (i j : J) :
    restrictRing (V := W i ⊓ W j) inf_le_left (localCoeff A s i) =
      A.coef i j * restrictRing inf_le_right (localCoeff A s j) := by
  apply (A.act i inf_le_left).injective
  have h := congrArg (restrictModule (V := W i ⊓ W j) inf_le_left) (coeffEq A s i)
  have g := congrArg (restrictModule (V := W i ⊓ W j) inf_le_right) (coeffEq A s j)
  have c : A.coef i j • restrictModule inf_le_left (A.sec i) =
      restrictModule inf_le_right (A.sec j) := (A.act i inf_le_left).apply_symm_apply _
  rw [restrictModule_comp,restrictModule_smul] at h g
  rw [Frames.act_apply,Frames.act_apply,mul_comm,mul_smul,c,← h,← g]

lemma glueCoeff (A : Frames M W) (cov : IsOpenCover W) (r : ∀ j, Γ(X,W j))
    (h : ∀ i j, restrictRing (V := W i ⊓ W j) inf_le_left (r i) =
      A.coef i j * restrictRing inf_le_right (r j)) :
    ∃ s : Γ(M,⊤), ∀ j, restrictModule le_top s = r j • A.sec j := by
  let t := fun j => r j • A.sec j
  have ht : TopCat.Presheaf.IsCompatible M.presheaf W t := by
    intro i j
    change restrictModule (V := W i ⊓ W j) inf_le_left (t i) =
      restrictModule inf_le_right (t j)
    have c : A.coef i j • restrictModule inf_le_left (A.sec i) =
        restrictModule inf_le_right (A.sec j) := (A.act i inf_le_left).apply_symm_apply _
    unfold t
    rw [restrictModule_smul,restrictModule_smul,h,mul_comm,mul_smul,c]
  exact (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
    W ⊤ (fun _ => homOfLE le_top) cov.ge t ht).exists

/-- Scalar projections respect the transition functions of the original line. -/
lemma descendCoeff [X.IsSeparated] (D : Coordinates f I) (A : Frames M W)
    (cov : IsOpenCover W) (a : ∀ j, IsAffineOpen (W j))
    (s : Γ((Scheme.Modules.pullback f).obj M,⊤)) (i : I) :
    ∃ t : Γ(M,⊤), ∀ j, restrictModule le_top t =
      D.component (a j) i (localCoeff (A.pull f) s j) • A.sec j := by
  apply glueCoeff A cov (fun j => D.component (a j) i (localCoeff (A.pull f) s j))
  intro j k
  have b := (a j).inf (a k)
  rw [D.restrict _ _ b,D.restrict _ _ b,← D.mul]
  apply congrArg (D.component b i)
  have h := coeffChange (A.pull f) s j k
  rw [A.pull_coef] at h
  exact h
end Glue

open private tensor_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private unit_section_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private moduleHom_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

def secPow {M : X.Modules} (s : Γ(M,U)) : (n : ℕ) → Γ(tensorPower M n,U)
  | 0 => (1 : Γ(X,U))
  | n+1 => tensorSection _ _ U (secPow s n) s

lemma powerFrame {M : X.Modules} (s : Γ(M,U)) (h : IsIso (sectionMap s)) (n : ℕ) :
    IsIso (sectionMap (secPow s n)) := by
  induction n with
  | zero => exact unit_section_frame U
  | succ n ih => exact tensor_frame ih h

lemma powRestrict {M : X.Modules} (s : Γ(M,⊤)) (t : Γ(M,U)) (r : Γ(X,U))
    (h : restrictModule le_top s = r • t) (n : ℕ) :
    restrictModule le_top (secPow s n) = r^n • secPow t n := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul]
    exact map_one (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  | succ n ih =>
    change restrictSection (homOfLE (le_top : U ≤ ⊤))
      (tensorSection _ _ ⊤ (secPow s n) s) = _
    rw [pow_succ]
    refine (LineBundles.restrictSection_tensorSection (homOfLE (le_top : U ≤ ⊤)) (secPow s n) s).trans ?_
    exact (congrArg₂ (tensorSection _ _ U) ih h).trans
      (tensorSection_smul U _ _ _ _)

lemma powMem (L : LineBundle X) (s : Γ(L.val,⊤)) {x : X}
    (hx : x ∈ nonvanishing s) (n : ℕ) : x ∈ nonvanishing (secPow s n) := by
  induction n with
  | zero =>
    let t : Γ(unit X,⊤) := (1 : Γ(X,⊤))
    apply (nonvanishing_criterion (LineBundles.trivialLineBundle X).property t t
      (unit_section_frame ⊤) le_rfl le_rfl 1 (one_smul _ _).symm x trivial).mpr
    simp
  | succ n ih =>
    apply (LineBundles.nonvanishing_tensor (powerIsLineBundle L n) L.property (secPow s n) s).ge
    exact ⟨ih,hx⟩

lemma chartMem {J : Type u} {W : J → X.Opens} (L : LineBundle X) (A : Frames L.val W)
    (s : Γ(L.val,⊤)) (j : J) {x : X} (hx : x ∈ W j) :
    x ∈ nonvanishing s ↔ x ∈ X.basicOpen (localCoeff A s j) := by
  apply nonvanishing_criterion L.property s (A.sec j) (A.frame j) le_top le_rfl _ _ x hx
  rw [LineBundles.restrictSection_self]
  exact coeffEq A s j

lemma finiteFrames [CompactSpace X] (L : LineBundle X) :
    ∃ (J : Type u) (_ : Fintype J) (W : J → X.Opens), IsOpenCover W ∧
      (∀ j, IsAffineOpen (W j)) ∧ Nonempty (Frames L.val W) := by
  classical
  choose W hx ha he using GeoVolumeTwo.MODA02.affineFrames L
  have cov : IsOpenCover W := by
    apply top_le_iff.mp
    exact fun x _ => (le_iSup W x) (hx x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun i => (W i).isOpen) cov.iSup_set_eq_univ.ge
  refine ⟨s,inferInstance,fun j => W j,?_,fun j => ha j,⟨Frames.ofTrivial (fun j => he j)⟩⟩
  apply top_le_iff.mp
  intro x _
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨h,hx⟩ := Set.mem_iUnion.mp hi
  exact (le_iSup (fun j : s => W j) ⟨i,h⟩) hx

section
variable {J : Type u} {W : J → X.Opens}

def framePower {M : X.Modules} (A : Frames M W) (n : ℕ) : Frames (tensorPower M n) W :=
  ⟨fun j => secPow (A.sec j) n,fun j => powerFrame _ (A.frame j) n⟩

lemma powCoeff (L : LineBundle X) (A : Frames L.val W)
    (s : Γ((Scheme.Modules.pullback f).obj L.val,⊤)) (n : ℕ) (j : J) :
    localCoeff ((framePower A n).pull f) ((pullbackPowerIso f L n).inv.app ⊤ (secPow s n)) j ∈
      Ideal.span {localCoeff (A.pull f) s j ^ n} := by
  unfold localCoeff
  rw [moduleHom_naturality,powRestrict _ _ _ (coeffEq (A.pull f) s j),
    Scheme.Modules.Hom.app_smul,map_smul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

lemma projectSection [X.IsSeparated] (D : Coordinates f I) (L : LineBundle X)
    (A : Frames L.val W) (cov : IsOpenCover W) (a : ∀ j, IsAffineOpen (W j))
    (s : Γ((Scheme.Modules.pullback f).obj L.val,⊤))
    (hs : ∀ j, localCoeff (A.pull f) s j ∈
      Ideal.map (f.app (W j)).hom (vanishing (W j) V)) {y : Y} (hy : y ∈ nonvanishing s) :
    ∃ t : Γ(L.val,⊤), f y ∈ nonvanishing t ∧ nonvanishing t ≤ V := by
  obtain ⟨j,hj⟩ := cov.exists_mem (f y)
  obtain ⟨i,hi⟩ := D.detect (a j) (localCoeff (A.pull f) s j) (y := y)
    ((chartMem (LineBundles.pullbackLineBundle f L) (A.pull f) s j hj).mp hy)
  obtain ⟨t,ht⟩ := descendCoeff D A cov a s i
  have h (k : J) (x : X) (hx : x ∈ W k) :
      x ∈ nonvanishing t ↔ x ∈ X.basicOpen
        (D.component (a k) i (localCoeff (A.pull f) s k)) := by
    apply nonvanishing_criterion L.property t (A.sec k) (A.frame k) le_top le_rfl _ _ x hx
    rw [LineBundles.restrictSection_self]
    exact ht k
  refine ⟨t,(h j _ hj).mpr hi,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := cov.exists_mem x
  exact D.support (a k) i (hs k) ((h k x hk).mp hx)
end

/-- Descend a nonvanishing neighborhood while retaining the prescribed upper bound. -/
lemma descendOpen [X.IsSeparated] [CompactSpace X] [IsAffineHom f]
    (D : Coordinates f I) (L : LineBundle X)
    (s : Γ((Scheme.Modules.pullback f).obj L.val,⊤))
    (hs : nonvanishing s ≤ f ⁻¹ᵁ V) {y : Y} (hy : y ∈ nonvanishing s) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Γ(tensorPower L.val n,⊤),
      f y ∈ nonvanishing t ∧ nonvanishing t ≤ V := by
  classical
  obtain ⟨J,_,W,cov,a,⟨A⟩⟩ := finiteFrames L
  let K := LineBundles.pullbackLineBundle f L
  have h (j : J) : Y.basicOpen (localCoeff (A.pull f) s j) ≤ f ⁻¹ᵁ V := by
    intro z hz
    exact hs ((chartMem K (A.pull f) s j (Y.basicOpen_le _ hz)).mpr hz)
  choose m hm using fun j => supportPower (f := f) (V := V) (a j) (h j)
  let n := Finset.univ.sup m + 1
  refine ⟨n,Nat.succ_pos _,?_⟩
  let e := (pullbackPowerIso f L n).symm
  apply projectSection D (linePower L n) (framePower A n) cov a (e.hom.app ⊤ (secPow s n))
  · intro j
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_ (powCoeff L A s n j)
    exact Ideal.pow_mem_of_pow_mem _ (hm j)
      (Nat.le_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ j)))
  · exact (nonvanishing_iso (powerIsLineBundle K n)
      (LineBundles.pullbackLineBundle f (linePower L n)).property e (secPow s n)).ge
        (powMem K s hy n)

/-- On an affine trivializing chart the descended section cuts out a principal open. -/
lemma descendAmple [X.IsSeparated] [CompactSpace X] [CompactSpace Y] [IsAffineHom f]
    [Surjective f] (D : Coordinates f I) (L : LineBundle X)
    (a : IsAmple (LineBundles.pullbackLineBundle f L)) : IsAmple L := by
  apply SectionDenominators.ampleBasis
  intro x
  obtain ⟨y,rfl⟩ := f.surjective x
  choose W hw ha he using GeoVolumeTwo.MODA02.affineFrames L
  let A : Frames L.val W := Frames.ofTrivial he
  let V := W (f y)
  obtain ⟨_,⟨_,d,hd,s,rfl⟩,hy,hV⟩ :=
    Opens.isBasis_iff_nbhd.mp a (U := f ⁻¹ᵁ V) (x := y) (hw (f y))
  let e := (pullbackPowerIso f L d).symm
  let M := linePower L d
  have eq := nonvanishing_iso (powerIsLineBundle (LineBundles.pullbackLineBundle f L) d)
    (LineBundles.pullbackLineBundle f M).property e s
  obtain ⟨n,hn,t,ht,htV⟩ := descendOpen D M (e.hom.app ⊤ s) (eq.le.trans hV) (eq.ge hy)
  obtain ⟨g⟩ := powerIso (L := L) (M := M) (n := d) (Iso.refl _) n
  let u := g.hom.app ⊤ t
  have hu : nonvanishing u = nonvanishing t :=
    nonvanishing_iso (powerIsLineBundle M n) (powerIsLineBundle L (d*n)) g t
  refine ⟨nonvanishing u,⟨?_,d*n,Nat.mul_pos hd hn,u,rfl⟩,hu.ge ht⟩
  let B := framePower A (d*n)
  let r := localCoeff B u (f y)
  have h : nonvanishing u = X.basicOpen r := by
    apply le_antisymm
    · exact fun z hz => (chartMem (linePower L (d*n)) B u (f y) (htV (hu.le hz))).mp hz
    · exact fun z hz => (chartMem (linePower L (d*n)) B u (f y) (X.basicOpen_le r hz)).mpr hz
  exact h.symm ▸ (ha (f y)).basicOpen r

lemma projective (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (N : LineBundle X) :
    letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
    IsAmple (LineBundles.pullbackLineBundle (pullback.fst p (scalars k C)) N) →
      GeoVolumeTwo.ClassicallyProjective p := by
  letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k C))
  letI := QuasiCompact.compactSpace_of_compactSpace p
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have : IsAffineHom (pullback.fst p (scalars k C)) :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom (scalars k C)))
  have : Surjective (scalars k C) :=
    ⟨fun x => ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩⟩
  obtain ⟨D⟩ := scalarCoordinates p (Module.Free.chooseBasis k C)
  intro h
  exact (GeoVolumeTwo.Ample.embedding p N (descendAmple D N h)).2 inferInstance

end FieldDescent

theorem GeoVolumeTwo.ProjectiveFieldDescent.descent :
    Specs.GeoVolumeTwo.ProjectiveFieldDescent.descent.{u} := by
  intro k K _ _ _ ext X p _ L a
  obtain ⟨C,_,_,_,N,h⟩ := FieldDescent.geometricReduction p ext L a
  exact FieldDescent.projective (C := C) p N h
