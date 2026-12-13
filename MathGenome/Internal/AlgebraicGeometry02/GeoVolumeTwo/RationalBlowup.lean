import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalSections
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalBlowup
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GeoVolumeTwo.RationalSections
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.ExceptionalPointConormal (idealModule IdealSheafCondition)
open SchemeFoundations.DerivedSchemeSections (cohomologyLongExact degreeZero)
open SchemeFoundations.DerivedSchemeSections (sections)
universe u
noncomputable section
namespace GeoVolumeTwo.RationalBlowup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
variable {X : Scheme.{u}} (I : X.IdealSheafData)
  (h : ∀ n : ℕ, IdealSheafCondition (I ^ n))

lemma quotientSequence {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (h₁ : Subsingleton ((cohomology (X := X) ⊤ 1).obj M))
    (h₂ : Subsingleton ((cohomology (X := X) ⊤ 1).obj N))
    (h₃ : Subsingleton ((cohomology (X := X) ⊤ 2).obj M)) :
    Subsingleton ((cohomology (X := X) ⊤ 1).obj (cokernel f)) ∧
    Function.Surjective ((cokernel.π f).app ⊤) ∧
    Function.Exact (f.app ⊤) ((cokernel.π f).app ⊤) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  let U : X.Opens := ⊤
  obtain ⟨_,he⟩ := cohomologyLongExact.1 U
  refine ⟨ModuleCat.isZero_iff_subsingleton.mp ((he.exact₃ hS 1).exact.isZero_X₂
    ((ModuleCat.isZero_iff_subsingleton.mpr h₂).eq_of_src _ _)
    ((ModuleCat.isZero_iff_subsingleton.mpr h₃).eq_of_tgt _ _)), ?_, ?_⟩
  · have hp : Epi ((cohomology (X := X) U 0).map (cokernel.π f)) :=
      (he.exact₃ hS 0).exact.epi_f ((ModuleCat.isZero_iff_subsingleton.mpr h₁).eq_of_tgt _ _)
    obtain ⟨e,_⟩ := degreeZero.1 U
    apply (ModuleCat.epi_iff_surjective _).mp
    change Epi ((sections U).map (cokernel.π f))
    exact epi_of_epi_fac (e.hom.naturality (cokernel.π f)).symm
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hS.exact.map_of_mono_of_preservesKernel (sections U) hS.mono_f inferInstance)


open Specs.SchemeFoundations.ExceptionalPointConormal (idealPresheaf)
lemma stepMono (n : ℕ) : Mono (step I h n) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  have l : idealPresheaf (I ^ (n+1)) ≤ idealPresheaf (I ^ n) := by
    intro U x hx
    change x ∈ powerSections I U.unop (n+1) at hx
    change x ∈ powerSections I U.unop n
    simp only [powerSections,Specs.SchemeFoundations.ClosedSubschemes.idealSections,
      Ideal.mem_iInf,Ideal.mem_comap] at *
    intro V hv
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (hx V hv)
  exact inferInstanceAs (Mono (PresheafOfModules.Submodule.homOfLE l))

lemma incRange {R : Type u} [CommRing R] (J K : Ideal R) (l : J ≤ K) (a : K) :
    a ∈ Set.range (Submodule.inclusion l) ↔ a.val ∈ J := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro ha
    exact ⟨⟨a.val,ha⟩,rfl⟩

lemma stepRange (n : ℕ) (U : X.Opens) (a : powerSections I U n) :
    a ∈ Set.range ((step I h n).app U) ↔ a.val ∈ powerSections I U (n+1) := by
  have l : powerSections I U (n+1) ≤ powerSections I U n := by
    intro x hx
    simp only [powerSections,Specs.SchemeFoundations.ClosedSubschemes.idealSections,
      Ideal.mem_iInf,Ideal.mem_comap] at *
    intro V hv
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (hx V hv)
  exact incRange _ _ l a

lemma layers (n : ℕ)
    (hv : ∀ k : ℕ, Subsingleton ((cohomology (X := X) ⊤ 1).obj (idealModule (I ^ k) (h k))))
    (hw : Subsingleton ((cohomology (X := X) ⊤ 2).obj (idealModule (I ^ (n+1)) (h _)))) :
    Subsingleton ((cohomology (X := X) ⊤ 1).obj (layer I h n)) ∧
    Function.Surjective (reduce I h n) ∧
    ∀ a : powerSections I ⊤ n, reduce I h n a = 0 ↔ a.val ∈ powerSections I ⊤ (n+1) := by
  have hm := stepMono I h n
  obtain ⟨hv',hs,he⟩ := quotientSequence (step I h n) (hv _) (hv _) hw
  exact ⟨hv',hs,fun a => (he a).trans (stepRange I h n ⊤ a)⟩

lemma powerMul {n m : ℕ} {x y : Γ(X,⊤)} (hx : x ∈ powerSections I ⊤ n)
    (hy : y ∈ powerSections I ⊤ m) : x*y ∈ powerSections I ⊤ (n+m) := by
  simp only [powerSections,Specs.SchemeFoundations.ClosedSubschemes.idealSections,
    Ideal.mem_iInf,Ideal.mem_comap,map_mul] at *
  intro V hv
  change _ ∈ I.ideal V ^ (n+m)
  rw [pow_add]
  exact Ideal.mul_mem_mul (hx V hv) (hy V hv)

lemma multiplication
    (sur : ∀ n, Function.Surjective (reduce I h n))
    (ker : ∀ n (a : powerSections I ⊤ n), reduce I h n a = 0 ↔
      a.val ∈ powerSections I ⊤ (n+1)) (n m : ℕ) :
    ∃ mul : Γ(layer I h n,⊤) → Γ(layer I h m,⊤) → Γ(layer I h (n+m),⊤),
    ∀ (a : powerSections I ⊤ n) (b : powerSections I ⊤ m) (c : powerSections I ⊤ (n+m)),
      c.val = a.val * b.val → mul (reduce I h n a) (reduce I h m b) = reduce I h (n+m) c := by
  choose lift hl using sur
  have eq (k : ℕ) (a b : powerSections I ⊤ k) :
      reduce I h k a = reduce I h k b ↔ a.val - b.val ∈ powerSections I ⊤ (k+1) := by
    rw [← sub_eq_zero]
    have e : reduce I h k (a-b) = reduce I h k a - reduce I h k b :=
      map_sub ((cokernel.π (step I h k)).app ⊤).hom (show Γ(idealModule (I ^ k) (h k),⊤) from a) (show Γ(idealModule (I ^ k) (h k),⊤) from b)
    rw [← e,ker]
    rfl
  refine ⟨fun x y => reduce I h (n+m) ⟨_,powerMul I (lift n x).property (lift m y).property⟩,?_⟩
  intro a b c hc
  apply (eq _ _ _).mpr
  let u := lift n (reduce I h n a)
  let v := lift m (reduce I h m b)
  change u.val*v.val - c.val ∈ _
  rw [hc,show u.val*v.val - a.val*b.val =
    (u.val-a.val)*v.val + a.val*(v.val-b.val) by ring]
  apply Ideal.add_mem
  · rw [show n+m+1 = n+1+m by omega]
    exact powerMul I ((eq n u a).mp (hl n _)) v.property
  · rw [Nat.add_assoc]
    exact powerMul I a.property ((eq m v b).mp (hl m _))

variable (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
  [IsAlgClosed (ResidueField A)]
set_option maxHeartbeats 800000

lemma exceptional [IsLocallyNoetherian X] (p : X ⟶ Spec A) (hp : ClassicallyProjective p)
    (hd : schemeDimension (p.fiber (closedPoint A)) ≤ 1) (hs : Sections p) :
    let J := imageIdeal (center A) p
    ∃ h : ∀ n : ℕ, IdealSheafCondition (J ^ n), Graded J h p := by
  let J := imageIdeal (center A) p
  let c (n : ℕ) := (cohIdeal (J ^ n)).choose
  have hv (n : ℕ) : Subsingleton ((cohomology (X := X) ⊤ 1).obj (modI (J ^ n))) := by
    obtain ⟨e⟩ := isoI (J ^ n)
    exact ModuleCat.isZero_iff_subsingleton.mp
      ((ModuleCat.isZero_iff_subsingleton.mpr (hs.2 n).2).of_iso
        ((cohomology ⊤ 1).mapIso e.symm))
  have hl (n : ℕ) := layers J c n hv (ModelVanishing.higher p hp hd _
    (cohIdeal (J ^ (n+1))).choose_spec 2 le_rfl)
  refine ⟨c,fun n => ⟨(hl n).1,(hl n).2.1,fun a => ((hl n).2.2 a).trans ?_⟩,
    multiplication J c (fun n => (hl n).2.1) (fun n => (hl n).2.2)⟩
  have hi := hs.1
  rw [(hs.2 (n+1)).1]
  exact Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso A).inv ≫ p.appTop)).surjective

open private proper from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
open private normal_of_isIso_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus

variable [IsDomain A] [IsIntegrallyClosed A]

lemma afterNormal (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hr : NormalModificationVanishing (Spec A))
    [IsIntegral (blowup (Spec A) (center A)).left]
    (hi : IsIso (fromNormalization (blowup (Spec A) (center A)).left)) :
    let B := blowup (Spec A) (center A)
    let J := imageIdeal (center A) B.hom
    IsNormalModification B.hom ∧ Sections B.hom ∧
    (∀ i : ℕ, 0 < i → Subsingleton ((cohomology (X := B.left) ⊤ i).obj
      (SheafOfModules.unit.{u} B.left.ringCatSheaf))) ∧
    ∃ c : ∀ n : ℕ, IdealSheafCondition (J ^ n), Graded J c B.hom := by
  let B := blowup (Spec A) (center A)
  let p := B.hom
  have hp := projectiveBlowup (center A)
  have hπ : IsProper p := proper hp
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian p
  have ho := genericOutside A hd
  have hu := Blowup.universal.2.1 _ (center A)
  have hm : IsNormalModification p := by
    refine ⟨⟨inferInstance,inferInstance,hπ,birationalRestrict p (center A).support.compl ho⟩,?_⟩
    intro x
    exact normal_of_isIso_restrict (⊤ : B.left.Opens) (x := x) trivial
  have hdim := fiberBound A hd hs p hm.1
  have hv := hr _ p hm
  have hsec : Sections p := by
    have hf := (ExceptionalSet.punctured A hd p hm.1).1
    have he := extendedCenter A p
    refine ⟨hf,fun n => ⟨?_,vanish A p hp hdim hv (extendedPow he n)⟩⟩
    rw [Ideal.map_pow]
    have hb := pullbackPrincipal (center A) (𝟙 B.left)
    rw [Category.id_comp] at hb
    exact allPowers A p hp hdim hv he hb (firstPower A p)
      (Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal A)) _) n
  refine ⟨hm,hsec,?_,exceptional A p hp hdim hsec⟩
  intro i hpos
  by_cases h1 : i = 1
  · subst i
    exact hv
  exact ModelVanishing.higher p hp hdim _
    (SchemeFoundations.CoherentModules.coherent_structure_sheaf B.left) i (by omega)

section Denominators
variable {X : Scheme.{u}} (I : X.IdealSheafData)
open TopologicalSpace
set_option maxHeartbeats 500000
abbrev rr {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

lemma rr_rr {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (x : Γ(X,U)) :
    rr k (rr h x) = rr (k.trans h) x := by
  unfold rr
  rw [← CommRingCat.comp_apply,← Functor.map_comp]
  rfl

lemma rr_self {U : X.Opens} (x : Γ(X,U)) : rr le_rfl x = x := by
  unfold rr
  rw [show (homOfLE (le_refl U)).op = 𝟙 _ from rfl,X.presheaf.map_id]
  rfl

variable (V : X.Opens) (a : Γ(X,⊤)) (t : Γ(X,V))
def Matches (U : X.Opens) (n : ℕ) (y : Γ(X,U)) : Prop :=
  ∀ (W : X.Opens) (h : W ≤ U) (k : W ≤ V),
    rr h y = rr (show W ≤ ⊤ from le_top) a ^ n * rr k t

/-- On a chart with equation d, the overlap is the basic open of r = a/d.
Clearing the r-denominator makes a^N t divisible by d^N. -/
lemma localClear (U : X.affineOpens) (d r : Γ(X,U.val)) (hd : d ∈ I.ideal U)
    (ha : rr (show U.val ≤ ⊤ from le_top) a = r*d) (he : X.basicOpen r = U.val ⊓ V) :
    ∃ n : ℕ, ∀ N ≥ n, ∃ y : Γ(X,U.val), y ∈ powerSections I U.val N ∧
      Matches V a t U.val N y := by
  have k : X.basicOpen r ≤ V := he.le.trans inf_le_right
  obtain ⟨n,b,hb⟩ := exists_eq_pow_mul_of_isAffineOpen X U.val U.property r (rr k t)
  have hb' : rr (X.basicOpen_le r) b = rr (X.basicOpen_le r) r ^ n * rr k t := hb
  refine ⟨n,fun N hn => ⟨d^N * (r^(N-n) * b),?_,?_⟩⟩
  · rw [powerSections_affine]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hd _)
  intro W h j
  have l : W ≤ X.basicOpen r := (le_inf h j).trans he.ge
  have e := congrArg (rr l) hb'
  simp only [rr_rr,map_mul,map_pow] at e
  rw [show rr (show W ≤ ⊤ from le_top) a = rr h (rr (show U.val ≤ ⊤ from le_top) a) from (rr_rr _ _ _).symm,ha]
  simp only [map_mul,map_pow]
  rw [show rr h b = rr h r ^ n * rr j t from e,← mul_assoc (rr h r ^ _),← pow_add,
    Nat.sub_add_cancel hn,mul_pow]
  ring

variable [IsIntegral X] [IsLocallyNoetherian X]

lemma glueClear {ι : Type u} (U : ι → X.Opens) (cover : ⊤ ≤ iSup U)
    (hv : Nonempty V) (n : ℕ) (y : ∀ i, Γ(X,U i))
    (hy : ∀ i, y i ∈ powerSections I (U i) n)
    (hm : ∀ i, Matches V a t (U i) n (y i)) :
    ∃ z : Γ(X,⊤), z ∈ powerSections I ⊤ n ∧ res V z = res V a ^ n * t := by
  let M := modI (I ^ n)
  let Q : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨M.presheaf,M.isSheaf⟩
  let s (i : ι) : Γ(M,U i) := ⟨y i,hy i⟩
  have hc : TopCat.Presheaf.IsCompatible Q.obj U s := by
    intro i j
    let W := U i ⊓ U j
    apply Subtype.ext
    change rr (show W ≤ U i from inf_le_left) (y i) = rr (show W ≤ U j from inf_le_right) (y j)
    by_cases hw : Nonempty W
    · have hiWV : Nonempty (W ⊓ V : X.Opens) := Set.nonempty_coe_sort.mpr
        ((V.2.dense (Set.nonempty_coe_sort.mp hv)).inter_open_nonempty W W.2 (Set.nonempty_coe_sort.mp hw))
      apply map_injective_of_isIntegral X (homOfLE (show W ⊓ V ≤ W from inf_le_left))
      change rr _ (rr _ (y i)) = rr _ (rr _ (y j))
      rw [rr_rr,rr_rr,hm i _ _ inf_le_right,hm j _ _ inf_le_right]
    · have he : W = ⊥ := by
        apply bot_unique
        exact fun x hx => (hw ⟨⟨x,hx⟩⟩).elim
      have : Subsingleton Γ(X,W) := by rw [he]; infer_instance
      exact Subsingleton.elim _ _
  obtain ⟨z,hz,_⟩ := Q.existsUnique_gluing' U ⊤ (fun i => (U i).leTop) cover s hc
  refine ⟨z.val,z.property,?_⟩
  obtain ⟨x,hx⟩ := hv.some
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover (show x ∈ (⊤ : X.Opens) from trivial))
  let W := U i ⊓ V
  have : Nonempty W := ⟨⟨x,hi,hx⟩⟩
  have e : res (U i) z.val = y i := congrArg Subtype.val (hz i)
  apply map_injective_of_isIntegral X (homOfLE (show W ≤ V from inf_le_right))
  have b := hm i W inf_le_left inf_le_right
  rw [← e] at b
  change rr (show W ≤ U i from inf_le_left) (rr _ z.val) = _ at b
  change rr (show W ≤ V from inf_le_right) (rr _ z.val) = rr _ (rr _ a ^ n * t)
  rw [map_mul,map_pow,rr_rr,rr_rr]
  rw [rr_rr] at b
  exact b

lemma clear [CompactSpace X] (hv : Nonempty V)
    (hc : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ d r : Γ(X,U.val), d ∈ I.ideal U ∧ res U.val a = r*d ∧ X.basicOpen r = U.val ⊓ V) :
    ∃ (n : ℕ) (z : Γ(X,⊤)), z ∈ powerSections I ⊤ n ∧ res V z = res V a ^ n * t := by
  classical
  choose U hu d r hd ha he using hc
  choose n hn using fun x => localClear I V a t (U x) (d x) (r x) (hd x) (ha x) (he x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x).val : Set X))
    (fun x => (U x).val.2) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  let N := s.sup n
  choose y hy hm using fun i : s => hn i.val N (Finset.le_sup i.property)
  refine ⟨N,glueClear I V a t (fun i : s => (U i.val).val) ?_ hv N y hy hm⟩
  intro x _
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
section Descent
open scoped nonZeroDivisors
def RatioCover {Z : Scheme.{u}} (J : Z.IdealSheafData) : Prop :=
  ∀ x : Z, ∃ (V : Z.affineOpens) (a : Γ(Z,⊤)), x ∈ V.val ∧
    res V.val a ∈ (Γ(Z,V.val))⁰ ∧ J.ideal V = Ideal.span {res V.val a} ∧
    ∀ y : Z, ∃ U : Z.affineOpens, y ∈ U.val ∧
      ∃ d r : Γ(Z,U.val), d ∈ J.ideal U ∧ res U.val a = r*d ∧
        Z.basicOpen r = U.val ⊓ V.val

variable {Z : Scheme.{u}} (f : X ⟶ Z)
omit [IsIntegral X] [IsLocallyNoetherian X] in
lemma resApp (U : Z.Opens) (a : Γ(Z,⊤)) :
    res (f ⁻¹ᵁ U) (f.appTop a) = f.app U (res U a) :=
  (congrArg (fun g : Γ(Z,⊤) ⟶ Γ(X,f ⁻¹ᵁ U) => g a) (f.naturality U.leTop.op)).symm

/-- On a chart with equation b, clear denominators upstairs by b^n.
The resulting global section descends in degree n, so division by b^n
on the original chart gives the desired preimage. -/
lemma descent [CompactSpace X] [IsIntegral Z] [IsFinite f] [Surjective f]
    (J : Z.IdealSheafData) (hc : RatioCover J)
    (hs : ∀ (n : ℕ) (z : Γ(X,⊤)), z ∈ powerSections (imageIdeal J f) ⊤ n →
      ∃ b : Γ(Z,⊤), b ∈ powerSections J ⊤ n ∧ f.appTop b = z) :
    IsIso f := by
  have : IsSchemeTheoreticallyDominant f := (isSchemeTheoreticallyDominant_iff_isDominant f).mpr
    (by infer_instance)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  obtain ⟨W,b,hx,hb,hw,h⟩ := hc x
  refine ⟨W.val,hx,(isIso_morphismRestrict_iff_isIso_app f W.property).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr ⟨f.app_injective _,?_⟩)⟩
  let T := f ⁻¹ᵁ W.val
  obtain ⟨y,hy⟩ := f.surjective x
  have ht : Nonempty T := ⟨⟨y,show f y ∈ W.val from hy.symm ▸ hx⟩⟩
  intro t
  have cc (w : X) : ∃ U : X.affineOpens, w ∈ U.val ∧
      ∃ d r : Γ(X,U.val), d ∈ (imageIdeal J f).ideal U ∧ res U.val (f.appTop b) = r*d ∧
        X.basicOpen r = U.val ⊓ T := by
    obtain ⟨U,hu,d,r,hd,he,hv⟩ := h (f w)
    let L : X.affineOpens := ⟨f ⁻¹ᵁ U.val,U.property.preimage f⟩
    refine ⟨L,hu,f.app U.val d,f.app U.val r,?_,?_,?_⟩
    · rw [Blowup.charts.2.2.2.1 J f U L le_rfl,← Scheme.Hom.app_eq_appLE]
      exact Ideal.mem_map_of_mem _ hd
    · rw [resApp,he,map_mul]
    · rw [← f.preimage_basicOpen,hv,f.preimage_inf]
  obtain ⟨n,z,hz,eq⟩ := clear _ T (f.appTop b) t ht cc
  obtain ⟨c,hc',rfl⟩ := hs n z hz
  have hh : res W.val c ∈ Ideal.span {res W.val b ^ n} := by
    rw [← Ideal.span_singleton_pow,← hw]
    simp only [powerSections,Specs.SchemeFoundations.ClosedSubschemes.idealSections,
      Ideal.mem_iInf,Ideal.mem_comap] at hc'
    exact hc' W le_top
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hh
  refine ⟨q,?_⟩
  have hn : f.app W.val (res W.val b) ≠ 0 := by
    intro e
    have hzero : res W.val b = 0 := f.app_injective _ (e.trans (map_zero _).symm)
    have : Nonempty W.val := ⟨⟨x,hx⟩⟩
    exact nonZeroDivisors.ne_zero hb hzero
  apply mul_left_cancel₀ (pow_ne_zero n hn)
  unfold T at eq
  rw [resApp,resApp,hq,map_mul,map_pow] at eq
  exact eq
end Descent
end Denominators
set_option maxHeartbeats 900000
open TopologicalSpace
open scoped nonZeroDivisors
open Specs.SchemeFoundations.ProjTwistingLine (standardOpen chartRatio LocalDegreeOne standardOpen_le)
open Specs.SchemeFoundations.RelativeProj (Gluing QCGradedAlgebra)
open SchemeFoundations.ReesImageIdealTwisting (standardOpenAffine standardOpenRingIso_scalar standardOpenRingIso_ratio)
open Specs.SchemeFoundations.ReesImageIdealTwisting (standardOpenRingIso)
open private basicOpen_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private equation_mul_reesRatio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesImageIdealTwisting
open private irrelevant_le_generatorSpan from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
section Charts
variable {S : Scheme.{u}} {J : S.IdealSheafData}
lemma ratioDomain {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) (f g : LocalDegreeOne B U) :
    (relativeProj S B).left.basicOpen (chartRatio G U f g) =
      standardOpen G U f ⊓ standardOpen G U g := by
  let j : Proj (B.grading U.1) ⟶ (relativeProj S B).left := G.ι.app U
  let z := Proj.awayToSection (B.grading U.1) f.val
    (Specs.SchemeFoundations.ProjTwistingLine.ratio (B.grading U.1) f.property g.property)
  have e := basicOpen_ratio (B.grading U.1) f.property g.property
  change (relativeProj S B).left.basicOpen
    ((j.appIso (Proj.basicOpen (B.grading U.1) f.val)).inv z) = _
  rw [← Scheme.image_basicOpen (f := j) z, show (Proj (B.grading U.1)).basicOpen z = Proj.basicOpen (B.grading U.1) f.val ⊓ Proj.basicOpen (B.grading U.1) g.val from e]
  exact SetLike.coe_injective (Set.image_inter j.isOpenEmbedding.injective)

variable (M : ReesModel J) (G : Gluing M.algebra (relativeProj S M.algebra))

abbrev patch (U : S.affineOpens) (a : J.ideal U) : (relativeProj S M.algebra).left.affineOpens :=
  ⟨standardOpen G U (M.generator U a), standardOpenAffine G U _⟩

lemma patchCover (U : S.affineOpens) (x : (relativeProj S M.algebra).left)
    (hx : (relativeProj S M.algebra).hom x ∈ U.val) :
    ∃ a : J.ideal U, x ∈ (patch M G U a).val := by
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback U) ⟨_,hx⟩ x rfl
  have eq := Proj.iSup_basicOpen_eq_top (M.algebra.grading U.val)
    (fun a : J.ideal U => (M.generator U a).val) (irrelevant_le_generatorSpan M U)
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (eq.ge (show y ∈ (⊤ : (M.algebra.chart U).Opens) from trivial))
  exact ⟨a,y,ha,hy⟩

lemma patchData (U : S.affineOpens) (a : J.ideal U) :
    let p := (relativeProj S M.algebra).hom
    let V := patch M G U a
    let q := p.appLE U.val V.val (standardOpen_le G U (M.generator U a))
    q a.val ∈ (Γ((relativeProj S M.algebra).left,V.val))⁰ ∧ (imageIdeal J p).ideal V = Ideal.span {q a.val} ∧
      ∀ b : J.ideal U, q b.val = chartRatio G U (M.generator U a) (M.generator U b) * q a.val := by
  intro p V q
  obtain ⟨e,he⟩ := SchemeFoundations.BlowupOfIdeal.chartRing M U a
  let E := (standardOpenRingIso G U (M.generator U a)).trans e.toRingEquiv
  let φ := algebraMap Γ(S,U.val) (chartAlgebra (J.ideal U) a.val)
  have eq (s : Γ(S,U.val)) : E (q s) = φ s :=
    (congrArg e (standardOpenRingIso_scalar G U (M.generator U a) s)).trans (e.commutes s)
  obtain ⟨hs,hr⟩ := SchemeFoundations.BlowupOfIdeal.chart_imageIdeal (J.ideal U) a
  refine ⟨?_,?_,?_⟩
  · apply mem_nonZeroDivisors_of_injective E.injective
    rw [eq]
    exact hr
  · apply E.idealComapOrderIso.symm.injective
    change Ideal.map E.toRingHom _ = Ideal.map E.toRingHom _
    rw [Blowup.charts.2.2.2.1 J p U V (standardOpen_le G U (M.generator U a)),Ideal.map_map,
      show E.toRingHom.comp q.hom = φ from RingHom.ext eq,Ideal.map_span,Set.image_singleton]
    exact hs.trans (congrArg (fun z => Ideal.span {z}) (eq a.val)).symm
  · intro b
    apply E.injective
    rw [map_mul,eq,eq]
    exact (equation_mul_reesRatio M U a b e he).trans
      (congrArg (fun z => e z * φ a.val) (standardOpenRingIso_ratio G U
        (M.generator U a) (M.generator U b)).symm)

include G in
lemma reesCover [IsAffine S] :
    RatioCover (imageIdeal J (relativeProj S M.algebra).hom) := by
  let U : S.affineOpens := ⟨⊤,isAffineOpen_top S⟩
  let p := (relativeProj S M.algebra).hom
  intro x
  obtain ⟨a,ha⟩ := patchCover M G U x trivial
  obtain ⟨hr,hs,_⟩ := patchData M G U a
  refine ⟨patch M G U a,p.appTop a.val,ha,hr,hs,?_⟩
  intro y
  obtain ⟨b,hb⟩ := patchCover M G U y trivial
  obtain ⟨_,he,hq⟩ := patchData M G U b
  let W := patch M G U b
  refine ⟨W,hb,res W.val (p.appTop b.val),chartRatio G U (M.generator U b) (M.generator U a),
    ?_,hq a,ratioDomain G U _ _⟩
  rw [he]
  exact Ideal.mem_span_singleton_self _

lemma blowupCover [IsAffine S] (J : S.IdealSheafData) :
    RatioCover (imageIdeal J (blowup S J).hom) := by
  obtain ⟨M,hM⟩ := Blowup.charts.1 S J
  rw [hM]
  exact reesCover M (Classical.choice (SchemeFoundations.RelativeProj.gluing S M.algebra))
end Charts

section Restriction
open private epi_locallySurjective closed_pushforward_annihilated coherent_isQuasicoherent
  closed_unit_isIso closed_pullback_coherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open Specs.SchemeFoundations.CoherentModules (IsAnnihilated)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Scheme.Modules (pullbackPushforwardAdjunction pushforward)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] (J : Y.IdealSheafData)
  (c : ∀ n : ℕ, IdealSheafCondition (J ^ n)) (n : ℕ)

lemma layerKilled : IsAnnihilated J (layer J c n) := by
  let p := cokernel.π (step J c n)
  let Q := layer J c n
  intro U a ha s
  apply Q.isSheaf.section_ext
  intro x hx
  obtain ⟨W, h, ⟨t, ht⟩, hxW⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp (epi_locallySurjective p) U s x hx
  change Γ(modI (J ^ n),W) at t
  change p.app W t = Q.val.map (homOfLE h).op s at ht
  let b := rr h a
  have hb : b ∈ idealSections J W :=
    ((modI J).val.map (homOfLE h).op ⟨a,ha⟩).property
  let z : Γ(modI (J ^ (n+1)),W) := ⟨_,mulSec J n hb t.property⟩
  have he : (step J c n).app W z = b • t := rfl
  refine ⟨W,h,hxW,?_⟩
  change Q.val.map (homOfLE h).op (a • s) = Q.val.map (homOfLE h).op 0
  rw [Q.val.map_smul,← ht,map_zero (Q.val.map (homOfLE h).op).hom]
  change b • p.app W t = 0
  rw [← p.app_smul,← he]
  exact congrArg (fun g : modI (J ^ (n+1)) ⟶ Q => g.app W z) (cokernel.condition (step J c n))

lemma prodZero {R : Type u} [CommRing R] (J K : Ideal R)
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : K →ₗ[R] N) (h : ∀ a ∈ J, ∀ z : N, a • z = 0)
    (z : K) (hz : z.val ∈ J * K) : g z = 0 := by
  have le : J * K ≤ (LinearMap.ker g).map K.subtype := by
    conv_lhs => rw [← Ideal.span_eq (I := K),← Ideal.span_eq (I := J),Ideal.span_mul_span]
    rw [Ideal.span_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    refine ⟨a • (⟨b,hb⟩ : K),?_,rfl⟩
    change g (a • (⟨b,hb⟩ : K)) = 0
    rw [map_smul,h a ha]
  obtain ⟨w,hw,he⟩ := le hz
  have e : w = z := Subtype.ext he
  exact e ▸ (show g w = 0 from hw)

lemma stepMem (V : Y.affineOpens) (z : Γ(modI (J ^ (n+1)),V.val)) :
    incl (J ^ n) V.val ((step J c n).app V.val z) ∈ idealSections J V.val * powerSections J V.val n := by
  rw [SchemeFoundations.ClosedSubschemes.ideal_sections_on_affine,powerSections_affine,
    ← pow_succ',← powerSections_affine]
  exact (stepRange J c n V.val ((step J c n).app V.val z)).mp ⟨z,rfl⟩

omit [IsLocallyNoetherian Y] in
lemma localZero {M P N : Y.Modules} (f : M ⟶ P) (g : P ⟶ N)
    (h : ∀ V : Y.affineOpens, ∀ z, g.app V.val (f.app V.val z) = 0) : f ≫ g = 0 := by
  apply localExt
  intro U x hx
  obtain ⟨V,hV,hxV,hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  exact ⟨⟨V,hV⟩,hVU,hxV,h ⟨V,hV⟩⟩

lemma stepKilled {N : Y.Modules} (g : modI (J ^ n) ⟶ N)
    (h : IsAnnihilated J N) : step J c n ≫ g = 0 := by
  apply localZero
  intro W z
  exact prodZero (idealSections J W.val) (powerSections J W.val n)
    (g.val.app (Opposite.op W.val)).hom (h W.val) ((step J c n).app W.val z) (stepMem J c n W z)

/-- The quotient is the pushforward of the actual restriction. Its quotient
map corresponds to restricting sections along the closed immersion. -/
lemma layerIso :
    ∃ e : layer J c n ≅ (pushforward J.subschemeι).obj
        ((modulePullback J.subschemeι).obj (idealModule (J ^ n) (c n))),
      cokernel.π (step J c n) ≫ e.hom =
        (pullbackPushforwardAdjunction J.subschemeι).unit.app _ := by
  let f := step J c n
  let i := J.subschemeι
  let L := Scheme.Modules.pullback i
  let R := pushforward i
  let adj := pullbackPushforwardAdjunction i
  have hf : L.map f = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homAddEquiv_zero, Adjunction.homEquiv_unit, adj.unit_naturality]
    apply stepKilled J c n
    have h := closed_pushforward_annihilated i (L.obj (modI (J ^ n)))
    rw [J.ker_subschemeι] at h
    exact h
  have hp : IsIso (L.map (cokernel.π f)) := by
    let e := PreservesCokernel.iso L f ≪≫ cokernelIsoOfEq hf
    have h : L.map (cokernel.π f) ≫ e.hom = cokernel.π (0 : L.obj _ ⟶ L.obj _) := by
      simp [e]
    exact IsIso.of_isIso_fac_right h
  have := coherent_isQuasicoherent
    (SchemeFoundations.CoherentModules.coherent_kernel_cokernel f (cohIdeal _).choose_spec
      (cohIdeal _).choose_spec).2
  have hu : IsIso (adj.unit.app (cokernel f)) := closed_unit_isIso i _ (by
    rw [J.ker_subschemeι]
    exact layerKilled J c n)
  refine ⟨asIso (adj.unit.app (cokernel f)) ≪≫ (R.mapIso (asIso (L.map (cokernel.π f)))).symm,?_⟩
  change cokernel.π f ≫ adj.unit.app (cokernel f) ≫ R.map (inv (L.map (cokernel.π f))) = _
  rw [← Category.assoc,← adj.unit_naturality,Category.assoc,Functor.map_inv,IsIso.hom_inv_id,Category.comp_id]

attribute [local instance] HasDerivedCategory.standard
lemma fibreH1 (hv : Subsingleton ((cohomology (X := Y) ⊤ 1).obj (layer J c n))) :
    Subsingleton ((cohomology (X := J.subscheme) ⊤ 1).obj
      ((modulePullback J.subschemeι).obj (idealModule (J ^ n) (c n)))) := by
  let i := J.subschemeι
  let F := (modulePullback i).obj (idealModule (J ^ n) (c n))
  obtain ⟨e,_⟩ := layerIso J c n
  have hz := (ModuleCat.isZero_iff_subsingleton.mpr hv).of_iso ((cohomology ⊤ 1).mapIso e.symm)
  obtain ⟨L,hL⟩ := ZCoh.affineComparison i ⊤
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have he := hL F (coherent_isQuasicoherent (closed_pullback_coherent i _ (cohIdeal _).choose_spec)) 1
  have ans := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso
    (asIso ((Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue i ⊤ L 1).app F)).symm)
  exact ans
end Restriction

theorem result : Specs.GeoVolumeTwo.RationalBlowup.result.{u} := by
  intro R _ _ _ _ _ hd hs hr
  let B := blowup (Spec R) (center R)
  obtain ⟨hB,hf,hm,hp,hsec⟩ := normalizedBlowup R hd hs hr
  let f := fromNormalization B.left
  let p := f ≫ B.hom
  have : IsIntegral (normalization B.left) := hm.1.2.1
  have : IsProper p := hm.1.2.2.1
  have : IsLocallyNoetherian (normalization B.left) := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace (normalization B.left) := QuasiCompact.compactSpace_of_compactSpace p
  have : Surjective f := ⟨SchemeFoundations.NormalizationAffineComparison.surjective_fromNormalization _⟩
  have hi : IsIso f := by
    apply descent f _ (blowupCover (center R))
    intro n z hz
    have he : imageIdeal (imageIdeal (center R) B.hom) f = imageIdeal (center R) p :=
      (Scheme.IdealSheafData.comap_comp _ _ _).symm
    rw [he,(hsec.2 n).1] at hz
    have := hsec.1
    obtain ⟨w,hw,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso R).inv ≫ p.appTop)).surjective).mp hz
    refine ⟨((Scheme.ΓSpecIso R).inv ≫ B.hom.appTop) w,?_,rfl⟩
    apply included (extendedPow (extendedCenter R B.hom) n)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hw
  exact ⟨hB,hf,hi,hsec,afterNormal R hd hs hr hi⟩

end GeoVolumeTwo.RationalBlowup
