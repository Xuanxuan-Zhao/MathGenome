import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open GeoVolumeTwo (IsRelativelyAmple IsVeryAmple ClassicallyProjective)
open private nonvanishing_iso positiveSectionPower positiveSectionPower_nonvanishing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing pullbackPowerIso powerIsLineBundle
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open private pullback_of_chartCoordinates
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmpleProjectiveImmersion
open private variableSection variable_glues nonvanishing_variable
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private moduleHom_naturality
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private appLE_comp_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion

universe u
noncomputable section
namespace AmpleLemmas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
variable {X Y S : Scheme.{u}}

def linePower (L : LineBundle X) (n : ℕ) : LineBundle X :=
  ⟨tensorPower L.val n, powerIsLineBundle L n⟩

lemma classPower (L : LineBundle X) (n : ℕ) :
    picClass (linePower L n) = picClass L ^ n := by
  exact (GeoVolumeTwo.LineMaps.powerClass L (Int.ofNat n)).trans (zpow_natCast _ _)

lemma powerIso {L M : LineBundle X} {n : ℕ}
    (e : M.val ≅ tensorPower L.val n) (m : ℕ) :
    Nonempty (tensorPower M.val m ≅ tensorPower L.val (n * m)) := by
  have h : picClass M = picClass (linePower L n) := Quotient.sound (s := lineBundleIso X)
    (a := M) (b := linePower L n) ⟨e⟩
  apply Quotient.exact (s := lineBundleIso X) (a := linePower M m) (b := linePower L (n*m))
  change picClass _ = picClass _
  rw [classPower, h, classPower, classPower, pow_mul]

lemma transfer {M L : LineBundle X} [CompactSpace X]
    (h : ∀ U ∈ ampleOpens M.val, U ∈ ampleOpens L.val) (a : IsAmple M) : IsAmple L := by
  apply SectionDenominators.ampleBasis
  intro x
  obtain ⟨U,hx⟩ := a.isOpenCover.exists_mem x
  exact ⟨_, h _ U.property, hx⟩

theorem _root_.GeoVolumeTwo.Ample.powers : Specs.GeoVolumeTwo.Ample.powers.{u} := by
  rintro X _ L M n hn ⟨e⟩
  constructor
  · apply transfer
    rintro U ⟨ha,m,hm,s,hs⟩
    obtain ⟨d⟩ := powerIso (M := M) (L := L) e m
    exact ⟨ha,n*m,Nat.mul_pos hn hm,_,(nonvanishing_iso (powerIsLineBundle M _)
      (powerIsLineBundle L _) d s).trans hs⟩
  · apply transfer
    rintro U ⟨ha,m,hm,s,hs⟩
    obtain ⟨d⟩ := powerIso (M := M) (L := L) e m
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨ha,m,hm,_,(nonvanishing_iso (powerIsLineBundle L _) (powerIsLineBundle M _)
      d.symm (positiveSectionPower m s b)).trans
        ((positiveSectionPower_nonvanishing L.property m s b).trans hs)⟩

lemma ampleIso [CompactSpace X] {L M : LineBundle X} (e : M.val ≅ L.val) :
    IsAmple M ↔ IsAmple L :=
  GeoVolumeTwo.Ample.powers L M 1 Nat.one_pos ⟨e ≪≫ (LineBundles.tensorUnitLeft L.val).symm⟩

lemma isLineOfIso {M N : X.Modules} (e : M ≅ N) (h : IsLineBundle N) : IsLineBundle M := by
  intro x
  obtain ⟨U,hU,⟨d⟩⟩ := h x
  exact ⟨U,hU,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ d⟩⟩

lemma universalOpens {n : ℕ} {C : StandardCharts S n}
    {q : Tuple (projectiveSpace S n).left n} (hq : IsUniversal C q) (i : Fin (n+1)) :
    nonvanishing (q.sectionAt i) = C.opens i := by
  obtain ⟨G,_,d,e,he,a,ha⟩ := hq
  have h := LineBundles.pullbackIsLineBundle e.hom.left _ q.line.property
  have hM := isLineOfIso a.symm h
  have heq : a.hom.app ⊤ (pullSection e.hom.left (q.sectionAt i)) = variableSection d i := by
    apply (variable_glues d i).unique _ (variable_glues d i).exists.choose_spec
    intro U
    rw [moduleHom_naturality]
    exact ha U i
  have hpre : e.hom.left ⁻¹ᵁ nonvanishing (q.sectionAt i) = e.hom.left ⁻¹ᵁ C.opens i := by
    rw [← pullSection_nonvanishing e.hom.left q.line.property]
    exact (nonvanishing_iso h hM a (pullSection e.hom.left (q.sectionAt i))).symm.trans
      ((congrArg (nonvanishing (M := _)) heq).trans (nonvanishing_variable d e he hM i))
  have hi : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg Over.Hom.left e.inv_hom_id
  simpa only [← Scheme.Hom.comp_preimage, hi, Scheme.Hom.id_preimage] using
    congrArg (fun U => e.inv.left ⁻¹ᵁ U) hpre

theorem _root_.GeoVolumeTwo.Ample.converse : Specs.GeoVolumeTwo.Ample.converse.{u} := by
  rintro X S _ p _ L ⟨n,C,q,j,hq,hj,⟨e⟩⟩
  apply SectionDenominators.ampleBasis
  intro x
  have hx : j.left x ∈ (⨆ i, C.opens i) := C.cover.symm ▸ trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨a,_,_⟩ := C.affineCoordinates i
  have ha : IsAffineOpen (C.opens i) := IsAffine.of_isIso ((C.affineIso i) ≪≫ a).hom
  let b := e ≪≫ (LineBundles.tensorUnitLeft L.val).symm
  refine ⟨_,⟨ha.preimage j.left,1,Nat.one_pos, b.hom.app ⊤ (pullSection j.left (q.sectionAt i)),?_⟩,hi⟩
  exact (nonvanishing_iso (LineBundles.pullbackIsLineBundle j.left _ q.line.property)
    (powerIsLineBundle L 1) b _).trans ((pullSection_nonvanishing j.left q.line.property _).trans
      (congrArg (fun U => j.left ⁻¹ᵁ U) (universalOpens hq i)))

def restriction (L : LineBundle X) (U : X.Opens) : LineBundle U.toScheme :=
  ⟨L.val.restrict U.ι, isLineOfIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.val)
    (LineBundles.pullbackIsLineBundle U.ι _ L.property)⟩

lemma restrictPower (L : LineBundle X) (U : X.Opens) (n : ℕ) :
    Nonempty ((tensorPower L.val n).restrict U.ι ≅ tensorPower (restriction L U).val n) := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.val
  let K := LineBundles.pullbackLineBundle U.ι L
  obtain ⟨b⟩ := powerIso (M := K) (L := restriction L U) (n := 1)
    (a.symm ≪≫ (LineBundles.tensorUnitLeft _).symm) n
  exact ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫ pullbackPowerIso U.ι L n ≪≫
    b ≪≫ eqToIso (congrArg (tensorPower (restriction L U).val) (one_mul n))⟩

theorem _root_.GeoVolumeTwo.Ample.relativePowers : Specs.GeoVolumeTwo.Ample.relativePowers.{u} := by
  rintro X S p L M n hn ⟨e⟩
  have h (U : X.Opens) [CompactSpace U.toScheme] :
      IsAmple (restriction M U) ↔ IsAmple (restriction L U) := by
    obtain ⟨b⟩ := restrictPower L U n
    exact GeoVolumeTwo.Ample.powers _ _ n hn ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ b⟩
  constructor <;> intro a s <;> obtain ⟨U,hs,hc,_,ha⟩ := a s
  · exact ⟨U,hs,hc,(restriction L _).property,(h _).mp ha⟩
  · exact ⟨U,hs,hc,(restriction M _).property,(h _).mpr ha⟩

def restrictComp (L : LineBundle X) (f : Y ⟶ X) (U : X.Opens)
    (M : LineBundle Y) (e : M.val ≅ (Scheme.Modules.pullback f).obj L.val) :
    (restriction M (f ⁻¹ᵁ U)).val ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (restriction L U).val :=
  (Scheme.Modules.restrictFunctorIsoPullback _).app M.val ≪≫
  (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).mapIso e ≪≫
  (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app L.val ≪≫
  eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj L.val)
    (morphismRestrict_ι f U).symm) ≪≫
  ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app L.val).symm ≪≫
  (Scheme.Modules.pullback (f ∣_ U)).mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.val).symm

theorem _root_.GeoVolumeTwo.Ample.relativeFinite : Specs.GeoVolumeTwo.Ample.relativeFinite.{u} := by
  rintro Y X S p f _ L M ⟨e⟩ a s
  obtain ⟨U,hs,hc,_,ha⟩ := a s
  let V := p ⁻¹ᵁ U.1
  letI : CompactSpace (f ⁻¹ᵁ V).toScheme := QuasiCompact.compactSpace_of_compactSpace (f ∣_ V)
  obtain ⟨K,hK,hA,_⟩ := FinitePullbackAmple.pullbackAmple (f ∣_ V) (restriction L V) ha
  exact ⟨U,hs,inferInstanceAs (CompactSpace (f ⁻¹ᵁ V).toScheme),(restriction M _).property,
    (ampleIso (M := restriction M (f ⁻¹ᵁ V)) (L := K) (restrictComp L f V M e ≪≫
      eqToIso hK.symm)).mpr hA⟩

lemma compChart {T : Scheme.{u}} {p : X ⟶ S} {n : ℕ}
    {C : StandardCharts T n} {D : StandardCharts S n} {t : Tuple X n}
    {k : Over.mk p ⟶ projectiveSpace S n}
    (hk : HasChartCoordinates D t k)
    (g : (projectiveSpace S n).left ⟶ (projectiveSpace T n).left)
    (hcoord : ∀ i, ∃ h : D.opens i = g ⁻¹ᵁ C.opens i,
        ∀ r, g.appLE (C.opens i) (D.opens i) h.le (C.coord i r) = D.coord i r)
    {q : X ⟶ T} (w : (k.left ≫ g) ≫ (projectiveSpace T n).hom = q) :
    HasChartCoordinates C t (Over.homMk (U := Over.mk q) (k.left ≫ g) w) := by
    intro i
    obtain ⟨h,he⟩ := hk i
    obtain ⟨a,b⟩ := hcoord i
    refine ⟨h.trans (congrArg (fun V => k.left ⁻¹ᵁ V) a), fun r => ?_⟩
    have eq := appLE_comp_apply k.left g a.le h.le (C.coord i r)
    rw [b] at eq
    exact (he r).trans (congrArg (fun c : Γ(X, nonvanishing (t.sectionAt i)) =>
      c • Specs.SchemeFoundations.ProjTwistingLine.restrictModule le_top (t.sectionAt i)) eq.symm)

open Specs.SchemeFoundations.SectionDenominators
open private sectionOnOpen_tensor restrictPullbackSection nonvanishing_criterion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private sectionOnOpen_bijective global_extend unit_section_frame
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private lineBundle_quasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration

lemma sectionRestrict {M : X.Modules} (h : IsLineBundle M) (U : X.Opens)
    (v : Section M ⊤) :
    nonvanishing (sectionOnOpen (restrictSection (homOfLE (le_top : U ≤ ⊤)) v)) =
      U.ι ⁻¹ᵁ nonvanishing v := by
  let e := ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm
  have eq : e.hom.app ⊤ (pullSection U.ι v) =
      sectionOnOpen (restrictSection (homOfLE (le_top : U ≤ ⊤)) v) := by
    refine (restrictPullbackSection U.ι M ⊤ v).trans ?_
    exact (LineBundles.restrictSection_comp (homOfLE (show
      U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ U by simp)) (homOfLE le_top) v).symm
  rw [← eq]
  exact (nonvanishing_iso (LineBundles.pullbackIsLineBundle U.ι _ h)
    (restriction ⟨M,h⟩ U).property e _).trans (pullSection_nonvanishing _ h _)

lemma sectionTensor {M N : X.Modules} (hM : IsLineBundle M) (hN : IsLineBundle N)
    {U : X.Opens} (s : Section M U) (t : Section N U) :
    nonvanishing (sectionOnOpen (tensorSection M N U s t)) =
      nonvanishing (sectionOnOpen s) ⊓ nonvanishing (sectionOnOpen t) := by
  have a := (restriction ⟨M,hM⟩ U).property
  have b := (restriction ⟨N,hN⟩ U).property
  have c := (restriction ⟨_,LineBundles.tensorIsLineBundle X M N hM hN⟩ U).property
  rw [← sectionOnOpen_tensor]
  exact (nonvanishing_iso (LineBundles.tensorIsLineBundle _ _ _ a b) c
    (LineBundles.tensorRestrictIso U.ι M N).symm _).trans
      (LineBundles.nonvanishing_tensor a b _ _)

def untwist (M : X.Modules) (n : ℕ) : twist M (unit X) n ≅ M :=
  match n with
  | 0 => Iso.refl _
  | n+1 => LineBundles.tensorUnitRight _ ≪≫ untwist M n

lemma advanceOpen {M : X.Modules} (hM : IsLineBundle M)
    {U : X.Opens} (t : Section (unit X) U)
    (ht : nonvanishing (sectionOnOpen t) = ⊤) (v : Section M U) (n : ℕ) :
    nonvanishing (sectionOnOpen (advance (F := M) t 0 n n.zero_le v)) =
      nonvanishing (sectionOnOpen v) := by
  induction n with
  | zero => rw [advance_self]
  | succ n ih =>
    rw [advance_succ t n.zero_le, multiply_apply]
    exact (sectionTensor (isLineOfIso (untwist M n) hM) (LineBundles.unitIsLineBundle X)
      _ t).trans (by rw [ht,inf_top_eq]; exact ih)

/-- Clear denominators and multiply once more to force vanishing off D(t). -/
lemma extendOpen [CompactSpace X] [QuasiSeparatedSpace X]
    (M : LineBundle X) (t : Section (unit X) ⊤)
    (v : Section (M.val.restrict (nonvanishing t).ι) ⊤) :
    ∃ w : Section M.val ⊤, nonvanishing w = (nonvanishing t).ι ''ᵁ nonvanishing v := by
  let U := nonvanishing t
  obtain ⟨s,rfl⟩ := (sectionOnOpen_bijective M.val U).surjective v
  have hu := LineBundles.unitIsLineBundle X
  obtain ⟨n,w,hw⟩ := global_extend (lineBundle_quasicoherent M.property) hu t s
  let a := restrictSection (homOfLE (le_top : U ≤ ⊤)) t
  have ha : nonvanishing (sectionOnOpen a) = ⊤ :=
    (sectionRestrict hu U t).trans U.ι_preimage_self
  have hw' : restrictSection (homOfLE (le_top : U ≤ ⊤)) w =
      advance (F := M.val) a 0 n n.zero_le s := hw
  have hW := isLineOfIso (untwist M.val n) M.property
  have he : U.ι ⁻¹ᵁ nonvanishing w = nonvanishing (sectionOnOpen s) := by
    rw [← sectionRestrict hW U w, hw']
    exact advanceOpen M.property a ha s n
  let e := untwist M.val (n+1)
  let z := tensorSection _ _ ⊤ w t
  refine ⟨e.hom.app ⊤ z, (nonvanishing_iso (isLineOfIso e M.property) M.property e z).trans ?_⟩
  refine (LineBundles.nonvanishing_tensor hW hu w t).trans ?_
  rw [← he, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_comm _ _

lemma ampleOpenImmersion (i : Y ⟶ X) [IsOpenImmersion i] [CompactSpace X] [CompactSpace Y]
    (L : LineBundle X) (h : IsAmple L) :
    IsAmple (LineBundles.pullbackLineBundle i L) := by
  apply SectionDenominators.ampleBasis
  intro y
  have hy : i y ∈ i.opensRange := ⟨y,rfl⟩
  obtain ⟨U,⟨ha,n,hn,s,rfl⟩,hx,hle⟩ := Opens.isBasis_iff_nbhd.mp h hy
  let e := pullbackPowerIso i L n
  refine ⟨_,⟨ha.preimage_of_isOpenImmersion i hle,n,hn,e.hom.app ⊤ (pullSection i s),?_⟩,hx⟩
  exact (nonvanishing_iso (LineBundles.pullbackIsLineBundle i _ (powerIsLineBundle L _))
    (powerIsLineBundle (LineBundles.pullbackLineBundle i L) _) e _).trans
    (pullSection_nonvanishing i (powerIsLineBundle L _) s)

lemma subOpen (L : LineBundle X) (i : Y ⟶ X) [IsOpenImmersion i]
    (U : X.Opens) (W : Y.Opens) (hw : W ≤ i ⁻¹ᵁ U)
    [CompactSpace U.toScheme] [CompactSpace W.toScheme] (ha : IsAmple (restriction L U))
    (K : LineBundle Y) (e : K.val ≅ L.val.restrict i) : IsAmple (restriction K W) := by
  let j := i.resLE U W hw
  haveI : IsOpenImmersion j := by unfold j Scheme.Hom.resLE; infer_instance
  let b : (restriction K W).val ≅ (LineBundles.pullbackLineBundle j (restriction L U)).val :=
    (Scheme.Modules.restrictFunctor W.ι).mapIso e ≪≫
    ((Scheme.Modules.restrictFunctorComp W.ι i).app L.val).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr (i.resLE_comp_ι hw).symm).app L.val ≪≫
    (Scheme.Modules.restrictFunctorComp j U.ι).app L.val ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback j).app _
  exact (ampleIso (M := restriction K W) (L := LineBundles.pullbackLineBundle j (restriction L U))
    b).mpr (ampleOpenImmersion j _ ha)

lemma unitOpen (r : Γ(X, ⊤)) :
    nonvanishing (M := unit X) (U := ⊤) r = X.basicOpen r := by
  apply SetLike.ext
  intro x
  apply nonvanishing_criterion (LineBundles.unitIsLineBundle X) _
    (show Section (unit X) ⊤ from (1 : Γ(X, ⊤))) (unit_section_frame ⊤)
    le_rfl le_rfl r _ x trivial
  rw [LineBundles.restrictSection_self,LineBundles.restrictSection_self]
  exact (mul_one r).symm

lemma principalCover [CompactSpace X] [QuasiSeparatedSpace X] (L : LineBundle X)
    (h : ∀ x : X, ∃ (t : Section (unit X) ⊤), x ∈ nonvanishing t ∧
      ∃ hc : CompactSpace (nonvanishing t).toScheme, @IsAmple _ hc (restriction L (nonvanishing t))) :
    IsAmple L := by
  apply SectionDenominators.ampleBasis
  intro x
  obtain ⟨t,hx,hc,ha⟩ := h x
  let U := nonvanishing t
  let y : U.toScheme := ⟨x,hx⟩
  obtain ⟨V,⟨hv,n,hn,s,rfl⟩,hy,_⟩ :=
    Opens.isBasis_iff_nbhd.mp ha (U := ⊤) (x := y) trivial
  obtain ⟨e⟩ := restrictPower L U n
  obtain ⟨w,hw⟩ := extendOpen (linePower L n) t (e.inv.app ⊤ s)
  have he : nonvanishing (e.inv.app ⊤ s) = nonvanishing s :=
    nonvanishing_iso (powerIsLineBundle (restriction L U) n)
      (restriction (linePower L n) U).property e.symm s
  exact ⟨_,⟨hv.image_of_isOpenImmersion U.ι,n,hn,w,hw.trans
    (congrArg (fun V => U.ι ''ᵁ V) he)⟩,⟨y,hy,rfl⟩⟩

lemma chartComparison {T : Scheme.{u}} (f : S ⟶ T) {n : ℕ}
    (C : StandardCharts T n) (D : StandardCharts S n) :
    ∃ g : (projectiveSpace S n).left ⟶ (projectiveSpace T n).left,
      g ≫ (projectiveSpace T n).hom = (projectiveSpace S n).hom ≫ f ∧
      ∀ i, ∃ h : D.opens i = g ⁻¹ᵁ C.opens i,
        ∀ r, g.appLE (C.opens i) (D.opens i) h.le (C.coord i r) = D.coord i r := by
  obtain ⟨a,g,h⟩ := RelativeProjectiveSpace.baseChange f n C D
  have hp := h.2.2.2.2.1
  exact ⟨g,hp.w,h.2.2.2.2.2⟩

lemma transportChart {T : Scheme.{u}} (p : X ⟶ S) (f : S ⟶ T) {n : ℕ}
    (C : StandardCharts T n) (t : Tuple X n)
    (j : Over.mk (p ≫ f) ⟶ projectiveSpace T n)
    (hj : HasChartCoordinates C t j) (hi : IsImmersion j.left) :
    ∃ (D : StandardCharts S n) (k : Over.mk p ⟶ projectiveSpace S n),
      HasChartCoordinates D t k ∧ IsImmersion k.left := by
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨g,hg,hcoord⟩ := chartComparison f C D
  obtain ⟨k,hk,_⟩ := RepresentableProjectivePoints.chartMap D (Over.mk p) t
  have w : (k.left ≫ g) ≫ (projectiveSpace T n).hom = p ≫ f :=
    (Category.assoc _ _ _).trans ((congrArg (k.left ≫ ·) hg).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (Over.w k))))
  have hl := compChart (C := C) (D := D) (p := p) (q := p ≫ f) (k := k) hk g hcoord w
  have he := (RepresentableProjectivePoints.chartMap C (Over.mk (p ≫ f)) t).unique hl hj
  haveI : IsImmersion (k.left ≫ g) := (congrArg (fun z => IsImmersion (Over.Hom.left z)) he).mpr hi
  exact ⟨D,k,hk,IsImmersion.of_comp k.left g⟩

open private proper_immersion_isClosed
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmpleProjectiveImmersion

theorem _root_.GeoVolumeTwo.Ample.embedding : Specs.GeoVolumeTwo.Ample.embedding.{u} := by
  intro X S _ _ p _ _ L
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  intro hL
  letI : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian (X := S) ⟨⊤,isAffineOpen_top _⟩
  obtain ⟨d,hd,hm⟩ := AmpleProjectiveImmersion.eventualProjectiveImmersion
    _ X (p ≫ S.isoSpec.hom) L hL
  have H : Specs.GeoVolumeTwo.Ample.EmbedsEventually p L := by
    refine ⟨d,hd,fun m h => ?_⟩
    obtain ⟨n,C,_,t,j,ht,_,_,hj,hi,_⟩ := hm m h
    obtain ⟨D,k,hk,hki⟩ := transportChart p S.isoSpec.hom C t j hj hi
    obtain ⟨q,hq,ha⟩ := RepresentableProjectivePoints.universalTuple S n D
    refine ⟨n,D,q,t,k,ht,hq,pullback_of_chartCoordinates ha hk,hk,hki,fun hp => ?_⟩
    haveI : IsProper (Over.mk p).hom := hp
    exact proper_immersion_isClosed k
  refine ⟨H,fun hp => ?_⟩
  obtain ⟨r,_,hr⟩ := H
  obtain ⟨n,_,_,_,j,_,_,_,_,_,hc⟩ := hr r le_rfl
  exact ⟨n,j.left,hc hp,Over.w j⟩

theorem _root_.GeoVolumeTwo.Ample.finite : Specs.GeoVolumeTwo.Ample.finite.{u} := by
  refine ⟨FinitePullbackAmple.pullbackAmple,FinitePullbackAmple.principalOpens,?_⟩
  rintro Y X S _ _ p f _ ⟨n,i,hi,he⟩
  haveI := ProperProjectiveSpace.isProper S n
  haveI : IsProper p := he ▸ (inferInstanceAs (IsProper (i ≫ (projectiveSpace S n).hom)))
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨q,hq,_⟩ := RepresentableProjectivePoints.universalTuple S n C
  have ha := GeoVolumeTwo.Ample.converse p (LineBundles.pullbackLineBundle i q.line)
    ⟨n,C,q,Over.homMk i he,hq,hi,⟨Iso.refl _⟩⟩
  obtain ⟨M,_,hM,_⟩ := FinitePullbackAmple.pullbackAmple f _ ha
  exact (GeoVolumeTwo.Ample.embedding (f ≫ p) M hM).2 inferInstance

theorem _root_.GeoVolumeTwo.Ample.relativeConverse :
    Specs.GeoVolumeTwo.Ample.relativeConverse.{u} := by
  intro X S p _ L h s
  obtain ⟨U,hs,hK,hv⟩ := h s
  haveI : IsAffine U.1.toScheme := U.2
  letI := QuasiCompact.compactSpace_of_compactSpace (p ∣_ U.1)
  exact ⟨U,hs,_,hK,GeoVolumeTwo.Ample.converse (p ∣_ U.1) _ hv⟩


/-- A principal neighbourhood in an arbitrary affine of the base can be
chosen inside one of the affines witnessing relative ampleness. -/
lemma affineRestriction [IsLocallyNoetherian S] (p : X ⟶ S)
    [LocallyOfFiniteType p] [QuasiCompact p] (L : LineBundle X)
    (a : IsRelativelyAmple p L) (U : S.affineOpens)
    [CompactSpace (p ⁻¹ᵁ U.1).toScheme] :
    IsAmple (restriction L (p ⁻¹ᵁ U.1)) := by
  haveI : IsAffine U.1.toScheme := U.2
  let Z := (p ⁻¹ᵁ U.1).toScheme
  let q := p ∣_ U.1
  haveI : AlgebraicGeometry.IsNoetherian Z :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian q
      toCompactSpace := inferInstanceAs (CompactSpace (p ⁻¹ᵁ U.1).toScheme) }
  apply principalCover
  intro x
  obtain ⟨V,hx,hc,_,hv⟩ := a (U.1.ι (q x))
  obtain ⟨r,hr,hy⟩ := (isAffineOpen_top U.1.toScheme).exists_basicOpen_le
    (V := U.1.ι ⁻¹ᵁ V.1) ⟨q x,hx⟩ trivial
  let t : Section (unit Z) ⊤ := q.app ⊤ r
  have he : nonvanishing t = q ⁻¹ᵁ U.1.toScheme.basicOpen r :=
    (unitOpen (q.app ⊤ r)).trans (q.preimage_basicOpen r).symm
  have hw : nonvanishing t ≤ (p ⁻¹ᵁ U.1).ι ⁻¹ᵁ p ⁻¹ᵁ V.1 := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, he]
    exact q.preimage_mono hr
  haveI : CompactSpace (nonvanishing t).toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (α := Z) (nonvanishing t : Set Z))
  refine ⟨t,he.symm ▸ (show x ∈ q ⁻¹ᵁ U.1.toScheme.basicOpen r from hy),inferInstance,?_⟩
  exact subOpen L (p ⁻¹ᵁ U.1).ι (p ⁻¹ᵁ V.1) (nonvanishing t) hw hv
    (restriction L (p ⁻¹ᵁ U.1)) (Iso.refl _)

theorem _root_.GeoVolumeTwo.Ample.relative : Specs.GeoVolumeTwo.Ample.relative.{u} := by
  intro X S _ p _ _ L
  constructor
  · intro h U
    haveI : IsAffine U.1.toScheme := U.2
    letI := QuasiCompact.compactSpace_of_compactSpace (p ∣_ U.1)
    have a := affineRestriction p L h U
    obtain ⟨emb,pr⟩ := GeoVolumeTwo.Ample.embedding (p ∣_ U.1) (restriction L _) a
    exact ⟨_,(restriction L _).property,a,emb,fun hp => pr inferInstance⟩
  · intro h s
    obtain ⟨U,hU,hs,_⟩ := exists_isAffineOpen_mem_and_subset
      (show s ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨hc,hK,ha,_⟩ := h ⟨U,hU⟩
    exact ⟨⟨U,hU⟩,hs,hc,hK,ha⟩

/-- In the proper case the tuple gives precisely the very ample structure
of the shared line-bundle interface. -/
lemma eventuallyVeryAmple [IsAffine S] (p : X ⟶ S) [IsProper p] (L : LineBundle X)
    (h : Specs.GeoVolumeTwo.Ample.EmbedsEventually p L) :
    ∃ d : ℕ, 0 < d ∧ ∀ m ≥ d, IsVeryAmple p (linePower L m) := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d,hd,fun m hdm => ?_⟩
  obtain ⟨n,C,q,t,j,ht,hq,⟨e,_⟩,_,_,hj⟩ := hm m hdm
  exact ⟨n,C,q,j,hq,hj inferInstance,⟨e ≪≫ eqToIso ht⟩⟩

theorem projectiveOverProperAmple [IsAffine S] [IsLocallyNoetherian S]
    (p : X ⟶ S) [IsProper p] (f : Y ⟶ X) [IsFinite f] (L : LineBundle X)
    (h : letI := QuasiCompact.compactSpace_of_compactSpace p
         IsAmple L) :
    ClassicallyProjective (f ≫ p) ∧
      ∃ d : ℕ, 0 < d ∧ ∀ m ≥ d,
        IsVeryAmple (f ≫ p) (linePower (LineBundles.pullbackLineBundle f L) m) := by
  letI := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨K,hK,ha,_⟩ := FinitePullbackAmple.pullbackAmple f L h
  have he : K = LineBundles.pullbackLineBundle f L := Subtype.ext hK
  subst K
  obtain ⟨emb,pr⟩ := GeoVolumeTwo.Ample.embedding (f ≫ p) _ ha
  exact ⟨pr inferInstance,eventuallyVeryAmple _ _ emb⟩

/-- The model applies to every universal tuple, with the named coordinates. -/
theorem finiteProjectiveSpace [IsAffine S] [IsLocallyNoetherian S]
    {n : ℕ} (C : StandardCharts S n) (q : Tuple (projectiveSpace S n).left n)
    (hq : IsUniversal C q) (f : Y ⟶ (projectiveSpace S n).left) [IsFinite f] :
    (∀ i, nonvanishing (q.sectionAt i) = C.opens i ∧ IsAffineOpen (f ⁻¹ᵁ C.opens i) ∧
      nonvanishing (pullSection f (q.sectionAt i)) = f ⁻¹ᵁ C.opens i) ∧
    (∃ hc : CompactSpace Y, @IsAmple _ hc (LineBundles.pullbackLineBundle f q.line)) ∧
    ClassicallyProjective (f ≫ (projectiveSpace S n).hom) := by
  haveI := ProperProjectiveSpace.isProper S n
  letI := QuasiCompact.compactSpace_of_compactSpace (f ≫ (projectiveSpace S n).hom)
  have h (i : Fin (n+1)) : IsAffineOpen (f ⁻¹ᵁ C.opens i) := by
    obtain ⟨a,_,_⟩ := C.affineCoordinates i
    exact (show IsAffineOpen (C.opens i) from IsAffine.of_isIso ((C.affineIso i) ≪≫ a).hom).preimage f
  have ha : IsAmple (LineBundles.pullbackLineBundle f q.line) := by
    apply SectionDenominators.ampleBasis
    intro y
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show f y ∈ ⨆ i, C.opens i from C.cover.symm ▸ trivial)
    let K := LineBundles.pullbackLineBundle f q.line
    let e := (LineBundles.tensorUnitLeft K.val).symm
    refine ⟨_,⟨h i,1,Nat.one_pos,e.hom.app ⊤ (pullSection f (q.sectionAt i)),?_⟩,hi⟩
    exact (nonvanishing_iso K.property (powerIsLineBundle K 1) e _).trans
      ((pullSection_nonvanishing f q.line.property _).trans
        (congrArg (fun U => f ⁻¹ᵁ U) (universalOpens hq i)))
  refine ⟨fun i => ⟨universalOpens hq i,h i,?_⟩,⟨_,ha⟩,
    (GeoVolumeTwo.Ample.embedding (f ≫ (projectiveSpace S n).hom) _ ha).2 inferInstance⟩
  rw [pullSection_nonvanishing f q.line.property, universalOpens hq i]

end AmpleLemmas
