import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LocalNormalization
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NORMAL_LOCUS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphClosure
noncomputable section
open TopologicalSpace Topology Opposite
universe u
namespace FourVolumes.AN05.LocalNormalization
open GraphModel
variable {X : TopCat.{u}} {A : ComplexSpace X} {U : Opens X} {r : ℕ}
  {Y : Set (U × Cn r)} {f : Fin r → weakSections A U}

variable [FirstCountableTopology U]

lemma closedProjection (A : ComplexSpace X) (fin : FiniteOver U Y) :
    IsClosedMap (fun y : Y => y.val.1) := by
  let := A.hausdorff
  apply IsProperMap.isClosedMap
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨continuous_fst.comp continuous_subtype_val, fun {K} hK => ?_⟩
  rw [Subtype.isCompact_iff]
  convert fin.1 K hK using 1
  ext p
  exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨y.property,h⟩,fun h => ⟨⟨p,h.1⟩,h.2,rfl⟩⟩

omit [FirstCountableTopology U] in
lemma denseRegular (cl : Y = closure (RegularGraph A U f))
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val}) :
    Dense {y : Y | RegularPoint A y.val.1.val} := by
  intro y
  apply closure_subtype.mpr
  have h := (Set.ext_iff.mp cl y.val).mp y.property
  rw [gr] at h
  refine closure_mono ?_ h
  intro p hp
  exact ⟨⟨p,hp.1⟩,hp.2,rfl⟩

lemma regularHomeomorph (fin : FiniteOver U Y) (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val}) :
    IsHomeomorph (fun y : {y : Y // RegularPoint A y.val.1.val} =>
        (⟨y.val.val.1.val,y.val.val.1.property,y.property⟩ : regPart A U)) := by
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨by fun_prop, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := IsEmbedding.subtypeVal.isInducing.isClosed_iff.mp hS
    let j : regPart A U → U := fun z => ⟨z.val,z.property.1⟩
    have cj : Continuous j := by unfold j; fun_prop
    convert (closedProjection A fin T hT).preimage cj using 1
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,he⟩
      have e : y.val.1.val = z.val := congrArg Subtype.val he
      exact ⟨⟨y,e.symm ▸ (show RegularPoint A z.val from z.property.2)⟩,hy,Subtype.ext e⟩
  · rintro ⟨⟨⟨a,w⟩,ha⟩,h⟩ ⟨⟨⟨b,v⟩,hb⟩,k⟩ eq
    have ab : a = b := Subtype.ext (congrArg (fun z : regPart A U => z.val) eq)
    subst b
    obtain ⟨_,hw⟩ := show (a,w) ∈ RegularGraph A U f from gr.symm ▸ ⟨ha,h⟩
    obtain ⟨_,hv⟩ := show (a,v) ∈ RegularGraph A U f from gr.symm ▸ ⟨hb,k⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (funext fun i => (constantResidue A a.val).injective
      ((hw i).symm.trans (hv i)))
  · intro z
    obtain ⟨w,hw⟩ := sur ⟨z.val,z.property.1⟩
    exact ⟨⟨⟨_,hw⟩,z.property.2⟩,rfl⟩

lemma shrinkNormal (normal : Expected.normalLocus.{u}) (A : ComplexSpace X)
    (fin : FiniteOver U Y) (B : ComplexSpace (TopCat.of Y)) (red : SpaceReduced B)
    (x : U) (center : ∀ y : Y, y.val.1 = x → NormalAt B y) :
    ∃ V : Opens X, x.val ∈ V ∧ V ≤ U ∧ ∀ y : Y, y.val.1.val ∈ V → NormalAt B y := by
  let S : Set Y := {y | ¬ NormalAt B y}
  let T := ((fun y : Y => y.val.1) '' S)ᶜ
  have ho : IsOpen T := (closedProjection A fin S (normal B red).1).isOpen_compl
  refine ⟨⟨Subtype.val '' T,U.isOpen.isOpenMap_subtype_val _ ho⟩,
    ⟨x,?_,rfl⟩,?_,?_⟩
  · rintro ⟨y,h,e⟩
    exact h (center y e)
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · rintro y ⟨z,hz,e⟩
    exact by_contra fun h => hz ⟨y,h,Subtype.ext e.symm⟩

omit [FirstCountableTopology U]
open TopCat.Presheaf

lemma graphFirstCountable {Z : Set (U × Cn r)} {h : U → ℂ}
    {B : ComplexSpace (TopCat.of Y)} (emb : Embedded A U Y Z h B) :
    FirstCountableTopology U := by
  obtain ⟨m,e,le,_⟩ := emb
  exact (e.embedding.comp (IsEmbedding.inclusion (show (U : Set X) ⊆ e.domain from le))).firstCountableTopology

open Filter CategoryTheory
set_option backward.isDefEq.respectTransparency.types false

lemma regularVanish {W : Opens X} (reg : W ≤ regularLocus A)
    (s : Scalars A.ring W) (van : ∀ x : X, ∀ hx : x ∈ W,
      ¬IsUnit (germ A.ring.obj W x hx s)) : s = 0 := by
  apply section_ext A.ring
  intro x hx
  obtain ⟨n,e,hx',hn⟩ := reg hx
  have ho : IsOpenEmbedding e.coord := by
    refine ⟨e.embedding,?_⟩
    rw [e.image]
    have : IsEmpty (Fin e.count) := hn.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    simpa using e.ambient.isOpen
  obtain ⟨V,g,hg,D,le,i,hD,loc⟩ := SpaceCharts.sectionExtension e ⟨x,hx'⟩ W hx s
  obtain ⟨hm,he⟩ := loc ⟨x,hD⟩
  rw [he]
  have z : ambientGerm g V.isOpen hg (e.coord ⟨x,hx'⟩) hm = 0 := by
    apply Subtype.ext
    refine Germ.coe_eq.mpr (show g =ᶠ[𝓝 (e.coord ⟨x,hx'⟩)] (fun _ => 0) from ?_)
    have op := ho.isOpenMap _ (D.isOpen.preimage
      (continuous_subtype_val : Continuous (Subtype.val : e.domain → X)))
    filter_upwards [op.mem_nhds ⟨⟨x,hx'⟩,hD,rfl⟩] with a ha
    obtain ⟨b,hb,rfl⟩ := ha
    obtain ⟨h,hgerm⟩ := loc ⟨b.val,hb⟩
    obtain ⟨v,_,ev,_,unit,_⟩ := (SpaceCharts.chartAlgebra e b).2
    have ez := (unit _).mpr (van _ (i hb))
    rw [hgerm,ev] at ez
    exact ez
  rw [z,map_zero]
  exact (map_zero (germ A.ring.obj W x hx).hom).symm

lemma pullInjective {B : ComplexSpace (TopCat.of Y)} (ν : HolomorphicMorphism B A)
    (proj : ∀ y : Y, ν.map y = y.val.1.val)
    (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (W : Opens X) (le : W ≤ regPart A U) :
    Function.Injective (ν.pull.hom.app (op W)) := by
  intro s t he
  apply sub_eq_zero.mp
  apply regularVanish (A := A) (le.trans inf_le_right)
  intro x hx
  obtain ⟨w,hw⟩ := sur ⟨x,(le hx).1⟩
  obtain ⟨y,rfl⟩ : ∃ y : Y, ν.map y = x := ⟨⟨_,hw⟩,proj _⟩
  intro hu
  have u := hu.map (analyticPullback B A ν.map ν.pull y).hom
  have heq : analyticPullback B A ν.map ν.pull y (germ A.ring.obj W _ hx (s-t)) = 0 := by
    unfold analyticPullback
    erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply W _ hx ν.pull.hom (s-t)]
    have hst : ν.pull.hom.app (op W) (s-t) = 0 :=
      (map_sub (ν.pull.hom.app (op W)).hom s t).trans (sub_eq_zero.mpr he)
    rw [hst]
    exact (congrArg _ (map_zero (germ (directImage ν.map B.ring).obj W _ hx).hom)).trans (map_zero (stalkPushforward RingCat ν.map B.ring.obj y).hom)
  let := B.localRing y
  exact not_isUnit_zero (heq ▸ (show IsUnit (analyticPullback B A ν.map ν.pull y
    (germ A.ring.obj W _ hx (s-t))) from u))

/-- Local lifts of sections agree on overlaps by injectivity on smaller opens. -/
lemma glueLifts {R S : Rings X} (q : R ⟶ S) (W : Opens X)
    (inj : ∀ V : Opens X, V ≤ W → Function.Injective (q.hom.app (op V)))
    (t : Scalars S W)
    (loc : ∀ x : W, ∃ (V : Opens X) (i : V ⟶ W) (s : Scalars R V),
      x.val ∈ V ∧ q.hom.app (op V) s = S.obj.map i.op t) :
    ∃ s : Scalars R W, q.hom.app (op W) s = t := by
  choose V i s hx hs using loc
  have cover : W ≤ iSup V := fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx _⟩
  have nat {D E : Opens X} (j : D ⟶ E) (a : Scalars R E) :
      q.hom.app (op D) (R.obj.map j.op a) =
      S.obj.map j.op (q.hom.app (op E) a) :=
    ConcreteCategory.congr_hom (q.hom.naturality j.op) a
  have comp (x : W) {D : Opens X} (j : D ⟶ V x) :
      q.hom.app (op D) (R.obj.map j.op (s x)) =
        S.obj.map (j ≫ i x).op t := by
    rw [nat,hs,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  have hc : IsCompatible R.obj V s := by
    intro x y
    apply inj _ (inf_le_left.trans (i x).le)
    exact (comp x (Opens.infLELeft _ _)).trans (comp y (Opens.infLERight _ _)).symm
  obtain ⟨a,ha,_⟩ := TopCat.Sheaf.existsUnique_gluing' R V W i cover s hc
  refine ⟨a,?_⟩
  apply section_ext S
  intro x h
  let z : W := ⟨x,h⟩
  have he := (nat (i z) a).symm.trans ((congrArg (q.hom.app (op (V z))) (ha z)).trans (hs z))
  have eg := congrArg (germ S.obj (V z) x (hx z)) he
  rw [germ_res_apply,germ_res_apply] at eg
  exact eg

lemma shrinkFiber [FirstCountableTopology U] {B : ComplexSpace (TopCat.of Y)}
    (ν : HolomorphicMorphism B A) (proj : ∀ y : Y, ν.map y = y.val.1.val)
    (fin : FiniteOver U Y) (x : U) (D : Opens (TopCat.of Y))
    (all : ∀ y : Y, ν.map y = x.val → y ∈ D) :
    ∃ V : Opens X, x.val ∈ V ∧ (Opens.map ν.map).obj V ≤ D := by
  let T := ((fun y : Y => y.val.1) '' (D : Set Y)ᶜ)ᶜ
  have ho : IsOpen T := (closedProjection A fin _ D.isOpen.isClosed_compl).isOpen_compl
  refine ⟨⟨Subtype.val '' T,U.isOpen.isOpenMap_subtype_val _ ho⟩,⟨x,?_,rfl⟩,?_⟩
  · rintro ⟨y,hy,e⟩
    exact hy (all y ((proj y).trans (congrArg Subtype.val e)))
  · rintro y ⟨z,hz,e⟩
    exact by_contra fun h => hz ⟨y,h,Subtype.ext ((proj y).symm.trans e.symm)⟩

lemma pullSurjective [FirstCountableTopology U] {B : ComplexSpace (TopCat.of Y)}
    (ν : HolomorphicMorphism B A) (proj : ∀ y : Y, ν.map y = y.val.1.val)
    (fin : FiniteOver U Y) (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (stalk : ∀ y : Y, RegularPoint A (ν.map y) →
      Function.Surjective (analyticPullback B A ν.map ν.pull y))
    (W : Opens X) (le : W ≤ regPart A U) :
    Function.Surjective (ν.pull.hom.app (op W)) := by
  intro t
  apply glueLifts ν.pull W (fun V i => pullInjective ν proj sur V (i.trans le)) t
  rintro ⟨x,hx⟩
  obtain ⟨w,hw⟩ := sur ⟨x,(le hx).1⟩
  obtain ⟨y,rfl⟩ : ∃ y : Y, ν.map y = x := ⟨⟨_,hw⟩,proj _⟩
  let P := Opens.map ν.map
  obtain ⟨a,ha⟩ := stalk y (le hx).2 (germ B.ring.obj (P.obj W) y hx t)
  obtain ⟨L,hl,s,rfl⟩ := exists_germ_eq A.ring.obj a
  have eq : germ B.ring.obj (P.obj L) y hl (ν.pull.hom.app (op L) s) =
      germ B.ring.obj (P.obj W) y hx t := by
    unfold analyticPullback at ha
    erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply L _ hl ν.pull.hom s] at ha
    have e := ConcreteCategory.congr_hom (stalkPushforward_germ RingCat ν.map B.ring.obj L y hl)
      (ν.pull.hom.app (op L) s)
    exact e.symm.trans ha
  obtain ⟨D,hd,i,j,hij⟩ := germ_eq B.ring.obj y (show y ∈ P.obj L from hl) (show y ∈ P.obj W from hx) _ _ eq
  have all : ∀ z : Y, ν.map z = ν.map y → z ∈ D := by
    intro z hz
    have e := (proj z).symm.trans (hz.trans (proj y))
    have ry : RegularPoint A y.val.1.val := (proj y) ▸ (show RegularPoint A (ν.map y) from (le hx).2)
    have rz : RegularPoint A z.val.1.val := e.symm ▸ ry
    have eqzy : z = y := congrArg Subtype.val
      ((regularHomeomorph fin sur gr).bijective.injective
        (a₁ := ⟨z,rz⟩) (a₂ := ⟨y,ry⟩) (Subtype.ext e))
    exact eqzy.symm ▸ hd
  obtain ⟨V,hv,hV⟩ := shrinkFiber ν proj fin ⟨ν.map y,(le hx).1⟩ D all
  let H := V ⊓ L ⊓ W
  let l : H ⟶ L := homOfLE (inf_le_left.trans inf_le_right)
  let k : H ⟶ W := homOfLE inf_le_right
  let m : P.obj H ⟶ D := homOfLE ((P.monotone (inf_le_left.trans inf_le_left)).trans hV)
  refine ⟨H,k,A.ring.obj.map l.op s,⟨⟨hv,hl⟩,hx⟩,?_⟩
  refine (ConcreteCategory.congr_hom (ν.pull.hom.naturality l.op) s).trans ?_
  have q := congrArg (fun u => B.ring.obj.map m.op u) hij
  dsimp only at q
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← Functor.map_comp,← Functor.map_comp] at q
  exact q

set_option maxHeartbeats 800000
variable {n : ℕ}

/-- Vanishing of an ambient representative on the chart kills its projection
to a reduced stalk. Translate the finite equations to the origin. -/
lemma chartZero (red : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (x : e.domain) (g : germRing (e.coord x)) (v : Cn n → ℂ)
    (rep : g.val = (v : Germ (𝓝 (e.coord x)) ℂ))
    (van : ∀ᶠ z in 𝓝 x, v (e.coord z) = 0) : e.proj x g = 0 := by
  let a := e.coord x
  let F := fun i => translateGerm a 0
    (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) a (e.inside x))
  let J := Ideal.span (Set.range F)
  let G := fun i (z : Cn n) => e.eqn i (z-0+a)
  obtain ⟨S,hs,_⟩ := (finiteZeroGerm J).1
  have eq := ((finiteZeroGerm J).2 S hs).1 F G rfl (fun i => rfl)
  have hv : translateGerm a 0 g ∈ germVanishingIdeal S := by
    change Germ.LiftRel (fun p c => p → c = 0) S.val
      (g.val.compTendsto (fun z => z-0+a) (by
        simpa using (show Continuous (fun z : Cn n => z-0+a) by fun_prop).tendsto 0))
    unfold RepresentsGerm at eq
    rw [← eq,rep]
    change ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Sheets.locus G → v (z-0+a) = 0
    rw [e.embedding.isInducing.nhds_eq_comap, eventually_comap] at van
    have tend : Tendsto (fun z : Cn n => z-0+a) (𝓝 0) (𝓝 (e.coord x)) := by
      simpa [a] using (show Continuous (fun z : Cn n => z-0+a) by fun_prop).tendsto 0
    filter_upwards [tend.eventually van,tend (e.ambient.isOpen.mem_nhds (e.inside x))] with z hz ha h
    obtain ⟨b,hb⟩ : z-0+a ∈ Set.range e.coord := by rw [e.image]; exact ⟨ha,h⟩
    exact (congrArg v hb.symm).trans (hz b hb)
  rw [analyticRadical J S hs] at hv
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hv
  obtain ⟨E,he⟩ := (SpaceCharts.chartAlgebra e x).1
  have h := congrArg E (Ideal.Quotient.eq_zero_iff_mem.mpr hk)
  rw [he,map_zero,map_pow] at h
  have : IsReduced (analyticStalk A.ring x.val) := red _
  have h' := eq_zero_of_pow_eq_zero h
  change e.proj x (translateGerm 0 a (translateGerm a 0 g)) = 0 at h'
  rwa [SpaceCharts.translate_cancel] at h'

lemma scalarRes (A : ComplexSpace X) {W : Opens X} {x : X} (hx : x ∈ W) (c : ℂ) :
    sectionResidue A W x hx (A.scalar W c) = constantResidue A x c := by
  let i : W ⟶ ⊤ := homOfLE le_top
  exact (congrArg (sectionResidue A W x hx) (A.natural i c).symm).trans
    (residue_res A i x hx (A.scalar ⊤ c))

lemma zeroRes {W : Opens X} {x : X} (hx : x ∈ W) (s : Scalars A.ring W) :
    sectionResidue A W x hx s = 0 ↔ ¬IsUnit (germ A.ring.obj W x hx s) := by
  exact not_iff_not.mp (by
    rw [not_not]
    exact IsLocalRing.residue_ne_zero_iff_isUnit (R := LocalAnalyticRing A x)
      (germ A.ring.obj W x hx s : LocalAnalyticRing A x))

lemma chartRes (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    {W : Opens X} (hx : x.val ∈ W) (s : Scalars A.ring W)
    (g : germRing (e.coord x)) (he : germ A.ring.obj W x.val hx s = e.proj x g) :
    sectionResidue A W x.val hx s = constantResidue A x.val (germValue _ g) := by
  obtain ⟨v,_,ev,sc,unit,_⟩ := (SpaceCharts.chartAlgebra e x).2
  rw [← scalarRes A x.property]
  change IsLocalRing.residue (LocalAnalyticRing A x.val) _ =
    IsLocalRing.residue (LocalAnalyticRing A x.val) _
  rw [← sub_eq_zero,← map_sub]
  apply (not_not.mp ·)
  intro ne
  apply (unit _).mp _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp ne)
  change v (germ A.ring.obj W x.val hx s -
    germ A.ring.obj e.domain x.val x.property (A.scalar _ (germValue _ g))) = 0
  rw [map_sub,he,ev,sc,sub_self]

lemma reducedVanish (red : SpaceReduced A) {W : Opens X} (s : Scalars A.ring W)
    (van : ∀ x : X, ∀ hx : x ∈ W, sectionResidue A W x hx s = 0) : s = 0 := by
  apply section_ext A.ring
  intro x hx
  obtain ⟨n,e,hx'⟩ := A.cover x
  obtain ⟨V,g,hg,D,le,i,hD,loc⟩ := SpaceCharts.sectionExtension e ⟨x,hx'⟩ W hx s
  obtain ⟨hm,he⟩ := loc ⟨x,hD⟩
  rw [he]
  refine (chartZero red e ⟨x,hx'⟩ _ g rfl ?_).trans (map_zero (germ A.ring.obj W x hx).hom).symm
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (D.isOpen.mem_nhds hD)] with b hb
  obtain ⟨_,h⟩ := loc ⟨b.val,hb⟩
  apply (constantResidue A b.val).injective
  exact (chartRes e b (i hb) s _ h).symm.trans ((van _ _).trans (map_zero _).symm)

lemma germResExt (red : SpaceReduced A) {D W : Opens X} {x : X}
    (hx : x ∈ D) (hx' : x ∈ W) (s : Scalars A.ring D) (t : Scalars A.ring W)
    (eq : ∀ᶠ z in 𝓝 x, ∀ h : z ∈ D, ∀ k : z ∈ W,
      sectionResidue A D z h s = sectionResidue A W z k t) :
    germ A.ring.obj D x hx s = germ A.ring.obj W x hx' t := by
  obtain ⟨V,hV,opn,h⟩ := mem_nhds_iff.mp eq
  let L : Opens X := ⟨V,opn⟩ ⊓ D ⊓ W
  let i : L ⟶ D := homOfLE (inf_le_left.trans inf_le_right)
  let j : L ⟶ W := homOfLE inf_le_right
  apply germ_ext A.ring.obj L ⟨⟨h,hx⟩,hx'⟩ i j
  apply sub_eq_zero.mp
  apply reducedVanish red
  intro z hz
  rw [map_sub,residue_res,residue_res,sub_eq_zero]
  exact hV hz.1.1 _ _

lemma localRep (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    {W : Opens X} (hx : x.val ∈ W) (s : Scalars A.ring W) :
    ∃ g : Cn n → ℂ, (∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ g z) ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (hz : z ∈ e.domain) (k : z ∈ W),
        sectionResidue A W z k s = constantResidue A z (g (e.coord ⟨z,hz⟩)) := by
  obtain ⟨V,g,hg,D,le,i,hD,loc⟩ := SpaceCharts.sectionExtension e x W hx s
  obtain ⟨hm,_⟩ := loc ⟨x.val,hD⟩
  refine ⟨g,?_,?_⟩
  · filter_upwards [V.isOpen.mem_nhds hm] with z hz
    exact (powerDifferentiable hg).differentiableAt (V.isOpen.mem_nhds hz)
  · filter_upwards [D.isOpen.mem_nhds hD] with z hz
    obtain ⟨_,eq⟩ := loc ⟨z,hz⟩
    exact ⟨le hz,i hz,chartRes e ⟨z,le hz⟩ (i hz) s _ eq⟩

lemma realizeLocal (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (g : Cn n → ℂ) (dg : ∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ g z) :
    ∃ (W : Opens X) (s : Scalars A.ring W), x.val ∈ W ∧
      ∀ z : W, ∃ hz : z.val ∈ e.domain, sectionResidue A W z.val z.property s =
        constantResidue A z.val (g (e.coord ⟨z.val,hz⟩)) := by
  obtain ⟨V,hV,opn,h⟩ := mem_nhds_iff.mp dg
  have hg : HolomorphicOn g V := (holomorphicIff opn).mpr fun _ hz =>
    (show DifferentiableAt ℂ g _ from hV hz).differentiableWithinAt
  obtain ⟨W,le,s,hw,loc⟩ := e.sections ⟨V,opn⟩ g hg x h
  refine ⟨W,s,hw,fun z => ?_⟩
  obtain ⟨_,eq⟩ := loc z
  exact ⟨le z.property,chartRes e ⟨z.val,le z.property⟩ z.property s _ eq⟩

variable {T : TopCat.{u}} {C : ComplexSpace T}

lemma pullGermEq (ν : HolomorphicMorphism C A) (y : T) {W : Opens X}
    (hy : ν.map y ∈ W) (s : Scalars A.ring W) :
    analyticPullback C A ν.map ν.pull y (germ A.ring.obj W _ hy s) =
      germ C.ring.obj ((Opens.map ν.map).obj W) y hy (ν.pull.hom.app (op W) s) := by
  unfold analyticPullback
  erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply W _ hy ν.pull.hom s]
  exact ConcreteCategory.congr_hom (stalkPushforward_germ RingCat ν.map C.ring.obj W y hy)
    (ν.pull.hom.app (op W) s)

lemma pullRes (ν : HolomorphicMorphism C A) (y : T) {W : Opens X}
    (hy : ν.map y ∈ W) (s : Scalars A.ring W) (c : ℂ)
    (h : sectionResidue A W _ hy s = constantResidue A _ c) :
    sectionResidue C ((Opens.map ν.map).obj W) y hy (ν.pull.hom.app (op W) s) =
      constantResidue C y c := by
  rw [← scalarRes A hy,← sub_eq_zero,← map_sub,zeroRes] at h
  rw [← scalarRes C (show y ∈ (Opens.map ν.map).obj W from hy),← ν.scalar,
    ← sub_eq_zero,← map_sub,zeroRes]
  intro hu
  apply h
  apply ν.localMap y
  rw [pullGermEq ν y hy]
  have e := map_sub (ν.pull.hom.app (op W)).hom s (A.scalar W c)
  exact (congrArg (fun t => IsUnit (germ C.ring.obj ((Opens.map ν.map).obj W) y hy t)) e).mpr hu

lemma appendDiff {m : ℕ} {a : Cn m} (g : Fin r → Cn m → ℂ)
    (dg : ∀ i, ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (g i) z) :
    ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun b => Fin.append b (fun i => g i b)) z := by
  filter_upwards [eventually_all.mpr dg] with z hz
  apply differentiableAt_pi.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using (differentiableAt_apply (𝕜 := ℂ) i z)
  · simpa only [Fin.append_right] using hz i

/-- Near a regular base point, appending the ambient lifts of the graph
functions recovers the given coordinates of the graph. -/
lemma graphRep {m : ℕ} (e : AnalyticChart A.toLocalComplexSheaf m) (le : U ≤ e.domain)
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (y : Y) (reg : RegularPoint A y.val.1.val) :
    ∃ F : Cn m → Cn (m+r),
      (∀ᶠ z in 𝓝 (e.coord ⟨y.val.1.val,le y.val.1.property⟩), DifferentiableAt ℂ F z) ∧
      ∀ᶠ b in 𝓝 y, F (e.coord ⟨b.val.1.val,le b.val.1.property⟩) =
        Fin.append (e.coord ⟨b.val.1.val,le b.val.1.property⟩) b.val.2 := by
  let x : e.domain := ⟨y.val.1.val,le y.val.1.property⟩
  have h : x.val ∈ regPart A U := ⟨y.val.1.property,reg⟩
  choose g dg hg using fun i => localRep e x h (f i).val
  refine ⟨_,appendDiff g dg,?_⟩
  have ct : Continuous (fun b : Y => b.val.1.val) := by fun_prop
  filter_upwards [(ct.tendsto y).eventually (eventually_all.mpr hg),
    (ct.tendsto y) ((regPart A U).isOpen.mem_nhds h)] with b hb hreg
  obtain ⟨_,hw⟩ := show b.val ∈ RegularGraph A U f from gr.symm ▸ ⟨b.property,hreg.2⟩
  apply congrArg (Fin.append (e.coord ⟨b.val.1.val,le b.val.1.property⟩))
  funext i
  obtain ⟨_,_,he⟩ := hb i
  exact (constantResidue A b.val.1.val).injective (he.symm.trans (hw i))

lemma regularStalk {B : ComplexSpace (TopCat.of Y)} (ν : HolomorphicMorphism B A)
    (red : SpaceReduced B) (proj : ∀ y : Y, ν.map y = y.val.1.val)
    {Z : Set (U × Cn r)} {h : U → ℂ} (emb : Embedded A U Y Z h B)
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (y : Y) (reg : RegularPoint A (ν.map y)) :
    Function.Surjective (analyticPullback B A ν.map ν.pull y) := by
  intro t
  obtain ⟨D,hd,s,rfl⟩ := exists_germ_eq B.ring.obj t
  obtain ⟨m,e,le,V,_,_,charts,_⟩ := emb
  obtain ⟨d,hy,coord⟩ := charts y
  obtain ⟨v,dv,hv⟩ := localRep d ⟨y,hy⟩ hd s
  rw [proj] at reg
  obtain ⟨F,dF,hF⟩ := graphRep e le gr y reg
  let x : e.domain := ⟨y.val.1.val,le y.val.1.property⟩
  have he : F (e.coord x) = d.coord ⟨y,hy⟩ := hF.self_of_nhds.trans (coord ⟨y,hy⟩).symm
  have dt : ∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ (v ∘ F) z := by
    rw [← he] at dv
    filter_upwards [dF,dF.self_of_nhds.continuousAt.eventually dv] with z hz hz'
    exact hz'.comp z hz
  obtain ⟨W,a,hw,ha⟩ := realizeLocal e x (v ∘ F) dt
  have hw' : ν.map y ∈ W := by rw [proj]; exact hw
  refine ⟨germ A.ring.obj W _ hw' a,?_⟩
  rw [pullGermEq ν y hw']
  apply germResExt red
  filter_upwards [hv,hF] with b hb hf k l
  obtain ⟨hm,_,hs⟩ := hb
  rw [hs]
  apply pullRes ν b k a
  change ν.map b ∈ W at k
  have hh : ∀ k' : ν.map b ∈ W, sectionResidue A W (ν.map b) k' a =
      constantResidue A (ν.map b) (v (d.coord ⟨b,hm⟩)) := by
    rw [proj]
    intro k'
    obtain ⟨_,eq⟩ := ha ⟨_,k'⟩
    rw [coord]
    exact eq.trans (congrArg (constantResidue A _) (congrArg v hf))
  exact hh k

lemma hasValue (A : ComplexSpace X) (W : Opens X) (z : X) (hz : z ∈ W)
    (s : Scalars A.ring W) :
    ∃ c, sectionResidue A W z hz s = constantResidue A z c := by
  obtain ⟨_,e,h⟩ := A.cover z
  obtain ⟨g,eq⟩ := e.onto ⟨z,h⟩ (germ A.ring.obj W z hz s)
  exact ⟨_,chartRes e ⟨z,h⟩ hz s g eq.symm⟩

def value (A : ComplexSpace X) (W : Opens X) (z : X) (hz : z ∈ W) :
    Scalars A.ring W →+* ℂ where
  toFun s := (hasValue A W z hz s).choose
  map_one' := (constantResidue A z).injective
    ((hasValue A W z hz 1).choose_spec.symm.trans ((map_one _).trans (map_one _).symm))
  map_zero' := (constantResidue A z).injective
    ((hasValue A W z hz 0).choose_spec.symm.trans ((map_zero _).trans (map_zero _).symm))
  map_add' s t := (constantResidue A z).injective (by
    rw [← (hasValue A W z hz (s+t)).choose_spec,map_add,map_add,
      ← (hasValue A W z hz s).choose_spec,← (hasValue A W z hz t).choose_spec])
  map_mul' s t := (constantResidue A z).injective (by
    rw [← (hasValue A W z hz (s*t)).choose_spec,map_mul,map_mul,
      ← (hasValue A W z hz s).choose_spec,← (hasValue A W z hz t).choose_spec])

lemma value_residue (A : ComplexSpace X) {W : Opens X} {z : X} (hz : z ∈ W)
    (s : Scalars A.ring W) :
    constantResidue A z (value A W z hz s) = sectionResidue A W z hz s :=
  (hasValue A W z hz s).choose_spec.symm

lemma value_restrict (A : ComplexSpace X) {W V : Opens X} (i : V ⟶ W) {z : X}
    (hz : z ∈ V) (s : Scalars A.ring W) :
    value A V z hz (A.ring.obj.map i.op s) = value A W z (i.le hz) s :=
  (constantResidue A z).injective (by rw [value_residue,value_residue,residue_res])

lemma value_pull (ν : HolomorphicMorphism C A) (z : T) {W : Opens X}
    (hz : ν.map z ∈ W) (s : Scalars A.ring W) :
    value C ((Opens.map ν.map).obj W) z hz (ν.pull.hom.app (op W) s) =
      value A W (ν.map z) hz s :=
  (constantResidue C z).injective ((value_residue C _ _).trans
    (pullRes ν z hz s _ (value_residue A hz s).symm))

lemma value_continuous (A : ComplexSpace X) {W : Opens X} (s : Scalars A.ring W) :
    Continuous (fun z : W => value A W z.val z.property s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n,e,h⟩ := A.cover x.val
  obtain ⟨g,dg,hg⟩ := localRep e ⟨x.val,h⟩ x.property s
  let a : e.domain := ⟨x.val,h⟩
  have c : ContinuousAt (fun b : e.domain => g (e.coord b)) a :=
    dg.self_of_nhds.continuousAt.comp e.embedding.continuous.continuousAt
  rw [ContinuousAt, nhds_subtype_eq_comap] at c ⊢
  have eq : value A W x.val x.property s = g (e.coord a) := by
    obtain ⟨_,_,eq⟩ := hg.self_of_nhds
    exact (constantResidue A _).injective ((value_residue A _ _).trans eq)
  rw [eq]
  intro S hs
  have hc := c hs
  rw [mem_map] at hc ⊢
  obtain ⟨V,hV,hsub⟩ := hc
  obtain ⟨D,hD,hprop⟩ := eventually_iff_exists_mem.mp hg
  refine ⟨V ∩ D,inter_mem hV hD,?_⟩
  intro b hb
  obtain ⟨he,_,eqb⟩ := hprop b.val hb.2
  have v : value A W b.val b.property s = g (e.coord ⟨b.val,he⟩) :=
    (constantResidue A _).injective ((value_residue A _ _).trans eqb)
  change value A W b.val b.property s ∈ S
  rw [v]
  exact @hsub ⟨b.val,he⟩ hb.1

open CategoryTheory.Limits
open scoped Classical

/-- Pointwise ring maps defined on an eventual set give a map into function germs. -/
def evalAlong {α R : Type*} [Ring R] (L : Filter α) {p : α → Prop}
    (h : ∀ᶠ z in L, p z) (v : ∀ z, p z → R →+* ℂ) : R →+* Germ L ℂ where
  toFun s := ((fun z => if hz : p z then v z hz s else 0) : Germ L ℂ)
  map_one' := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with z hz
    simp [hz]
  map_zero' := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with z hz
    simp [hz]
  map_add' a b := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with z hz
    simp [hz]
  map_mul' a b := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with z hz
    simp [hz]

lemma evalAlong_eq {α R S : Type*} [Ring R] [Ring S] {L : Filter α} {p q : α → Prop}
    {h : ∀ᶠ z in L, p z} {v : ∀ z, p z → R →+* ℂ}
    {k : ∀ᶠ z in L, q z} {w : ∀ z, q z → S →+* ℂ} {s : R} {t : S} :
    evalAlong L h v s = evalAlong L k w t ↔
    ∀ᶠ z in L, ∀ hz : p z, ∀ kz : q z, v z hz s = w z kz t := by
  change ((fun z => if hz : p z then v z hz s else 0) : Germ L ℂ) =
    ((fun z => if kz : q z then w z kz t else 0) : Germ L ℂ) ↔ _
  rw [Germ.coe_eq]
  constructor
  · intro e
    filter_upwards [e] with z hz hp hq
    simpa only [dite_eq_left hp,dite_eq_left hq] using hz
  · intro e
    filter_upwards [e,h,k] with z hz hp hq
    simpa only [dite_eq_left hp,dite_eq_left hq] using hz hp hq

lemma descendValues (O : Rings X) (x : X) {R : Type u} [Ring R]
    (v : ∀ W : Opens X, x ∈ W → Scalars O W →+* R)
    (res : ∀ {D W : Opens X} (i : D ⟶ W) (hx : x ∈ D) (s : Scalars O W),
      v D hx (O.obj.map i.op s) = v W (i.le hx) s) :
    ∃ H : analyticStalk O x →+* R, ∀ W hx s, H (germ O.obj W x hx s) = v W hx s := by
  let d : Cocone ((OpenNhds.inclusion x).op ⋙ O.obj) :=
    { pt := RingCat.of R
      ι := { app := fun U => RingCat.ofHom (v U.unop.1 U.unop.2)
             naturality := by
               intro U V i
               apply RingCat.hom_ext
               apply RingHom.ext
               intro a
               exact res ((OpenNhds.inclusion x).map i.unop) V.unop.2 a } }
  refine ⟨(colimit.desc _ d).hom,fun W hx s => ?_⟩
  exact ConcreteCategory.congr_hom (colimit.ι_desc d (op ⟨W,hx⟩)) s

def along (A : ComplexSpace X) (x : X) (S : Set X) (W : Opens X) (hx : x ∈ W) :
    Scalars A.ring W →+* Germ (𝓝[S] x) ℂ :=
  evalAlong _ (p := fun z => z ∈ W) (mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hx))
    (value A W)

lemma denseEval (red : SpaceReduced A) (x : X) {S : Set X} (dense : Dense S) :
    ∃ H : LocalAnalyticRing A x →+* Germ (𝓝[S] x) ℂ, Function.Injective H ∧
      ∀ W hx s, H (germ A.ring.obj W x hx s) = along A x S W hx s := by
  obtain ⟨H,ev⟩ := descendValues A.ring x (along A x S) (by
    intro D W i hx s
    apply evalAlong_eq.mpr
    exact Eventually.of_forall fun _ h _ => value_restrict A i h s)
  refine ⟨H,?_,ev⟩
  intro a b hab
  obtain ⟨D,hd,s,rfl⟩ := exists_germ_eq A.ring.obj a
  obtain ⟨W,hw,t,rfl⟩ := exists_germ_eq A.ring.obj b
  have eqval := (ev D hd s).symm.trans (hab.trans (ev W hw t))
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (evalAlong_eq.mp eqval))
  let L : Opens X := ⟨V,ho⟩ ⊓ D ⊓ W
  let i : L ⟶ D := homOfLE (inf_le_left.trans inf_le_right)
  let j : L ⟶ W := homOfLE inf_le_right
  have eq := Continuous.ext_on (dense.preimage L.isOpen.isOpenMap_subtype_val)
    (value_continuous A (A.ring.obj.map i.op s)) (value_continuous A (A.ring.obj.map j.op t))
    (by
      intro z hz
      exact (value_restrict A i z.property s).trans ((hV z.property.1.1 hz _ _).trans
        (value_restrict A j z.property t).symm))
  apply germ_ext A.ring.obj L ⟨⟨hx,hd⟩,hw⟩ i j
  apply sub_eq_zero.mp
  apply reducedVanish red
  intro z hz
  rw [map_sub,← value_residue,← value_residue,sub_eq_zero]
  exact congrArg (constantResidue A z) (congrFun eq ⟨z,hz⟩)

def overReg (ν : HolomorphicMorphism C A) : Set T := {z | RegularPoint A (ν.map z)}

def weakAlong (ν : HolomorphicMorphism C A) (y : T) (W : Opens X) (hy : ν.map y ∈ W) :
    weakSections A W →+* Germ (𝓝[overReg ν] y) ℂ :=
  evalAlong _ (p := fun z => ν.map z ∈ regPart A W)
    (by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [ν.map.hom.continuous.continuousAt (W.isOpen.mem_nhds hy)] with z hz h
      exact ⟨hz,h⟩)
    (fun z hz => (value A _ (ν.map z) hz).comp (weakSections A W).subtype)

lemma weakEval (ν : HolomorphicMorphism C A) (y : T) :
    ∃ H : weakStalk A (ν.map y) →+* Germ (𝓝[overReg ν] y) ℂ,
      ∀ W hy (s : weakSections A W), H (germ (weakSheaf A).obj W (ν.map y) hy s) =
        weakAlong ν y W hy s := by
  apply descendValues (weakSheaf A) (ν.map y) (weakAlong ν y)
  intro D W i hx s
  apply evalAlong_eq.mpr
  exact Eventually.of_forall fun _ h _ => value_restrict A (regIncl A i) h s.val

/-- Projection data at a singleton fiber, expressed on the original spaces. -/
structure ProjectionAt (ν : HolomorphicMorphism C A) (y : T) (U : Opens X) : Prop where
  mem : ν.map y ∈ U
  onto : ∀ z ∈ U, ∃ b : T, ν.map b = z
  shrink : ∀ D : Opens T, y ∈ D → ∃ W : Opens X, ν.map y ∈ W ∧ (Opens.map ν.map).obj W ≤ D
  iso : ∀ W : Opens X, W ≤ regPart A U → Function.Bijective (ν.pull.hom.app (op W))

variable {ν : HolomorphicMorphism C A} {y : T}

def Evaluates (ν : HolomorphicMorphism C A) (y : T)
    (H : LocalAnalyticRing C y →+* Germ (𝓝[overReg ν] y) ℂ) : Prop :=
  ∀ D hy s, H (germ C.ring.obj D y hy s) = along C y (overReg ν) D hy s

def EvaluatesWeak (ν : HolomorphicMorphism C A) (y : T)
    (K : weakStalk A (ν.map y) →+* Germ (𝓝[overReg ν] y) ℂ) : Prop :=
  ∀ W hy (s : weakSections A W), K (germ (weakSheaf A).obj W (ν.map y) hy s) =
    weakAlong ν y W hy s

variable {H : LocalAnalyticRing C y →+* Germ (𝓝[overReg ν] y) ℂ}
  {K : weakStalk A (ν.map y) →+* Germ (𝓝[overReg ν] y) ℂ}

lemma weakInj (p : ProjectionAt ν y U) (ek : EvaluatesWeak ν y K) :
    Function.Injective K := by
  intro a b eq
  obtain ⟨D,hd,s,rfl⟩ := exists_germ_eq (weakSheaf A).obj a
  obtain ⟨W,hw,t,rfl⟩ := exists_germ_eq (weakSheaf A).obj b
  have val := (ek D hd s).symm.trans (eq.trans (ek W hw t))
  obtain ⟨V,hV,ho,hy⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (evalAlong_eq.mp val))
  obtain ⟨L,hl,hL⟩ := p.shrink ⟨V,ho⟩ hy
  let M := L ⊓ U ⊓ D ⊓ W
  let i : M ⟶ D := homOfLE (inf_le_left.trans inf_le_right)
  let j : M ⟶ W := homOfLE inf_le_right
  apply germ_ext (weakSheaf A).obj M ⟨⟨⟨hl,p.mem⟩,hd⟩,hw⟩ i j
  apply Subtype.ext
  change A.ring.obj.map (regIncl A i).op s.val = A.ring.obj.map (regIncl A j).op t.val
  apply sub_eq_zero.mp
  apply regularVanish (A := A) (show regPart A M ≤ regularLocus A from inf_le_right)
  intro z hz
  apply (zeroRes (A := A) hz _).mp
  rw [map_sub,sub_eq_zero,← value_residue,← value_residue,value_restrict,value_restrict]
  obtain ⟨b,rfl⟩ := p.onto z hz.1.1.1.2
  exact congrArg (constantResidue A _) (hV (hL (show ν.map b ∈ L from hz.1.1.1.1))
    hz.2 ((regIncl A i).le hz) ((regIncl A j).le hz))

lemma rangeWeak (p : ProjectionAt ν y U) (eh : Evaluates ν y H) (ek : EvaluatesWeak ν y K) :
    H.range ≤ K.range := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨D,hd,s,rfl⟩ := exists_germ_eq C.ring.obj a
  let M := ‖value C D y hd s‖ + 1
  let L := {z : D | ‖value C D z.val z.property s‖ < M}
  have op : IsOpen L := isOpen_lt (value_continuous C s).norm continuous_const
  obtain ⟨W,hw,hW⟩ := p.shrink ⟨Subtype.val '' L,D.isOpen.isOpenMap_subtype_val _ op⟩
    ⟨⟨y,hd⟩,show ‖value C D y hd s‖ < M from lt_add_one _,rfl⟩
  let V := W ⊓ U
  let P := Opens.map ν.map
  let R := regPart A V
  have inc : P.obj R ≤ D := by
    intro b hb
    obtain ⟨z,_,rfl⟩ := hW (show ν.map b ∈ W from hb.1.1)
    exact z.property
  let i := homOfLE inc
  obtain ⟨t,ht⟩ := (p.iso R (inf_le_inf inf_le_right le_rfl)).surjective
    (C.ring.obj.map i.op s)
  have val (b : T) (hb : ν.map b ∈ R) :
      value A R (ν.map b) hb t = value C D b (inc hb) s := by
    rw [← value_pull ν b hb t,ht,value_restrict]
  have bound : WeakBound A V t := by
    intro x hx _
    refine ⟨V,M,hx,?_⟩
    intro z hz hr
    refine ⟨_,(value_residue A hr t).symm,?_⟩
    obtain ⟨b,rfl⟩ := p.onto z hz.2
    rw [val b hr]
    obtain ⟨d,h,e⟩ := hW (show ν.map b ∈ W from hz.1)
    subst b
    exact le_of_lt h
  have hm : ν.map y ∈ V := ⟨hw,p.mem⟩
  refine ⟨germ (weakSheaf A).obj V _ hm (⟨t,bound⟩ : weakSections A V),?_⟩
  refine (ek V hm _).trans (Eq.trans ?_ (eh D hd s).symm)
  apply evalAlong_eq.mpr
  exact Eventually.of_forall fun b hb _ => val b hb

lemma compatEval (eh : Evaluates ν y H) (ek : EvaluatesWeak ν y K)
    {i : LocalAnalyticRing A (ν.map y) →+* weakStalk A (ν.map y)}
    (hi : IsWeakRestriction A (ν.map y) i) (a : LocalAnalyticRing A (ν.map y)) :
    K (i a) = H (analyticPullback C A ν.map ν.pull y a) := by
  obtain ⟨W,hw,s,rfl⟩ := exists_germ_eq A.ring.obj a
  obtain ⟨t,ht,eq⟩ := hi W hw s
  rw [eq,pullGermEq ν y hw,ek W hw t,eh]
  apply evalAlong_eq.mpr
  filter_upwards with z hz hz'
  change value A _ (ν.map z) hz t.val = _
  rw [ht,value_restrict,value_pull]

lemma coordEval {B : ComplexSpace (TopCat.of Y)} (ν : HolomorphicMorphism B A)
    (proj : ∀ y : Y, ν.map y = y.val.1.val)
    {Z : Set (U × Cn r)} {h : U → ℂ} (emb : Embedded A U Y Z h B)
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (y : Y) (hy : ν.map y ∈ U)
    {H : LocalAnalyticRing B y →+* Germ (𝓝[overReg ν] y) ℂ}
    {K : weakStalk A (ν.map y) →+* Germ (𝓝[overReg ν] y) ℂ}
    (eh : Evaluates ν y H) (ek : EvaluatesWeak ν y K) (j : Fin r) :
    K (germ (weakSheaf A).obj U _ hy (f j)) ∈ H.range := by
  obtain ⟨m,e,le,V,_,_,charts,_⟩ := emb
  obtain ⟨d,hd,coord⟩ := charts y
  obtain ⟨D,s,hs,val⟩ := realizeLocal d ⟨y,hd⟩ (fun z => z (Fin.natAdd m j))
    (Eventually.of_forall fun z => differentiableAt_apply (𝕜 := ℂ) _ z)
  refine ⟨germ B.ring.obj D _ hs s,?_⟩
  rw [eh,ek]
  apply evalAlong_eq.mpr
  filter_upwards with z hz hreg
  change value B D z hz s = value A (regPart A U) (ν.map z) hreg (f j).val
  obtain ⟨k,eq⟩ := val ⟨z,hz⟩
  have hw : value B D z hz s = z.val.2 j := by
    apply (constantResidue B z).injective
    rw [value_residue,eq,coord]
    simp
  rw [hw]
  revert hreg
  rw [proj]
  intro hreg
  obtain ⟨_,hr⟩ := show z.val ∈ RegularGraph A U f from gr.symm ▸ ⟨z.property,hreg.2⟩
  exact (constantResidue A _).injective ((hr j).symm.trans (value_residue A _ _).symm)

/-- Module generation realizes every weak germ by a linear polynomial in graph coordinates. -/
lemma weakRange (eh : Evaluates ν y H) (ek : EvaluatesWeak ν y K)
    (hy : ν.map y ∈ U) (gen : Generates A U (ν.map y) hy f)
    (coord : ∀ j, K (germ (weakSheaf A).obj U _ hy (f j)) ∈ H.range) :
    K.range ≤ H.range := by
  obtain ⟨i,hi,_,span⟩ := gen
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,eq⟩ := span a
  rw [eq,map_sum]
  apply Subring.sum_mem
  intro j _
  rw [map_mul,compatEval eh ek hi]
  exact H.range.mul_mem (H.mem_range_self _) (coord j)

lemma equivOfRange {R S D : Type*} [Ring R] [Ring S] [Ring D]
    (i : R →+* D) (j : S →+* D) (hi : Function.Injective i) (hj : Function.Injective j)
    (eq : i.range = j.range) : ∃ E : R ≃+* S, ∀ a, j (E a) = i a := by
  have hex (a : R) : ∃ b, j b = i a := (show i a ∈ j.range by rw [← eq]; exact i.mem_range_self a)
  choose f hf using hex
  let F : R →+* S := {
    toFun := f
    map_one' := hj (by rw [hf,map_one,map_one])
    map_zero' := hj (by rw [hf,map_zero,map_zero])
    map_add' := fun a b => hj (by rw [hf,map_add,map_add,hf,hf])
    map_mul' := fun a b => hj (by rw [hf,map_mul,map_mul,hf,hf]) }
  have bij : Function.Bijective f := by
    refine ⟨fun a b h => hi ((hf a).symm.trans ((congrArg j h).trans (hf b))),fun b => ?_⟩
    obtain ⟨a,ha⟩ := show j b ∈ i.range by rw [eq]; exact j.mem_range_self b
    exact ⟨a,hj ((hf a).trans ha)⟩
  exact ⟨RingEquiv.ofBijective F bij,hf⟩

/-- The graph stalk is the entire weak ring, by restriction to the regular graph. -/
lemma centralEquiv {B : ComplexSpace (TopCat.of Y)} (ν : HolomorphicMorphism B A)
    (proj : ∀ y : Y, ν.map y = y.val.1.val) (red : SpaceReduced B)
    {Z : Set (U × Cn r)} {h : U → ℂ} (emb : Embedded A U Y Z h B)
    (cl : Y = closure (RegularGraph A U f))
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (y : Y) (p : ProjectionAt ν y U) (gen : Generates A U (ν.map y) p.mem f) :
    ∃ E : LocalAnalyticRing B y ≃+* weakStalk A (ν.map y),
      ∀ i, IsWeakRestriction A (ν.map y) i → ∀ a,
        E (analyticPullback B A ν.map ν.pull y a) = i a := by
  have dense : Dense (overReg ν) := by
    unfold overReg
    simp only [proj]
    exact denseRegular cl gr
  obtain ⟨H,inj,eh⟩ := denseEval red y dense
  obtain ⟨K,ek⟩ := weakEval ν y
  have ik := weakInj p ek
  have eq := le_antisymm (rangeWeak p eh ek)
    (weakRange eh ek p.mem gen (coordEval ν proj emb gr y p.mem eh ek))
  obtain ⟨E,he⟩ := equivOfRange H K inj ik eq
  exact ⟨E,fun i hi a => ik ((he _).trans (compatEval eh ek hi a).symm)⟩

lemma baseDomain (red : SpaceReduced A) (x : X)
    (irr : _root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord}) :
    _root_.IsDomain (LocalAnalyticRing A x) := by
  rcases irr with dom | ⟨m,e,hx,S,hir,rep⟩
  · exact dom
  let b : e.domain := ⟨x,hx⟩
  let a := e.coord b
  let F := fun i => translateGerm a 0
    (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) a (e.inside b))
  let J := Ideal.span (Set.range F)
  let G := fun i (z : Cn m) => e.eqn i (z-0+a)
  obtain ⟨D,hs,_⟩ := (finiteZeroGerm J).1
  have eq := ((finiteZeroGerm J).2 D hs).1 F G rfl (fun i => rfl)
  have ds : D = S := by
    apply Subtype.ext
    unfold RepresentsGerm at eq rep
    rw [← eq,← rep]
    apply Germ.coe_eq.mpr
    have tend : Tendsto (fun z : Cn m => z+a) (𝓝 0) (𝓝 a) := by
      simpa using (show Continuous (fun z : Cn m => z+a) by fun_prop).tendsto 0
    filter_upwards [tend (e.ambient.isOpen.mem_nhds (e.inside b))] with z hz
    change (∀ i, e.eqn i (z-0+a) = 0) = (z+a ∈ Set.range e.coord)
    rw [e.image,sub_zero]
    exact propext ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
  obtain ⟨E,_⟩ := (SpaceCharts.chartAlgebra e b).1
  have jr : J.radical = J := by
    apply le_antisymm _ Ideal.le_radical
    intro g hg
    obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hg
    let := red x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply E.injective
    rw [map_zero]
    apply eq_zero_of_pow_eq_zero (n := k)
    rw [← map_pow,← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hk,map_zero]
  have hp : J.IsPrime := by
    rw [← jr,← analyticRadical J D hs,ds]
    exact (germPrimeCorrespondence.1 S).mp hir
  let := (Ideal.Quotient.isDomain_iff_prime J).mpr hp
  exact E.symm.injective.isDomain E.symm

lemma weakVanish {D : Opens X} (s : weakSections A D)
    (zero : ∀ z : regPart A D, value A _ z.val z.property s.val = 0) : s = 0 := by
  apply Subtype.ext
  apply regularVanish (A := A) (show regPart A D ≤ regularLocus A from inf_le_right)
  intro z hz
  apply (zeroRes (A := A) hz _).mp
  rw [← value_residue,zero ⟨z,hz⟩,map_zero]

lemma weakCancel {x : X} (hx : x ∈ U) {i : LocalAnalyticRing A x →+* weakStalk A x}
    (hi : IsWeakRestriction A x i) (s : Scalars A.ring U) {h : U → ℂ}
    (val : Values A U s h) (dense : Dense {z : U | h z ≠ 0}) (a : weakStalk A x)
    (eq : i (germ A.ring.obj U x hx s) * a = 0) : a = 0 := by
  obtain ⟨t,ht,et⟩ := hi U hx s
  obtain ⟨D,le,hd,b,rfl⟩ := exists_le_germ_eq (weakSheaf A).obj a hx
  let j := homOfLE le
  let c := weakRestriction A j t
  have ec : i (germ A.ring.obj U x hx s) = germ (weakSheaf A).obj D x hd c :=
    et.trans (germ_res_apply (weakSheaf A).obj j x hd t).symm
  let q : weakSections A D := b
  have eg : germ (weakSheaf A).obj D x hd (c*q : weakSections A D) =
      germ (weakSheaf A).obj D x hd (0 : weakSections A D) := by
    rw [ec] at eq
    exact (map_mul (germ (weakSheaf A).obj D x hd).hom c q).trans
      (eq.trans (map_zero (germ (weakSheaf A).obj D x hd).hom).symm)
  obtain ⟨L,hl,l,_,e⟩ := germ_eq (weakSheaf A).obj x hd hd _ _ eg
  have ez : weakRestriction A l c * weakRestriction A l q = 0 := by
    rw [← map_mul]
    exact e.trans (map_zero (weakRestriction A l))
  have z : weakRestriction A l q = 0 := by
    apply weakVanish
    have sub : (regPart A L : Set X) ⊆ U := fun _ k => le (l.le k.1)
    have den := dense.preimage ((regPart A L).isOpen.isOpenMap_inclusion sub)
    have ev := Continuous.ext_on den (value_continuous A (weakRestriction A l q).val)
      (continuous_const (y := (0 : ℂ))) (by
        intro z hz
        have v : value A _ z.val z.property (weakRestriction A l c).val =
            h ⟨z.val,sub z.property⟩ := by
          change value A _ _ _ (A.ring.obj.map (regIncl A l).op
            (A.ring.obj.map (regIncl A j).op t.val)) = _
          rw [ht,value_restrict,value_restrict,value_restrict]
          exact (constantResidue A z.val).injective ((value_residue A (sub z.property) s).trans (val ⟨z.val,sub z.property⟩))
        have he := congrArg ((value A _ z.val z.property).comp (weakSections A L).subtype) ez
        rw [map_mul,map_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (fun h0 => hz (v.symm.trans h0)))
    exact fun z => congrFun ev z
  exact (germ_res_apply (weakSheaf A).obj l x hl q).symm.trans
    ((congrArg (germ (weakSheaf A).obj L x hl) z).trans
      (map_zero (germ (weakSheaf A).obj L x hl).hom))

lemma weakNumerator {x : X} (hx : x ∈ U) {i : LocalAnalyticRing A x →+* weakStalk A x}
    (hi : IsWeakRestriction A x i) (s : Scalars A.ring U) {h : U → ℂ}
    (val : Values A U s h) {g : Fin r → U → ℂ}
    (num : ∀ j, ∃ t, Values A U t (g j))
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (frac : ∀ p ∈ Y, ∀ j, h p.1 * p.2 j = g j p.1) (j : Fin r) :
    i (germ A.ring.obj U x hx s) * germ (weakSheaf A).obj U x hx (f j) ∈ i.range := by
  obtain ⟨t,vt⟩ := num j
  obtain ⟨c,hc,ec⟩ := hi U hx s
  obtain ⟨b,hb,eb⟩ := hi U hx t
  have e : b = c * f j := by
    apply sub_eq_zero.mp
    apply weakVanish
    intro z
    let u : U := ⟨z.val,z.property.1⟩
    obtain ⟨w,hw⟩ := sur u
    obtain ⟨_,hf⟩ := show (u,w) ∈ RegularGraph A U f from gr.symm ▸ ⟨hw,z.property.2⟩
    apply (constantResidue A _).injective
    rw [value_residue,map_zero]
    change sectionResidue A _ z.val z.property (b.val - c.val * (f j).val) = 0
    rw [hb,hc,map_sub,map_mul,residue_res,residue_res,vt u,val u,hf j,← map_mul,
      frac (u,w) hw j,sub_self]
  refine ⟨germ A.ring.obj U x hx t,?_⟩
  rw [eb,ec,e]
  exact map_mul (germ (weakSheaf A).obj U x hx).hom c (f j)

/-- Clearing the common denominator embeds products into the domain downstairs. -/
lemma weakDomain {x : X} (hx : x ∈ U) (dom : _root_.IsDomain (LocalAnalyticRing A x))
    (gen : Generates A U x hx f) (s : Scalars A.ring U) {h : U → ℂ}
    (val : Values A U s h) (dense : Dense {z : U | h z ≠ 0}) {g : Fin r → U → ℂ}
    (num : ∀ j, ∃ t, Values A U t (g j))
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (frac : ∀ p ∈ Y, ∀ j, h p.1 * p.2 j = g j p.1)
    (comm : ∀ a b : weakStalk A x, a*b = b*a) :
    NoZeroDivisors (weakStalk A x) := by
  obtain ⟨i,hi,inj,span⟩ := gen
  let d := i (germ A.ring.obj U x hx s)
  have clear (a : weakStalk A x) : d*a ∈ i.range := by
    obtain ⟨b,e⟩ := span a
    rw [e,Finset.mul_sum]
    apply Subring.sum_mem
    intro j _
    rw [← mul_assoc,comm d, mul_assoc]
    exact i.range.mul_mem (i.mem_range_self _) (weakNumerator hx hi s val num gr sur frac j)
  constructor
  intro a b e
  obtain ⟨p,hp⟩ := clear a
  obtain ⟨q,hq⟩ := clear b
  have pq : p*q = 0 := by
    apply inj
    rw [map_mul,hp,hq,map_zero,← mul_assoc, mul_assoc d a d,comm a d,
      ← mul_assoc, mul_assoc (d*d),e,mul_zero]
  exact (mul_eq_zero.mp pq).imp
    (fun h0 => weakCancel hx hi s val dense a (hp.symm.trans (by rw [h0,map_zero])))
    (fun h0 => weakCancel hx hi s val dense b (hq.symm.trans (by rw [h0,map_zero])))

lemma atCenter [FirstCountableTopology U] {B : ComplexSpace (TopCat.of Y)}
    (ν : HolomorphicMorphism B A) (proj : ∀ y : Y, ν.map y = y.val.1.val)
    (fin : FiniteOver U Y) (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (iso : ∀ W : Opens X, W ≤ regPart A U → Function.Bijective (ν.pull.hom.app (op W)))
    (x : U) (one : ∃! w, (x,w) ∈ Y) (y : Y) (ey : ν.map y = x.val) :
    ProjectionAt ν y U := by
  have uniq (b : Y) (hb : ν.map b = x.val) : b.val.1 = x :=
    Subtype.ext ((proj b).symm.trans hb)
  have w (b : Y) (hb : ν.map b = x.val) : (x,b.val.2) ∈ Y := by
    rw [← uniq b hb]
    exact b.property
  refine ⟨ey.symm ▸ x.property,?_,?_,iso⟩
  · intro z hz
    obtain ⟨v,hv⟩ := sur ⟨z,hz⟩
    exact ⟨⟨_,hv⟩,proj _⟩
  · intro D hd
    rw [ey]
    apply shrinkFiber ν proj fin x D
    intro b hb
    have e : b = y := Subtype.ext (Prod.ext ((uniq b hb).trans (uniq y ey).symm)
      (one.unique (w b hb) (w y ey)))
    exact e.symm ▸ hd

lemma centerDomain {B : ComplexSpace (TopCat.of Y)} (ν : HolomorphicMorphism B A)
    (proj : ∀ y : Y, ν.map y = y.val.1.val) (red : SpaceReduced B)
    {Z : Set (U × Cn r)} {h : U → ℂ} (emb : Embedded A U Y Z h B)
    (cl : Y = closure (RegularGraph A U f))
    (gr : RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val})
    (y : Y) (p : ProjectionAt ν y U) (gen : Generates A U (ν.map y) p.mem f)
    (dom : _root_.IsDomain (LocalAnalyticRing A (ν.map y)))
    (s : Scalars A.ring U) (val : Values A U s h) (dense : Dense {z : U | h z ≠ 0})
    {g : Fin r → U → ℂ} (num : ∀ j, ∃ t, Values A U t (g j))
    (sur : ∀ z : U, ∃ w, (z,w) ∈ Y)
    (frac : ∀ p ∈ Y, ∀ j, h p.1 * p.2 j = g j p.1) :
    _root_.IsDomain (LocalAnalyticRing B y) ∧
    ∃ E : LocalAnalyticRing B y ≃+* weakStalk A (ν.map y),
      ∀ i, IsWeakRestriction A (ν.map y) i → ∀ a,
        E (analyticPullback B A ν.map ν.pull y a) = i a := by
  obtain ⟨E,he⟩ := centralEquiv ν proj red emb cl gr y p gen
  refine ⟨?_,E,he⟩
  have comm (a b : weakStalk A (ν.map y)) : a*b = b*a := by
    apply E.symm.injective
    rw [map_mul,map_mul,mul_comm]
  let := weakDomain p.mem dom gen s val dense num gr sur frac comm
  have : NoZeroDivisors (LocalAnalyticRing B y) := by
    constructor
    intro a b eq
    have h0 : E a * E b = 0 := by rw [← map_mul,eq,map_zero]
    exact (mul_eq_zero.mp h0).imp (fun h => E.injective (h.trans (map_zero E).symm))
      (fun h => E.injective (h.trans (map_zero E).symm))
  exact NoZeroDivisors.to_isDomain _

open private BoundedExtension.dense from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION

/-- The quotient extended by limits, taking zero off the closure of the nonzero locus. -/
def ratio {Z : Type*} [TopologicalSpace Z] (a b : Z → ℂ) (z : Z) :=
  if z ∈ closure {z | b z ≠ 0} then
    limUnder (𝓝[{z | b z ≠ 0}] z) (fun z => a z / b z) else 0

lemma awayClosure {Z : Type*} [TopologicalSpace Z] {s : Set Z} {z : Z} :
    z ∉ closure s ↔ ∀ᶠ w in 𝓝 z, w ∉ s := by rw [mem_closure_iff_frequently,not_frequently]

lemma localRatio {n : ℕ} {a b : X → ℂ} (e : AnalyticChart A.toLocalComplexSheaf n)
    (ho : IsOpenEmbedding e.coord) (x : e.domain)
    {g h : Cn n → ℂ}
    (dg : ∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ g z)
    (dh : ∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ h z)
    {M : ℝ} (pos : 0 ≤ M)
    (rep : ∀ᶠ z in 𝓝 x, g (e.coord z) = a z.val ∧ h (e.coord z) = b z.val ∧
      ‖a z.val‖ ≤ M * ‖b z.val‖) :
    ∃ F : Cn n → ℂ, (∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ F z) ∧
      ∀ᶠ z in 𝓝 x, F (e.coord z) = ratio a b z.val ∧
        ‖ratio a b z.val‖ ≤ M ∧ a z.val = ratio a b z.val * b z.val := by
  have bound : ∀ᶠ z in 𝓝 (e.coord x), ‖g z‖ ≤ M * ‖h z‖ := by
    rw [← ho.map_nhds_eq x]
    exact rep.mono fun z hz => by change ‖g (e.coord z)‖ ≤ M * ‖h (e.coord z)‖; rw [hz.1,hz.2.1]; exact hz.2.2
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (dg.and (dh.and bound))
  let V := Metric.ball (e.coord x) r
  have o : IsOpen V := Metric.isOpen_ball
  have xv : e.coord x ∈ V := Metric.mem_ball_self hr
  let Z := {w ∈ V | h w = 0}
  have ev : ∀ᶠ z in 𝓝 x, e.coord z ∈ V := ho.continuous.continuousAt (o.mem_nhds xv)
  have inc := e.domain.isOpen.isOpenEmbedding_subtypeVal
  by_cases all : V ⊆ Z
  · refine ⟨fun _ => 0,Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
    have zero : ∀ᶠ z in 𝓝 x.val, b z = 0 := by
      rw [← inc.map_nhds_eq x]
      exact (rep.and ev).mono fun z hz => hz.1.2.1.symm.trans (all hz.2).2
    filter_upwards [rep,continuous_subtype_val.continuousAt.eventually
      (eventually_eventually_nhds.mpr zero)] with z hz hu
    have hn : z.val ∉ closure {z | b z ≠ 0} :=
      awayClosure.mpr (by exact hu.mono fun _ he => not_not.mpr he)
    have az : a z.val = 0 := norm_le_zero_iff.mp (by simpa [hu.self_of_nhds] using hz.2.2)
    simp [ratio,hn,az,pos]
  have hg : DifferentiableOn ℂ g V := fun _ hw => (sub hw).1.differentiableWithinAt
  have hh : DifferentiableOn ℂ h V := fun _ hw => (sub hw).2.1.differentiableWithinAt
  have an : IsAnalyticSubset V Z := by
    refine ⟨o,fun _ hz => hz.1,fun z hz => ⟨V,o,hz,Set.Subset.rfl,1,fun _ => h,
      fun _ => (holomorphicIff o).mpr hh,fun w hw => ?_⟩⟩
    exact ⟨fun k _ => k.2,fun k => ⟨hw,k 0⟩⟩
  have nc : ∀ z ∈ V, ¬ connectedComponentIn V z ⊆ Z := by
    intro z hz
    rwa [(convex_ball (e.coord x) r).isPreconnected.connectedComponentIn hz]
  have nz (z) (hz : z ∈ V \ Z) : h z ≠ 0 := fun k => hz.2 ⟨hz.1,k⟩
  have op : IsOpen (V \ Z) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [o.mem_nhds hz.1, (hh.continuousOn.continuousAt (o.mem_nhds hz.1))
      (isOpen_ne.mem_nhds (nz z hz))] with w hw hn
    exact ⟨hw,fun k => hn k.2⟩
  have hol : HolomorphicOn (fun z => g z / h z) (V \ Z) := (holomorphicIff op).mpr
    (by simp only [div_eq_mul_inv]; exact (hg.mono Set.sdiff_subset).mul ((hh.mono Set.sdiff_subset).inv nz))
  have bd (z) (hz : z ∈ V \ Z) : ‖g z / h z‖ ≤ M := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (nz z hz))]
    exact (sub hz.1).2.2
  obtain ⟨F,hF,agree,_⟩ := boundedExtension an nc hol
    (fun _ _ => ⟨M,by filter_upwards [self_mem_nhdsWithin] with z hz; exact bd z hz⟩)
  have cf := (powerDifferentiable hF).continuousOn
  have near : ∀ᶠ z in 𝓝 x, b z.val ≠ 0 → F (e.coord z) = a z.val / b z.val := by
    filter_upwards [rep,ev] with z hz hv ne
    rw [← hz.1,← hz.2.1]
    exact agree ⟨hv,fun k => ne (hz.2.1.symm.trans k.2)⟩
  refine ⟨F,?_,?_⟩
  · filter_upwards [o.mem_nhds xv] with z hz
    exact (powerDifferentiable hF).differentiableAt (o.mem_nhds hz)
  filter_upwards [rep,ev,eventually_eventually_nhds.mpr rep,
    eventually_eventually_nhds.mpr near] with z hz hv repz nearz
  have dense := BoundedExtension.dense an nc hv
  have ct := cf.continuousAt (o.mem_nhds hv)
  have inCl : z.val ∈ closure {w | b w ≠ 0} := by
    by_contra hn
    have h0 := continuous_subtype_val.continuousAt.eventually (awayClosure.mp hn)
    have eq : ∀ᶠ w in 𝓝 (e.coord z), h w = 0 := by
      rw [← ho.map_nhds_eq z]
      exact (repz.and h0).mono fun w hw => hw.1.2.1.trans (not_not.mp hw.2)
    exact (awayClosure.mpr (eq.mono fun w hw k => nz w k hw)) dense
  have rat : ratio a b z.val = F (e.coord z) := by
    unfold ratio
    rw [ite_eq_left inCl]
    let := mem_closure_iff_nhdsWithin_neBot.mp inCl
    apply Tendsto.limUnder_eq
    apply tendsto_def.mpr
    intro S hS
    apply eventually_nhdsWithin_iff.mpr
    rw [← inc.map_nhds_eq z]
    exact (nearz.and ((ct.comp ho.continuous.continuousAt) hS)).mono fun w hw ne =>
      (show a w.val / b w.val ∈ S by rw [← hw.1 ne]; exact hw.2)
  rw [rat]
  refine ⟨rfl,?_,?_⟩
  · by_contra! hn
    have lt := ct.norm.eventually (lt_mem_nhds hn)
    exact (awayClosure.mpr (lt.mono fun w hw k =>
      (not_lt.mpr (bd w k)) (by rw [agree k] at hw; exact hw))) dense
  · by_cases ne : b z.val = 0
    · have az : a z.val = 0 := norm_le_zero_iff.mp (by simpa [ne] using hz.2.2)
      simp [az,ne]
    rw [nearz.self_of_nhds ne,div_mul_cancel₀ _ ne]

def sectionFn (A : ComplexSpace X) {D : Opens X} (s : Scalars A.ring D) (z : X) : ℂ :=
  if h : z ∈ D then value A D z h s else 0

lemma sectionFn_val (A : ComplexSpace X) {D : Opens X} (s : Scalars A.ring D)
    {z : X} (hz : z ∈ D) : sectionFn A s z = value A D z hz s :=
  dite_eq_left hz

lemma localQuotient {D W : Opens X} (s : Scalars A.ring D) (t : Scalars A.ring W)
    (x : X) (reg : RegularPoint A x) (hd : x ∈ D) (hw : x ∈ W) {M : ℝ} (pos : 0 ≤ M)
    (bound : ∀ᶠ z in 𝓝 x, ‖sectionFn A s z‖ ≤ M * ‖sectionFn A t z‖) :
    ∃ (L : Opens X) (v : Scalars A.ring L), x ∈ L ∧
      ∀ z : L, value A L z.val z.property v = ratio (sectionFn A s) (sectionFn A t) z.val ∧
        ‖value A L z.val z.property v‖ ≤ M ∧
        sectionFn A s z.val = value A L z.val z.property v * sectionFn A t z.val := by
  obtain ⟨n,e,hx,hn⟩ := reg
  have ho : IsOpenEmbedding e.coord := by
    refine ⟨e.embedding,?_⟩
    rw [e.image]
    have : IsEmpty (Fin e.count) := hn.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    simpa using e.ambient.isOpen
  let a : e.domain := ⟨x,hx⟩
  obtain ⟨g,dg,hg⟩ := localRep e a hd s
  obtain ⟨h,dh,hh⟩ := localRep e a hw t
  have ct := continuous_subtype_val.tendsto a
  obtain ⟨F,dF,hF⟩ := localRatio (a := sectionFn A s) (b := sectionFn A t)
    e ho a dg dh pos (by
      filter_upwards [ct.eventually hg,ct.eventually hh,ct.eventually bound] with b hb kb bd
      obtain ⟨_,j,hj⟩ := hb
      obtain ⟨_,k,hk⟩ := kb
      refine ⟨?_,?_,bd⟩
      · rw [sectionFn_val A s j]
        exact (constantResidue A _).injective (hj.symm.trans (value_residue A j s).symm)
      · rw [sectionFn_val A t k]
        exact (constantResidue A _).injective (hk.symm.trans (value_residue A k t).symm))
  obtain ⟨V,v,hv,loc⟩ := realizeLocal e a F dF
  rw [nhds_subtype_eq_comap,eventually_comap] at hF
  obtain ⟨N,hN,o,m⟩ := mem_nhds_iff.mp hF
  let L : Opens X := V ⊓ ⟨N,o⟩
  let i : L ⟶ V := homOfLE inf_le_left
  refine ⟨L,A.ring.obj.map i.op v,⟨hv,m⟩,fun z => ?_⟩
  obtain ⟨k,hk⟩ := loc ⟨z.val,z.property.1⟩
  have eq : value A V z.val (i.le z.property) v = F (e.coord ⟨z.val,k⟩) :=
    (constantResidue A _).injective ((value_residue A _ _).trans hk)
  obtain ⟨he,bd,heq⟩ := hN z.property.2 ⟨z.val,k⟩ rfl
  rw [value_restrict,eq,he]
  exact ⟨rfl,bd,heq⟩

lemma glueQuotient {D W : Opens X} (s : Scalars A.ring D) (t : Scalars A.ring W)
    (L : Opens X) (d : regPart A L ≤ D) (w : regPart A L ≤ W) {M : ℝ} (pos : 0 ≤ M)
    (bound : ∀ z ∈ regPart A L, ‖sectionFn A s z‖ ≤ M * ‖sectionFn A t z‖) :
    ∃ v : weakSections A L, ∀ z : regPart A L,
      sectionFn A s z.val = value A _ z.val z.property v.val * sectionFn A t z.val := by
  let R := regPart A L
  choose V v m hv using fun z : R => localQuotient s t z.val z.property.2 (d z.property)
    (w z.property) pos (by filter_upwards [R.isOpen.mem_nhds z.property] with b hb; exact bound b hb)
  let N := fun z : R => V z ⊓ R
  let i := fun z : R => Opens.infLELeft (V z) R
  let j := fun z : R => Opens.infLERight (V z) R
  let q := fun z : R => A.ring.obj.map (i z).op (v z)
  have cover : R ≤ iSup N := fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,m _,hz⟩
  have hc : IsCompatible A.ring.obj N q := by
    intro a b
    apply sub_eq_zero.mp
    apply regularVanish (A := A)
      (show N a ⊓ N b ≤ regularLocus A from fun _ h => h.1.2.2)
    intro z hz
    apply (zeroRes (A := A) hz _).mp
    unfold q
    rw [map_sub,sub_eq_zero,← value_residue,← value_residue,value_restrict,value_restrict,
      value_restrict,value_restrict]
    exact congrArg (constantResidue A _) ((hv a ⟨z,hz.1.1⟩).1.trans (hv b ⟨z,hz.2.1⟩).1.symm)
  obtain ⟨u,hu,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring N R j cover q hc
  have he (z : R) : value A R z.val z.property u = value A (V z) z.val (m z) (v z) := by
    have h : z.val ∈ N z := ⟨m z,z.property⟩
    exact (value_restrict A (j z) h u).symm.trans
      ((congrArg (value A _ _ h) (hu z)).trans (value_restrict A (i z) h (v z)))
  have bd : WeakBound A L u := by
    intro x hx _
    refine ⟨L,M,hx,fun z _ hz => ⟨_,(value_residue A hz u).symm,?_⟩⟩
    rw [he ⟨z,hz⟩]
    exact (hv ⟨z,hz⟩ ⟨_,m _⟩).2.1
  refine ⟨⟨u,bd⟩,fun z => ?_⟩
  exact (hv z ⟨_,m z⟩).2.2.trans (congrArg (fun c => c * sectionFn A t z.val) (he z).symm)

abbrev regFilter (A : ComplexSpace X) (x : X) := 𝓝[(regularLocus A : Set X)] x

def evalWeakAt (A : ComplexSpace X) (x : X) (W : Opens X) (hx : x ∈ W) :
    weakSections A W →+* Germ (regFilter A x) ℂ :=
  evalAlong _ (p := fun z => z ∈ regPart A W)
    (eventually_nhdsWithin_iff.mpr ((W.isOpen.eventually_mem hx).mono fun _ h k => ⟨h,k⟩))
    (fun z hz => (value A _ z hz).comp (weakSections A W).subtype)

lemma weakValues (A : ComplexSpace X) (x : X) :
    ∃ H : weakStalk A x →+* Germ (regFilter A x) ℂ,
      ∀ W hx (s : weakSections A W), H (germ (weakSheaf A).obj W x hx s) =
        Germ.coeRingHom _ (sectionFn A s.val) := by
  obtain ⟨H,he⟩ := descendValues (weakSheaf A) x (evalWeakAt A x) (by
    intro D W i hx s
    apply evalAlong_eq.mpr
    exact Eventually.of_forall fun _ h _ => value_restrict A (regIncl A i) h s.val)
  exact ⟨H,fun W hx s => he W hx s⟩

lemma weakBoundAt {D : Opens X} (s : weakSections A D) {x : X} (hx : x ∈ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in regFilter A x, ‖sectionFn A s.val z‖ ≤ M := by
  by_cases h : RegularPoint A x
  · let z : regPart A D := ⟨x,hx,h⟩
    refine ⟨‖value A _ x z.property s.val‖ + 1,by positivity,?_⟩
    apply Eventually.filter_mono nhdsWithin_le_nhds
    change ∀ᶠ b in 𝓝 z.val, _
    rw [← (regPart A D).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    apply eventually_map.mpr
    filter_upwards [(value_continuous A s.val).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one (‖value A _ x z.property s.val‖)))] with b hb
    rw [sectionFn_val A s.val b.property]
    exact le_of_lt hb
  obtain ⟨V,M,hv,b⟩ := s.property x hx h
  refine ⟨max M 0,le_max_right _ _,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [D.isOpen.mem_nhds hx,V.isOpen.mem_nhds hv] with z hz hz' hr
  have k : z ∈ regPart A D := ⟨hz,hr⟩
  obtain ⟨c,e,l⟩ := b z hz' k
  rw [sectionFn_val A s.val k,(constantResidue A z).injective ((value_residue A k s.val).trans e)]
  exact l.trans (le_max_left _ _)

open Polynomial in
lemma integralHomogeneous {R : Type*} [CommRing R] [_root_.IsDomain R]
    (a b : R) (hb : b ≠ 0)
    (integ : IsIntegral R (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b)) :
    ∃ (d : ℕ) (c : Fin d → R),
      a^d + ∑ j, c j * a^j.val * b^(d-j.val) = 0 := by
  let i := algebraMap R (FractionRing R)
  have nz : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr hb
  obtain ⟨P,mon,root⟩ := integ
  refine ⟨P.natDegree,fun j => P.coeff j.val,?_⟩
  change aeval (i a / i b) P = 0 at root
  rw [mon.as_sum] at root
  simp only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C] at root
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_add,map_pow,map_sum,map_zero]
  apply Eq.trans _ ((congrArg (fun z => z * i b ^ P.natDegree) root).trans (zero_mul _))
  rw [add_mul,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  congr 1
  · rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ nz)]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul,map_pow,div_pow]
    change i _ * i a ^ j.val * i b ^ (P.natDegree - j.val) =
      i _ * (i a ^ j.val / i b ^ j.val) * i b ^ P.natDegree
    conv_rhs => rhs; rw [← Nat.add_sub_of_le j.isLt.le,pow_add]
    rw [← mul_assoc, mul_assoc (i _) (_ / _) _,div_mul_cancel₀ _ (pow_ne_zero _ nz)]

lemma boundHomogeneous {d : ℕ} (a b : ℂ) (c : Fin d → ℂ)
    (eq : a^d + ∑ j, c j * a^j.val * b^(d-j.val) = 0) :
    ‖a‖ ≤ (1 + ∑ j, ‖c j‖) * ‖b‖ := by
  have pos : 0 ≤ ∑ j, ‖c j‖ := by positivity
  by_cases h : ‖a‖ ≤ ‖b‖
  · exact h.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have lt := lt_of_not_ge h
  have pa : 0 < ‖a‖ := (norm_nonneg _).trans_lt lt
  have aux (j : Fin d) : ‖c j * a^j.val * b^(d-j.val)‖ ≤
      ‖c j‖ * ‖b‖ * ‖a‖^(d-1) := by
    have e : d-j.val = d-j.val-1+1 := by omega
    rw [norm_mul,norm_mul,norm_pow,norm_pow,e,pow_succ]
    calc
      _ ≤ ‖c j‖ * ‖a‖^j.val * (‖a‖^(d-j.val-1) * ‖b‖) := by gcongr
      _ = _ := by rw [show d-1 = j.val + (d-j.val-1) by omega,pow_add]; ring
  have dn : d ≠ 0 := by
    rintro rfl
    simp at eq
  apply le_of_mul_le_mul_right _ (pow_pos pa (d-1))
  calc
    _ = ‖a^d‖ := by rw [norm_pow,← pow_succ',Nat.sub_add_cancel (by omega)]
    _ = ‖∑ j, c j * a^j.val * b^(d-j.val)‖ := by rw [eq_neg_of_add_eq_zero_left eq,norm_neg]
    _ ≤ _ := (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => aux j)).trans (by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      gcongr
      linarith))

lemma weakDivision {x : X} {D W : Opens X} (hd : x ∈ D) (hw : x ∈ W)
    (s : weakSections A D) (t : weakSections A W) {M : ℝ} (pos : 0 ≤ M)
    (bound : ∀ᶠ z in regFilter A x, ‖sectionFn A s.val z‖ ≤ M * ‖sectionFn A t.val z‖) :
    ∃ v : weakStalk A x, germ (weakSheaf A).obj D x hd s =
      v * germ (weakSheaf A).obj W x hw t := by
  obtain ⟨V,hV,opn,h⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp bound)
  let L : Opens X := ⟨V,opn⟩ ⊓ D ⊓ W
  let i : L ⟶ D := homOfLE (inf_le_left.trans inf_le_right)
  let j : L ⟶ W := homOfLE inf_le_right
  have hl : x ∈ L := ⟨⟨h,hd⟩,hw⟩
  obtain ⟨v,hv⟩ := glueQuotient (A := A) s.val t.val L
    (inf_le_inf i.le le_rfl) (inf_le_inf j.le le_rfl) pos (fun _ hz => hV hz.1.1.1 hz.2)
  have e : weakRestriction A i s = v * weakRestriction A j t := by
    apply sub_eq_zero.mp
    apply weakVanish
    intro z
    change value A _ z.val z.property (A.ring.obj.map (regIncl A i).op s.val -
      v.val * A.ring.obj.map (regIncl A j).op t.val) = 0
    rw [map_sub,map_mul,value_restrict,value_restrict,sub_eq_zero]
    have hh := hv z
    rw [sectionFn_val A s.val ((regIncl A i).le z.property),
      sectionFn_val A t.val ((regIncl A j).le z.property)] at hh
    exact hh
  let p := (germ (weakSheaf A).obj L x hl).hom
  refine ⟨p v,?_⟩
  have es : p (weakRestriction A i s) = germ (weakSheaf A).obj D x hd s :=
    germ_res_apply (weakSheaf A).obj i x hl s
  have et : p (weakRestriction A j t) = germ (weakSheaf A).obj W x hw t :=
    germ_res_apply (weakSheaf A).obj j x hl t
  rw [← es,← et,e]
  exact map_mul p v (weakRestriction A j t)

lemma weakEquation {x : X} {D W : Opens X} (hd : x ∈ D) (hw : x ∈ W)
    (s : weakSections A D) (t : weakSections A W) {d : ℕ} (c : Fin d → weakStalk A x)
    (eq : (germ (weakSheaf A).obj D x hd s)^d +
      ∑ j, c j * (germ (weakSheaf A).obj D x hd s)^j.val *
        (germ (weakSheaf A).obj W x hw t)^(d-j.val) = 0) :
    ∃ v : weakStalk A x, germ (weakSheaf A).obj D x hd s =
      v * germ (weakSheaf A).obj W x hw t := by
  obtain ⟨H,ev⟩ := weakValues A x
  choose V hv b hb using fun j => exists_germ_eq (weakSheaf A).obj (c j)
  let q : ∀ j, weakSections A (V j) := b
  choose M pos bd using fun j => weakBoundAt (q j) (hv j)
  refine weakDivision hd hw s t (M := 1 + ∑ j, M j)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => pos j)) ?_
  let a := sectionFn A s.val
  let r := sectionFn A t.val
  let f := fun j => sectionFn A (q j).val
  let I := Germ.coeRingHom (R := ℂ) (regFilter A x)
  have hc (j) : H (c j) = I (f j) :=
    (congrArg H (hb j).symm).trans (ev _ _ (q j))
  have e : I (a^d + ∑ j, f j * a^j.val * r^(d-j.val)) = I 0 := by
    have e' := congrArg H eq
    simp only [map_add,map_sum,map_mul,map_pow,map_zero,hc,ev D hd s,ev W hw t] at e' ⊢
    exact e'
  have he : a^d + ∑ j, f j * a^j.val * r^(d-j.val) =ᶠ[regFilter A x] (0 : X → ℂ) :=
    Germ.coe_eq.mp e
  filter_upwards [he,eventually_all.mpr bd] with z hz hz'
  simp only [Pi.add_apply,Pi.pow_apply,Finset.sum_apply,Pi.mul_apply,Pi.zero_apply] at hz
  exact (boundHomogeneous (a z) (r z) (fun j => f j z) hz).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hz' j))
      (norm_nonneg _))

/-- An integral fraction satisfies a homogeneous equation. Its coefficient bounds
allow division as a weak germ, even on open pieces where both sections vanish. -/
lemma closedOfWeak {R : Type*} [CommRing R] [_root_.IsDomain R] {x : X}
    (E : R ≃+* weakStalk A x) : IsIntegrallyClosed R := by
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro z hz
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R z
  have ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨d,c,eq⟩ := integralHomogeneous a b ne hz
  obtain ⟨D,hd,s,hs⟩ := exists_germ_eq (weakSheaf A).obj (E a)
  obtain ⟨W,hw,t,ht⟩ := exists_germ_eq (weakSheaf A).obj (E b)
  obtain ⟨v,hv⟩ := weakEquation (A := A) hd hw s t (fun j => E (c j)) (by
    rw [hs,ht]
    simpa only [map_add,map_mul,map_sum,map_pow,map_zero] using congrArg E eq)
  have h : a = E.symm v * b := by
    apply E.injective
    rw [map_mul,E.apply_symm_apply,← hs,← ht]
    exact hv
  refine ⟨E.symm v,?_⟩
  rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr ne),
    ← map_mul,h.symm]

end FourVolumes.AN05.LocalNormalization

namespace FourVolumes.AN05
open LocalNormalization GraphModel
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

theorem localNormalization_conditional (normal : Expected.normalLocus.{u})
    (graph : Expected.graphClosure.{u}) : Expected.localNormalization.{u} := by
  intro X A red x irr
  have dom := baseDomain red x irr
  obtain ⟨U,hx,r,f,s,h,g,d,a,gen,val,_,dense,num,_,rest⟩ := graph A red x irr
  obtain ⟨_,sub,_,cl,gr,fin,sur,one,B,ν,redB,emb,proj⟩ := rest
  let := graphFirstCountable emb
  have iso : ∀ W : Opens X, W ≤ regPart A U → Function.Bijective (ν.pull.hom.app (op W)) :=
    fun W le => ⟨pullInjective ν proj sur W le,
      pullSurjective ν proj fin sur gr (regularStalk ν redB proj emb gr) W le⟩
  refine ⟨U,hx,r,f,_,B,ν,gen,cl,redB,proj,fin,sur,one,denseRegular cl gr,
    regularHomeomorph fin sur gr,iso,?_⟩
  have center : ∀ y, ν.map y = x → NormalAt B y := by
    intro y hy
    have p := atCenter ν proj fin sur iso ⟨x,hx⟩ one y hy
    subst x
    obtain ⟨domain,E,_⟩ := centerDomain ν proj redB emb cl gr y p gen dom s val dense num sur
      (fun z hz j => (sub hz j).1)
    exact ⟨domain,closedOfWeak E⟩
  obtain ⟨V,hv,le,hn⟩ := shrinkNormal normal A fin B redB ⟨x,hx⟩
    (fun y e => center y ((proj y).trans (congrArg Subtype.val e)))
  exact ⟨V,hv,le,fun y hy => hn y (by rwa [proj] at hy)⟩

end FourVolumes.AN05

universe v8_closure_b3fe52948fa9a31e_u0
theorem _root_.«FourVolumes».«AN05».«localNormalization» : _root_.«FourVolumes».«AN05».«Expected».«localNormalization».{v8_closure_b3fe52948fa9a31e_u0} :=
  @_root_.«FourVolumes».«AN05».«localNormalization_conditional».{v8_closure_b3fe52948fa9a31e_u0} (@_root_.«FourVolumes».«AN05».«normalLocus».{v8_closure_b3fe52948fa9a31e_u0}) (@_root_.«FourVolumes».«AN05».«graphClosure».{v8_closure_b3fe52948fa9a31e_u0})
