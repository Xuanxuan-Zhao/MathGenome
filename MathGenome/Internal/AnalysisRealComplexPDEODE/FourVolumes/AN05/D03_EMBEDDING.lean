import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ChartQuotient
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.FspaceOpenMapping
import Mathlib.Topology.Separation.CompletelyRegular
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_EMBEDDING
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DirectionSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PairSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.MinimalEmbedding
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CountableRatios
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.AnalyticPaths
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Nat

import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.Algebra

/- We need Baire only for finite tuples of global functions. First lift
sections through any generating row on an embedded polydisk. Then use
a countable product of spaces of scalar lifts with closed matching
conditions, and the open mapping theorem for the extra patch tests. -/

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_PROPER
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DirectionSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PairSeparation
noncomputable section
open Topology TopologicalSpace Set Filter TopCat.Presheaf CategoryTheory Opposite
namespace FourVolumes.AN05.SteinEmbedding.Lifting
open Operations Oka BlockGenerators
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {X : TopCat.{0}} {A : ComplexSpace X} {m : ℕ}
    (C : AnalyticChart A.toLocalComplexSheaf m)

abbrev Y := TopCat.of C.ambient

def incl : domain C.domain ⟶ Y C := TopCat.ofHom
  ⟨fun x => ⟨C.coord x,C.inside x⟩,C.embedding.continuous.subtype_mk _⟩

lemma closed : IsClosedEmbedding (incl C) := by
  have e : IsEmbedding (incl C) := (IsEmbedding.subtypeVal.of_comp_iff).mp C.embedding
  refine ⟨e,?_⟩
  have eq : range (incl C) = ⋂ i, {z : Y C | C.eqn i z.val = 0} := by
    ext z
    have iff : z ∈ range (incl C) ↔ z.val ∈ range C.coord :=
      ⟨fun ⟨x,h⟩ => ⟨x,congrArg Subtype.val h⟩,fun ⟨x,h⟩ => ⟨x,Subtype.ext h⟩⟩
    rw [iff,C.image,mem_iInter]
    exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩
  rw [eq]
  exact isClosed_iInter fun i => isClosed_eq (powerDifferentiable (C.holo i)).continuousOn.domRestrict
    continuous_const

abbrev Q := directImage (incl C) (onDomain A.ring C.domain)
abbrev cut (U : Opens (Y C)) := big C.domain (ClosedPush.pre (incl C) U)
lemma sub (U : Opens (Y C)) : cut C U ≤ C.domain := inside _ _
lemma downCut {U : Opens (Y C)} {x : C.domain} (h : x.val ∈ cut C U) : incl C x ∈ U :=
  down h

lemma shrink {U : Opens (Y C)} {W : Opens X} (h : W ≤ cut C U) :
    ∃ V : Opens (Y C), V ≤ U ∧ cut C V = W := by
  obtain ⟨D,k,rfl⟩ := shrinkOpen h
  obtain ⟨V,l,e⟩ := ClosedPush.cut (closed C) D k
  exact ⟨V,l,congrArg (big C.domain) e⟩

lemma existsSection (U : Opens (Y C)) (f : Cn m → ℂ) (hf : HolomorphicOn f (big (X := TopCat.of (Cn m)) C.ambient U)) :
    ∃ s : Scalars A.ring (cut C U), ∀ x : C.domain, ∀ h : incl C x ∈ U,
      st A.ring _ x.val (show x.val ∈ cut C U from ⟨x,h,rfl⟩) s =
      C.proj x (ambientGerm f (big (X := TopCat.of (Cn m)) C.ambient U).isOpen hf _ ⟨incl C x,h,rfl⟩) := by
  let T := cut C U
  let y : T → C.domain := fun x => ⟨x.val,sub C U x.property⟩
  choose W l s hw hs using fun x : T =>
    C.sections (big (X := TopCat.of (Cn m)) C.ambient U) f hf (y x) ⟨incl C (y x),downCut C x.property,rfl⟩
  let D := fun x => W x ⊓ T
  let t := fun x => rs A.ring (show D x ≤ W x from inf_le_left) (s x)
  have et (x : T) (z : X) (hz : z ∈ D x) :
      st A.ring (D x) z hz (t x) =
      C.proj (y ⟨z,hz.2⟩) (ambientGerm f (big (X := TopCat.of (Cn m)) C.ambient U).isOpen hf _
        ⟨incl C (y ⟨z,hz.2⟩),downCut C hz.2,rfl⟩) := by
    unfold t
    rw [stRes]
    exact (hs x ⟨z,hz.1⟩).choose_spec
  have hc : IsCompatible A.ring.obj D t := by
    intro i j
    apply section_ext A.ring
    intro z hz
    rw [germ_res_apply A.ring.obj _ _ _ (t i),germ_res_apply A.ring.obj _ _ _ (t j)]
    exact (et i z hz.1).trans (et j z hz.2).symm
  obtain ⟨b,hb,_⟩ := TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring D T
    (fun _ => homOfLE inf_le_right)
    (fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩,hw _,h⟩) t hc
  refine ⟨b,fun x h => ?_⟩
  let z : T := ⟨x.val,x,h,rfl⟩
  have e := et z x.val ⟨hw z,z.property⟩
  rw [← hb] at e
  exact (stRes A.ring inf_le_right (show x.val ∈ D z from ⟨hw z,z.property⟩) b).symm.trans e

open ChartQuotient

def amb : Ambient (Y C) m :=
  let e := C.ambient.isOpen.isOpenEmbedding_subtypeVal
  let M := BlockAB.chartModel (X := Y C) e
  ⟨Subtype.val,e,_,(Manifold.holoRingExists M.choose).some,M.choose_spec⟩

abbrev R := (amb C).O.ring
abbrev up (U : Opens (Y C)) := big (X := TopCat.of (Cn m)) C.ambient U
abbrev E (y : Y C) : analyticStalk (R C) y ≃+* germRing y.val :=
  (stalkView (amb C) y).choose

def sectionAt (U : Opens (Y C)) (s : Scalars (R C) U) : Scalars (Q C) U :=
  (existsSection C U _ (analytic (amb C) U s)).choose

lemma point (U : Opens (Y C)) (s : Scalars (R C) U) (x : C.domain) (h : incl C x ∈ U) :
    st A.ring (cut C U) x.val ⟨x,h,rfl⟩ (sectionAt C U s) =
      C.proj x (E C (incl C x) (st (R C) U (incl C x) h s)) := by
  refine ((existsSection C U _ (analytic (amb C) U s)).choose_spec x h).trans ?_
  exact congrArg (C.proj x) (Subtype.ext ((stalkView (amb C) (incl C x)).choose_spec U h s).symm)

lemma extQ (U : Opens (Y C)) (s t : Scalars (Q C) U)
    (H : ∀ x : C.domain, ∀ h : incl C x ∈ U, st A.ring (cut C U) x.val ⟨x,h,rfl⟩ s =
      st A.ring (cut C U) x.val ⟨x,h,rfl⟩ t) : s = t := by
  apply section_ext A.ring (cut C U)
  rintro _ ⟨x,h,rfl⟩
  exact H x h

def pull : R C ⟶ Q C := by
  let p (U : Opens (Y C)) : Scalars (R C) U →+* Scalars (Q C) U :=
    { toFun := sectionAt C U
      map_one' := by
        apply extQ
        intro x h
        erw [point C U _ x h,map_one,map_one,map_one]; exact (map_one (st A.ring (cut C U) x.val ⟨x,h,rfl⟩)).symm
      map_zero' := by
        apply extQ
        intro x h
        erw [point C U _ x h,map_zero,map_zero,map_zero]; exact (map_zero (st A.ring (cut C U) x.val ⟨x,h,rfl⟩)).symm
      map_add' := by
        intro a b
        apply extQ
        intro x h
        erw [point C U _ x h,map_add,map_add,map_add]
        exact ((map_add (st A.ring (cut C U) x.val ⟨x,h,rfl⟩) (sectionAt C U a)
          (sectionAt C U b)).trans (congrArg₂ (· + ·) (point C U a x h) (point C U b x h))).symm
      map_mul' := by
        intro a b
        apply extQ
        intro x h
        erw [point C U _ x h,map_mul,map_mul,map_mul]
        exact ((map_mul (st A.ring (cut C U) x.val ⟨x,h,rfl⟩) (sectionAt C U a)
          (sectionAt C U b)).trans (congrArg₂ (· * ·) (point C U a x h) (point C U b x h))).symm }
  refine ⟨⟨fun U => RingCat.ofHom (p U.unop),?_⟩⟩
  intro U V i
  apply ConcreteCategory.hom_ext
  intro a
  change sectionAt C V.unop (rs (R C) i.unop.le a) =
    rs A.ring (push ((Opens.map (incl C)).monotone i.unop.le)) (sectionAt C U.unop a)
  apply section_ext A.ring (cut C V.unop)
  rintro _ ⟨x,h,rfl⟩
  exact ((point C V.unop _ x h).trans (by rw [stRes])).trans
    ((stRes A.ring _ _ _).trans (point C U.unop a x (i.unop.le h))).symm

lemma represented {U : Opens (Y C)} {f : Cn m → ℂ} (hf : HolomorphicOn f (up C U)) :
    ∃ s : Scalars (R C) U, ∀ y : Y C, ∀ h : y ∈ U,
      E C y (st (R C) U y h s) = ambientGerm f (up C U).isOpen hf y.val ⟨y,h,rfl⟩ := by
  obtain ⟨s,hs⟩ := ((amb C).O.image U (fun y => f y.val.val)).mpr
    (((amb C).chart U _).mpr ⟨f,hf,fun _ => rfl⟩)
  refine ⟨s,fun y h => Subtype.ext (((stalkView (amb C) y).choose_spec U h s).trans ?_)⟩
  apply Germ.coe_eq.mpr
  filter_upwards [(up C U).isOpen.mem_nhds (show y.val ∈ up C U from ⟨y,h,rfl⟩)]
  rintro _ ⟨z,hz,rfl⟩
  exact (expanded (amb C) U _ ⟨z,hz⟩).trans
    ((view_apply _ _ _ _).trans (congrFun hs ⟨z,hz⟩))

lemma away {U : Opens (Y C)} (y : Y C) (h : y ∈ U) (ne : y ∉ range (incl C)) :
    ∃ V ≤ U, y ∈ V ∧ ∀ s t : Scalars (Q C) V, s = t := by
  obtain ⟨V,v,l,k⟩ := ClosedPush.away (closed C) ne h
  exact ⟨V,v,l,fun s t => extQ C V s t fun x hx => (k x hx).elim⟩

lemma localSur : IsLocallySurjective (pull C).hom := by
  apply (isLocallySurjective_iff _).mpr
  intro U t y hy
  by_cases h : y ∈ range (incl C)
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨b,hb⟩ := C.onto x (st A.ring (cut C U) x.val ⟨x,hy,rfl⟩ t)
    obtain ⟨V,k,hv,a,ha⟩ := exists_le_germ_eq (R C).obj ((E C (incl C x)).symm b) hy
    have eq := point C V a x hv
    change st (R C) V _ hv a = _ at ha
    rw [ha,RingEquiv.apply_symm_apply] at eq
    obtain ⟨W,hw,i,j,e⟩ := germ_eq A.ring.obj x.val
      (show x.val ∈ cut C V from ⟨x,hv,rfl⟩) (show x.val ∈ cut C U from ⟨x,hy,rfl⟩)
      (sectionAt C V a) t (eq.trans hb)
    obtain ⟨D,l,rfl⟩ := shrink C i.le
    refine ⟨D,l.trans k,⟨rs (R C) l a,?_⟩,downCut C hw⟩
    change reduce (pull C) D _ = rs (Q C) (l.trans k) t
    rw [reduceRes]
    exact e
  · obtain ⟨V,l,hv,r⟩ := away C y hy h
    exact ⟨V,l,⟨0,r _ _⟩,hv⟩

lemma generateAt {n : ℕ} {U : Opens (Y C)} (s : Vec (R C) ⊤ n) (a : Scalars (R C) U)
    (y : Y C) (hy : y ∈ U)
    (mem : E C y (st (R C) U y hy a) ∈
      Ideal.span (range fun i => E C y (st (R C) ⊤ y trivial (s i)))) :
    ∃ (D : Opens (Y C)) (l : D ≤ U), y ∈ D ∧
      ∃ b, familyMap (reg (R C)) s (l.trans le_top) b = restrict (reg (R C)) l a := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  obtain ⟨V,k,hv,b,hb⟩ := common hy (fun V => Scalars (R C) V)
    (fun i V _ t => ∀ h : y ∈ V, st (R C) V y h t = (E C y).symm (r i))
    (fun _ _ _ t ht W l => ⟨rs (R C) l t,fun h => (stRes _ _ _ _).trans (ht _)⟩)
    (fun i => by
      obtain ⟨W,l,hw,t,ht⟩ := exists_le_germ_eq (R C).obj ((E C y).symm (r i)) hy
      exact ⟨W,l,hw,t,fun _ => ht⟩)
  have eq : st (R C) V y hv (familyMap (reg (R C)) s le_top b) =
      st (R C) U y hy a := by
    apply (E C y).injective
    rw [stComb,map_sum]
    simp only [map_mul,hb,RingEquiv.apply_symm_apply]
    exact hr
  obtain ⟨W,hw,i,j,e⟩ := germ_eq (R C).obj y hv hy _ _ eq
  refine ⟨W,j.le,hw,restrictTuple _ i.le b,?_⟩
  rw [← familyMap_restrict (reg (R C)) s le_top i.le]
  exact e

lemma generators (y : Y C) : ProperImmersion.KernelFamily (pull C) y := by
  have h (i) : HolomorphicOn (C.eqn i) (up C ⊤) :=
    (holomorphicIff (up C ⊤).isOpen).mpr
      ((powerDifferentiable (C.holo i)).mono (inside (X := TopCat.of (Cn m)) C.ambient ⊤))
  choose s hs using fun i => represented C (h i)
  have hy (x : C.domain) (i) : E C (incl C x) (st (R C) ⊤ (incl C x) trivial (s i)) =
      ambientGerm (C.eqn i) C.ambient.isOpen (C.holo i) (C.coord x) (C.inside x) :=
    hs i _ _
  refine ⟨⊤,trivial,C.count,s,?_,?_⟩
  · intro i
    apply extQ
    intro x hx
    change st A.ring (cut C ⊤) x.val ⟨x,hx,rfl⟩ (sectionAt C ⊤ (s i)) = st A.ring (cut C ⊤) x.val ⟨x,hx,rfl⟩ 0
    rw [point C ⊤ _ x hx,hy,map_zero]
    exact (C.kernel x _).mpr (Ideal.subset_span ⟨i,rfl⟩)
  intro U _ a ha z hz
  apply generateAt C s a z hz
  by_cases mem : z ∈ range (incl C)
  · obtain ⟨x,rfl⟩ := mem
    have eq := point C U a x hz
    change (sectionAt C U a : Scalars (Q C) U) = 0 at ha
    rw [ha] at eq
    have e : C.proj x (E C (incl C x) (st (R C) U _ hz a)) = 0 :=
      eq.symm.trans (map_zero (st A.ring (cut C U) x.val ⟨x,hz,rfl⟩))
    simp only [hy]
    exact (C.kernel x _).mp e
  · have ne : ∃ i, C.eqn i z.val ≠ 0 := by
      by_contra! he
      have hr : z.val ∈ range C.coord := C.image.symm ▸ ⟨z.property,he⟩
      obtain ⟨x,hx⟩ := hr
      exact mem ⟨x,Subtype.ext hx⟩
    obtain ⟨i,hi⟩ := ne
    let b := E C z (st (R C) ⊤ z trivial (s i))
    have hu : IsUnit b := by
      have hu : IsUnit (translateGerm z.val 0 b) := by
        apply (germUnit _).mpr
        rw [SpaceCharts.value_translate]
        unfold b
        rw [hs]
        exact hi
      simpa only [SpaceCharts.translate_cancel] using hu.map (translateGerm 0 z.val)
    let I := Ideal.span (range fun i => E C z (st (R C) ⊤ z trivial (s i)))
    have ht : I = ⊤ := Ideal.eq_top_of_isUnit_mem I (Ideal.subset_span ⟨i,rfl⟩) hu
    exact (show ∀ a, a ∈ I from by rw [ht]; exact fun _ => Submodule.mem_top) _

lemma lifted {n : ℕ} (U : Opens (Y C)) (hd : ChartQuotient.Disk (amb C) U)
    (s : Fin n → Scalars (Q C) U) (gen : generates (reg A.ring) (U := cut C U) s)
    (t : Scalars (Q C) U) :
    ∃ a : Fin n → Scalars (R C) U, ∑ i, reduce (pull C) U (a i) * s i = t := by
  have co : coherent (reg (R C)) :=
    BlockAB.unitCoherent (amb C).emb (amb C).O (amb C).chart
  obtain ⟨J,i,hj,hq⟩ := ProperImmersion.quotient (pull C) co (localSur C) (generators C)
  have cq := coherentQuotient i (pull C) co hj.1 hq
  let F := ClosedPush.changeRing (pull C) (reg (Q C))
  have cf : coherent F := ClosedPush.scalarCoherent i (pull C) hq hj.1 _ cq
  have g : generates F (U := U) s := by
    intro V h b y hy
    by_cases mem : y ∈ range (incl C)
    · obtain ⟨x,rfl⟩ := mem
      obtain ⟨W,k,hw,a,ha⟩ := gen (cut C V) (push ((Opens.map (incl C)).monotone h))
        b x.val ⟨x,hy,rfl⟩
      obtain ⟨D,l,rfl⟩ := shrink C k
      obtain ⟨T,p,ht,c,hc⟩ := reduceLifts (pull C) (localSur C)
        (show Vec (Q C) D n from a) (incl C x) (downCut C hw)
      refine ⟨T,p.trans l,ht,c,?_⟩
      have ha' : familyMap (reg (Q C)) s (l.trans h) a = restrict (reg (Q C)) l b := ha
      rw [ClosedPush.evalRed]
      have eq : ClosedPush.red (pull C) c = restrictTuple (Q C) p a := funext hc
      rw [eq,← familyMap_restrict (reg (Q C)) s (l.trans h) p,ha',rr]
      rfl
    · obtain ⟨D,l,hd,r⟩ := away C y hy mem
      exact ⟨D,l,hd,0,r _ _⟩
  obtain ⟨a,ha⟩ := ChartQuotient.lift (amb C) F cf U hd s g t
  refine ⟨a,?_⟩
  rw [ClosedPush.evalRed] at ha
  have e (j) : restrict (reg (Q C)) le_rfl (s j) = s j := rid _
  change (∑ i, reduce (pull C) U (a i) * (show Scalars (Q C) U from
    restrict (reg (Q C)) le_rfl (s i))) = t at ha
  simpa only [e] using ha

lemma transfer {n : ℕ} {D : Opens (Cn m)} (U : Opens (Y C)) (hu : up C U = D)
    (hd : ∃ a r, (D : Set (Cn m)) = polydisc a r)
    (W : Opens X) (hw : cut C U = W)
    (q : SectionTopology.Coeff D → Scalars A.ring W)
    (eq : ∀ f g (hg : HolomorphicOn g D), (∀ z : D, g z.val = (f : SectionTopology.Coeff D).val z) →
      ∀ x : C.domain, ∀ h : x.val ∈ W, ∃ k : C.coord x ∈ D,
        st A.ring W x.val h (q f) = C.proj x (ambientGerm g D.isOpen hg _ k))
    (s : Fin n → Scalars A.ring W) (gen : generates (reg A.ring) (U := W) s)
    (t : Scalars A.ring W) :
    ∃ a : Fin n → SectionTopology.Coeff D, ∑ i, q (a i) * s i = t := by
  subst W D
  obtain ⟨a,ha⟩ := lifted C U hd s gen t
  let b := fun i => expand (amb C) U (view (amb C) U (a i))
  have hb (i) : HolomorphicOn (b i) (up C U) := analytic _ _ _
  let c : Fin n → SectionTopology.Coeff (up C U) := fun i =>
    ⟨⟨fun z => b i z.val, (powerDifferentiable (hb i)).continuousOn.domRestrict⟩,
      b i,hb i,fun _ => rfl⟩
  have e (i) : q (c i) = reduce (pull C) U (a i) := by
    apply section_ext A.ring (cut C U)
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨_,w⟩ := eq (c i) (b i) (hb i) (fun _ => rfl) x ⟨x,h,rfl⟩
    exact w.trans ((congrArg (C.proj x)
      (Subtype.ext ((stalkView (amb C) (incl C x)).choose_spec U h (a i)).symm)).trans
      (point C U _ x h).symm)
  exact ⟨c,(Finset.sum_congr rfl fun i _ => congrArg (fun u => u * s i) (e i)).trans ha⟩

lemma liftPatch (P : SectionTopology.Patch A (reg A.ring)) :
    Function.Surjective P.lift := by
  let U : Opens (Y P.e) := ⟨Subtype.val ⁻¹' (P.D : Set _), P.D.isOpen.preimage continuous_subtype_val⟩
  have hu : up P.e U = P.D := by
    ext z
    exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨⟨z,P.inside h⟩,h,rfl⟩⟩
  have hw : cut P.e U = P.W := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact (P.cut y).mpr h
    · intro h
      exact ⟨⟨x,P.sub h⟩,(P.cut _).mp h,rfl⟩
  intro t
  exact transfer P.e U hu P.disk P.W hw P.q (fun f g hg ef x h =>
    ⟨(P.cut x).mp h,P.germs f g hg ef ⟨x.val,h⟩⟩) P.row P.gen t

lemma diskAt (A : ComplexSpace X) (x : X) :
    ∃ P : SectionTopology.Patch A (reg A.ring), x ∈ P.W := by
  obtain ⟨m,C,hx⟩ := A.cover x
  obtain ⟨U,hu,_,hd⟩ := smallDisk (amb C) (incl C ⟨x,hx⟩) ⊤ trivial
  let D := up C U
  let W := cut C U
  have eq (z : C.domain) : z.val ∈ W ↔ C.coord z ∈ D := by
    constructor
    · exact fun h => ⟨incl C z,downCut C h,rfl⟩
    · rintro ⟨w,hw,ew⟩
      obtain rfl : w = incl C z := Subtype.ext ew
      exact ⟨z,hw,rfl⟩
  choose f hf ef using fun u : SectionTopology.Coeff D => u.property
  let q := fun u => (existsSection C U (f u) (hf u)).choose
  refine ⟨⟨m,C,D,hd,inside (X := TopCat.of (Cn m)) _ _,W,sub C U,eq,q,?_,1,
    fun _ => (1 : Scalars A.ring W),?_⟩,show x ∈ W from ⟨⟨x,hx⟩,hu,rfl⟩⟩
  · intro u g hg eg y
    let z : C.domain := ⟨y.val,sub C U y.property⟩
    refine ((existsSection C U _ (hf u)).choose_spec z (downCut C y.property)).trans ?_
    apply congrArg (C.proj z)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds ((eq z).mp y.property)] with a ha
    exact (ef u ⟨a,ha⟩).trans (eg ⟨a,ha⟩).symm
  · intro V h t y hy
    refine ⟨V,le_rfl,hy,fun _ => t,?_⟩
    rw [rid]
    let a : Scalars A.ring V := t
    change (∑ _ : Fin 1, a * A.ring.obj.map (homOfLE h).op 1) = a
    simp

end FourVolumes.AN05.SteinEmbedding.Lifting

end

noncomputable section
open Topology TopologicalSpace Set Filter TopCat.Presheaf CategoryTheory
namespace FourVolumes.AN05.SteinEmbedding.Local
open SectionTopology Operations
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {X : TopCat.{0}} {A : ComplexSpace X} {m : ℕ}

def extD (D : Opens (Cn m)) (u : C(↥D,ℂ)) : Cn m → ℂ :=
  Function.extend Subtype.val u (fun _ => 0)

lemma evD (D : Opens (Cn m)) (u : C(↥D,ℂ)) (x : D) : extD D u x.val = u x :=
  Subtype.val_injective.extend_apply _ _ x

lemma localEq {D : Opens (Cn m)} {u : C(↥D,ℂ)} {g : Cn m → ℂ}
    (h : ∀ z : D, g z.val = u z) {z : Cn m} (hz : z ∈ D) :
    extD D u =ᶠ[𝓝 z] g :=
  (D.isOpen.eventually_mem hz).mono fun y hy => (evD D u ⟨y,hy⟩).trans (h _).symm

def hol (D : Opens (Cn m)) : Submodule ℂ C(↥D,ℂ) where
  carrier := {u | HolomorphicOn (extD D u) D}
  zero_mem' := (holomorphicIff D.isOpen).mpr <| by
    intro x hx
    exact ((differentiableAt_const (𝕜 := ℂ) (c := (0 : ℂ))).congr_of_eventuallyEq
      (localEq (fun _ => rfl) hx)).differentiableWithinAt
  add_mem' := by
    intro u v hu hv
    apply (holomorphicIff D.isOpen).mpr
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply (((powerDifferentiable hu).add (powerDifferentiable hv)).differentiableAt
      (D.isOpen.mem_nhds hx)).congr_of_eventuallyEq
    exact localEq (fun z => by simp [evD]) hx
  smul_mem' := by
    intro c u hu
    apply (holomorphicIff D.isOpen).mpr
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply (((powerDifferentiable hu).const_smul c).differentiableAt
      (D.isOpen.mem_nhds hx)).congr_of_eventuallyEq
    exact localEq (fun z => by simp [evD]) hx

instance holComplete (D : Opens (Cn m)) : CompleteSpace (hol D) := by
  suffices IsClosed (hol D : Set C(↥D,ℂ)) from this.isComplete.completeSpace_coe
  apply isClosed_of_closure_subset
  intro u hu
  let I := ↥(hol D)
  let p := comap (fun i : I => i.val) (𝓝 u)
  have : p.NeBot := mem_closure_iff_comap_neBot.mp hu
  have t : Tendsto (fun i : I => i.val) p (𝓝 u) := tendsto_comap
  apply (holomorphicLimit (F := fun i : I => extD D i.val) (p := p)
    (f := extD D u) D.isOpen (fun i => i.property) ?_).1
  intro K hk
  simp only [evD]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t K hk

abbrev Disk (A : ComplexSpace X) := Patch A (reg A.ring)
abbrev H (P : Disk A) := ↥(hol P.D)
def coeff {P : Disk A} (u : H P) : Coeff P.D :=
  ⟨u.val,extD P.D u.val,u.property,evD _ _⟩

def project (P : Disk A) (u : H P) : Scalars A.ring P.W := P.q (coeff (P := P) u)

lemma projected (P : Disk A) (u : H P) (x : P.W) :
    germ A.ring.obj P.W x.val x.property (project P u) =
    P.e.proj ⟨x.val,P.sub x.property⟩ (ambientGerm _ P.D.isOpen
      (show HolomorphicOn (extD P.D u.val) P.D from u.property) _
      ((P.cut ⟨x.val,P.sub x.property⟩).mp x.property)) :=
  P.germs _ _ u.property (evD _ _) x

lemma uniform {ι : Type} {l : Filter ι} {D : Opens (Cn m)}
    {a : ι → C(↥D,ℂ)} {b : C(↥D,ℂ)} (h : Tendsto a l (𝓝 b))
    {n : ℕ} {K : Set (Cn n)} (hk : IsCompact K)
    (f : Cn n → Cn m) (cf : ContinuousOn f K) (hf : MapsTo f K D) :
    TendstoUniformlyOn (fun i => extD D (a i) ∘ f) (extD D b ∘ f) l K := by
  let g : K → D := fun z => ⟨f z.val,hf z.property⟩
  have cg : Continuous g := cf.domRestrict.subtype_mk _
  let := isCompact_iff_compactSpace.mp hk
  have t := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _
    (isCompact_range cg)
  rw [Metric.tendstoUniformlyOn_iff] at t ⊢
  intro ε he
  filter_upwards [t ε he] with i hi z hz
  exact (show dist (extD D b (g ⟨z,hz⟩).val) (extD D (a i) (g ⟨z,hz⟩).val) < ε from by
    rw [evD,evD]; exact hi _ (mem_range_self (⟨z,hz⟩ : K)))

abbrev pt (P : Disk A) (x : P.W) : P.e.domain := ⟨x.val,P.sub x.property⟩
abbrev out (P : Disk A) (x : P.W) (u : H P) :=
  germ A.ring.obj P.W x.val x.property (project P u)

lemma closedPair (coord : ChartQuotient.coordinateType) (P Q : Disk A)
    (x : X) (h : x ∈ P.W) (k : x ∈ Q.W) :
    IsClosed {z : H P × H Q | out P ⟨x,h⟩ z.1 = out Q ⟨x,k⟩ z.2} := by
  let y := pt P ⟨x,h⟩
  let a := P.e.coord y
  have ha : a ∈ P.D := (P.cut y).mp h
  obtain ⟨V,f,hv,_,holf,_,matchF⟩ := coord A P.e Q.e y (Q.sub k)
  obtain ⟨_,eq,proj⟩ := matchF y hv
  have hf : f a ∈ Q.D := eq ▸ (Q.cut (pt Q ⟨x,k⟩)).mp k
  have df := (holomorphicMapIff holf.1).mp holf
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (P.D.isOpen.mem_nhds ha) (inter_mem (holf.1.mem_nhds hv)
      ((df.continuousOn.continuousAt (holf.1.mem_nhds hv)).preimage_mem_nhds
        (Q.D.isOpen.mem_nhds hf))))
  let U := Metric.ball a r
  have hu : a ∈ U := Metric.mem_ball_self hr
  let g := fun z : H P × H Q => extD P.D z.1.val - extD Q.D z.2.val ∘ f
  have hg (z) : HolomorphicOn (g z) U := by
    have l := Metric.ball_subset_closedBall.trans s
    apply (holomorphicIff Metric.isOpen_ball).mpr
    exact ((powerDifferentiable z.1.property).mono (fun _ hz => (l hz).1)).sub
      ((powerDifferentiable z.2.property).comp (df.mono (fun _ hz => (l hz).2.1))
        (fun _ hz => (l hz).2.2))
  let M := Submodule.comap
    (LinearMap.proj (0 : Fin 1) : (Fin 1 → germRing a) →ₗ[germRing a] germRing a) (RingHom.ker (P.e.proj y))
  have test (z : H P × H Q) : out P ⟨x,h⟩ z.1 = out Q ⟨x,k⟩ z.2 ↔
      ∃ b ∈ M, ∀ i, (g z : Germ (𝓝 a) ℂ) = (b i).val := by
    unfold out
    rw [projected,projected]
    obtain ⟨b,hb,eb⟩ := proj (extD Q.D z.2.val) (ambientGerm _ Q.D.isOpen z.2.property _
      ((Q.cut (pt Q ⟨x,k⟩)).mp k)) rfl
    let c := ambientGerm _ P.D.isOpen z.1.property a ha
    rw [← eb,← sub_eq_zero,← map_sub]
    have E : (g z : Germ (𝓝 a) ℂ) = (c - b).val := by
      change _ = c.val - b.val
      rw [hb]; rfl
    constructor
    · intro t
      exact ⟨fun _ => c - b,t,fun _ => E⟩
    · rintro ⟨u,m,e⟩
      have w : c - b = u 0 := Subtype.ext (E.symm.trans (e 0))
      change P.e.proj y (c - b) = 0
      rw [w]; exact m
  apply isClosed_of_closure_subset
  intro z hz
  let I := {w : H P × H Q | out P ⟨x,h⟩ w.1 = out Q ⟨x,k⟩ w.2}
  let l := comap (fun w : I => w.val) (𝓝 z)
  have : l.NeBot := mem_closure_iff_comap_neBot.mp hz
  have t : Tendsto (fun w : I => w.val) l (𝓝 z) := tendsto_comap
  have u := uniform (D := P.D) (((continuous_subtype_val.comp continuous_fst).tendsto z).comp t) (isCompact_closedBall a r) id
    continuousOn_id (fun _ hx => (s hx).1)
  have v := uniform (D := Q.D) (((continuous_subtype_val.comp continuous_snd).tendsto z).comp t) (isCompact_closedBall a r) f
    (df.continuousOn.mono (fun _ hx => (s hx).2.1)) (fun _ hx => (s hx).2.2)
  exact (test z).mpr (closedGerms (p := l) M (fun w : I => fun _ => g w.val) (fun _ => g z)
    Metric.isOpen_ball hu (fun w _ => hg w.val) (fun w => (test _).mp w.property)
    (fun _ => ((u.sub v).mono Metric.ball_subset_closedBall))).2

lemma projAdd (P : Disk A) (u v : H P) : project P (u + v) = project P u + project P v := by
  apply section_ext A.ring
  intro x h
  rw [map_add]
  change out P ⟨x,h⟩ _ = out P ⟨x,h⟩ _ + out P ⟨x,h⟩ _
  unfold out
  rw [projected,projected,projected,← map_add]
  congr 1
  apply Subtype.ext
  exact Germ.coe_eq.mpr (localEq (g := extD P.D u.val + extD P.D v.val)
    (fun z => by simp [evD]) ((P.cut (pt P ⟨x,h⟩)).mp h))

lemma projSmul (P : Disk A) (c : ℂ) (u : H P) :
    project P (c • u) = A.scalar P.W c * project P u := by
  apply section_ext A.ring
  intro x h
  rw [map_mul]
  change out P ⟨x,h⟩ _ = _ * out P ⟨x,h⟩ _
  unfold out
  rw [projected,projected,← Minimal.scalar_eq A x P.W h c,
    ← Minimal.const_proj P.e (pt P ⟨x,h⟩) c (Minimal.con _ c) rfl,← map_mul]
  congr 1
  apply Subtype.ext
  exact Germ.coe_eq.mpr (localEq (g := fun z => c * extD P.D u.val z)
    (fun z => by simp [evD]) ((P.cut (pt P ⟨x,h⟩)).mp h))

lemma projZero (P : Disk A) : project P 0 = 0 := by
  simpa using projSmul P 0 (0 : H P)


variable {ι : Type} (R : ι → Disk A)

def matchSpace : Submodule ℂ (∀ i, H (R i)) where
  carrier := {u | ∀ i j x (h : x ∈ (R i).W) (k : x ∈ (R j).W),
    out (R i) ⟨x,h⟩ (u i) = out (R j) ⟨x,k⟩ (u j)}
  zero_mem' := by
    intro i j x h k
    simp [out,projZero]
  add_mem' := by
    intro u v hu hv i j x h k
    simp only [Pi.add_apply,out,projAdd,map_add]
    exact congrArg₂ (· + ·) (hu i j x h k) (hv i j x h k)
  smul_mem' := by
    intro c u hu i j x h k
    simp only [Pi.smul_apply,out,projSmul,map_mul]
    rw [← Minimal.scalar_eq A x (R i).W h c,← Minimal.scalar_eq A x (R j).W k c]
    exact congrArg _ (hu i j x h k)

lemma closedSpace (coord : ChartQuotient.coordinateType) :
    IsClosed (matchSpace R : Set (∀ i, H (R i))) := by
  simp only [matchSpace,Submodule.coe_set_mk,AddSubmonoid.coe_set_mk,AddSubsemigroup.coe_set_mk]
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun h => isClosed_iInter fun k =>
      (closedPair coord (R i) (R j) x h k).preimage (f := fun u : ∀ i, H (R i) => (u i,u j))
        ((continuous_apply i).prodMk (continuous_apply j))

def cover : Prop := ∀ x : X, ∃ i, x ∈ (R i).W

lemma glueExists (cov : cover R) (u : matchSpace R) :
    ∃ s : GlobalHolomorphic A, ∀ i, rs A.ring le_top s = project (R i) (u.val i) := by
  let W := fun i => (R i).W
  let t := fun i => project (R i) (u.val i)
  have hc : IsCompatible A.ring.obj W t := by
    intro i j
    apply section_ext A.ring
    intro x hx
    rw [germ_res_apply,germ_res_apply]
    exact u.property i j x hx.1 hx.2
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring W ⊤
    (fun _ => homOfLE le_top) (fun x _ => Opens.mem_iSup.mpr (cov x)) t hc
  exact ⟨s,hs⟩

def glueAll (cov : cover R) (u : matchSpace R) := (glueExists R cov u).choose

lemma testGlue (cov : cover R) (u : matchSpace R) (i : ι) (x : X) (h : x ∈ (R i).W) :
    globalGerm A (glueAll R cov u) x = out (R i) ⟨x,h⟩ (u.val i) := by
  unfold out
  rw [← (glueExists R cov u).choose_spec i]
  unfold rs
  rw [germ_res_apply]
  rfl

lemma glueEq (cov : cover R) (u : matchSpace R) (s : GlobalHolomorphic A) :
    glueAll R cov u = s ↔ ∀ i, project (R i) (u.val i) = rs A.ring le_top s := by
  constructor
  · rintro rfl i
    exact ((glueExists R cov u).choose_spec i).symm
  intro eq
  apply section_ext A.ring
  intro x _
  obtain ⟨i,h⟩ := cov x
  change globalGerm A _ x = _
  rw [testGlue R cov u i x h]
  unfold out
  rw [eq]
  unfold rs
  rw [germ_res_apply]

def graph (P : Disk A) : Submodule ℂ (matchSpace R × H P) where
  carrier := {z | ∀ i x (h : x ∈ (R i).W) (k : x ∈ P.W),
    out (R i) ⟨x,h⟩ (z.1.val i) = out P ⟨x,k⟩ z.2}
  zero_mem' := by
    intro i x h k
    change out (R i) ⟨x,h⟩ 0 = out P ⟨x,k⟩ 0
    simp [out,projZero]
  add_mem' := by
    intro u v hu hv i x h k
    change out (R i) ⟨x,h⟩ (u.1.val i + v.1.val i) = out P ⟨x,k⟩ (u.2 + v.2)
    simp only [out,projAdd,map_add]
    exact congrArg₂ (· + ·) (hu i x h k) (hv i x h k)
  smul_mem' := by
    intro c u hu i x h k
    change out (R i) ⟨x,h⟩ (c • u.1.val i) = out P ⟨x,k⟩ (c • u.2)
    simp only [out,projSmul,map_mul]
    rw [← Minimal.scalar_eq A x (R i).W h c,← Minimal.scalar_eq A x P.W k c]
    exact congrArg _ (hu i x h k)

lemma closedGraph (coord : ChartQuotient.coordinateType) (P : Disk A) :
    IsClosed (graph R P : Set (matchSpace R × H P)) := by
  change IsClosed {z : matchSpace R × H P | ∀ i x (h : x ∈ (R i).W) (k : x ∈ P.W),
    out (R i) ⟨x,h⟩ (z.1.val i) = out P ⟨x,k⟩ z.2}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun h =>
    isClosed_iInter fun k => (closedPair coord (R i) P x h k).preimage (f := fun z : matchSpace R × H P => (z.1.val i,z.2))
      (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

lemma graphEq (cov : cover R) (P : Disk A) (u : matchSpace R) (v : H P) :
    (u,v) ∈ graph R P ↔ rs A.ring le_top (glueAll R cov u) = project P v := by
  constructor
  · intro e
    apply section_ext A.ring
    intro x hx
    obtain ⟨i,h⟩ := cov x
    unfold rs
    rw [germ_res_apply]
    exact (testGlue R cov u i x h).trans (e i x h hx)
  intro e i x h k
  change out (R i) ⟨x,h⟩ (u.val i) = out P ⟨x,k⟩ v
  rw [← testGlue R cov u i x h]
  unfold out
  rw [← e]
  unfold rs
  rw [germ_res_apply]
  rfl
variable [Countable ι]

lemma fs (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [MetrizableSpace E] [CompleteSpace E] :
    ExpandedFA.P1.FSpace ℂ E := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  unfold ExpandedFA.P1.TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

omit [Countable ι] in
lemma openFirst {E F : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [MetrizableSpace E] [CompleteSpace E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul ℂ F] [MetrizableSpace F] [CompleteSpace F]
    (S : Submodule ℂ E) (T : Submodule ℂ (S × F)) (hs : IsClosed (S : Set E))
    (ht : IsClosed (T : Set (S × F))) (sur : ∀ u : S, ∃ v, (u,v) ∈ T) :
    IsOpenMap (fun z : T => z.val.1) := by
  let : CompleteSpace S := hs.isComplete.completeSpace_coe
  let : CompleteSpace T := ht.isComplete.completeSpace_coe
  let : IsUniformAddGroup S := inferInstanceAs (IsUniformAddGroup S.toAddSubgroup)
  let : IsUniformAddGroup T := inferInstanceAs (IsUniformAddGroup T.toAddSubgroup)
  let : MetrizableSpace S := inferInstanceAs (MetrizableSpace (S : Set E))
  let : MetrizableSpace T := inferInstanceAs (MetrizableSpace (T : Set (S × F)))
  let L := (LinearMap.fst ℂ S F).comp T.subtype
  refine ExpandedFA.P1.FspaceOpenMapping.open_mapping ℂ T S (fs _) (fs _) L
    (continuous_fst.comp continuous_subtype_val) ?_
  intro u
  obtain ⟨v,h⟩ := sur u
  exact ⟨⟨(u,v),h⟩,rfl⟩

local instance diskCompact (D : Opens (Cn m)) : LocallyCompactSpace D :=
  D.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace

local instance diskUni (D : Opens (Cn m)) : IsUniformAddGroup C(↥D,ℂ) := by
  constructor
  apply ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous_iff.mpr
  have t := (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := ↥D) (β := ℂ)).uniformContinuous
  exact (t.comp uniformContinuous_fst).sub (t.comp uniformContinuous_snd)

local instance holUniform (D : Opens (Cn m)) : IsUniformAddGroup (hol D) :=
  inferInstanceAs (IsUniformAddGroup (hol D).toAddSubgroup)
local instance holMet (D : Opens (Cn m)) : MetrizableSpace (hol D) :=
  inferInstanceAs (MetrizableSpace (hol D : Set C(↥D,ℂ)))

local instance holAdd (D : Opens (Cn m)) : ContinuousAdd (hol D) :=
  inferInstanceAs (ContinuousAdd (hol D).toAddSubgroup)

lemma holCM (D : Opens (Cn m)) : IsCompletelyMetrizableSpace (hol D) := by
  let : (uniformity (hol D)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

def row (P : Disk A) (i : Fin P.rank) : Scalars A.ring P.W := P.row i

lemma openGraph (coord : ChartQuotient.coordinateType) (P : Disk A)
    (cov : cover R) (sur : Function.Surjective (project P)) :
    IsOpenMap (fun u : graph R P => u.val.1) := by
  let : ∀ i, MetrizableSpace (H (R i)) := fun i => holMet (R i).D
  let : MetrizableSpace (H P) := holMet P.D
  let : ∀ i, IsCompletelyMetrizableSpace (H (R i)) := fun i => holCM (R i).D
  refine openFirst (E := ∀ i, H (R i)) (F := H P) (matchSpace R) (graph R P)
    (closedSpace R coord) (closedGraph R coord P) ?_
  intro u
  obtain ⟨v,hv⟩ := sur (rs A.ring le_top (glueAll R cov u))
  exact ⟨v,(graphEq R cov P u v).mpr hv.symm⟩

omit [Countable ι] in
lemma surGlue (cov : cover R) (sur : ∀ P : Disk A, Function.Surjective (project P)) :
    Function.Surjective (glueAll R cov) := by
  intro s
  choose u hu using fun i => sur (R i) (rs A.ring le_top s)
  have mem : u ∈ matchSpace R := by
    intro i j x h k
    unfold out
    simp only [hu,rs,germ_res_apply]
  exact ⟨⟨u,mem⟩,(glueEq R cov _ s).mpr hu⟩

lemma contGlue (coord : ChartQuotient.coordinateType) (cov : cover R)
    (sur : ∀ P : Disk A, Function.Surjective (project P))
    (cont : ∀ P : Disk A, @Continuous _ _ _ P.space (project P)) :
    let := Directions.globalTopology A
    Continuous (glueAll R cov) := by
  apply continuous_iInf_rng.mpr
  intro U
  apply continuous_induced_rng.mpr
  let P := U.val
  let p := fun z : graph R P => z.val.1
  have op : IsOpenQuotientMap p := by
    refine ⟨?_,continuous_fst.comp continuous_subtype_val,openGraph R coord P cov (sur P)⟩
    intro u
    obtain ⟨v,hv⟩ := sur P (rs A.ring le_top (glueAll R cov u))
    exact ⟨⟨(u,v),(graphEq R cov P u v).mpr hv.symm⟩,rfl⟩
  let : TopologicalSpace (Sections (SheafOfModules.unit A.ring) U.val.W) := U.val.space
  apply op.continuous_comp_iff.mp
  let := P.space
  have eq : (restrict (reg A.ring) U.property ∘ glueAll R cov) ∘ p =
      project P ∘ Prod.snd ∘ Subtype.val := funext fun z =>
    (graphEq R cov P _ _).mp z.property
  erw [eq]
  exact (cont P).comp (continuous_snd.comp continuous_subtype_val)

omit [Countable ι] in
lemma openGlue (cov : cover R)
    (sur : ∀ P : Disk A, Function.Surjective (project P))
    (op : ∀ P : Disk A, @IsOpenMap _ _ _ P.space (project P)) :
    let := Directions.globalTopology A
    IsOpenMap (glueAll R cov) := by
  let := Directions.globalTopology A
  let Y := fun i => Scalars A.ring (R i).W
  let t : ∀ i, TopologicalSpace (Y i) := fun i => (R i).space
  let p : GlobalHolomorphic A → ∀ i, Y i := fun s i => rs A.ring le_top s
  have cp : Continuous p := by
    apply continuous_pi
    intro i
    apply continuous_iInf_dom (i := (⟨R i,le_top⟩ : On A (reg A.ring) ⊤))
    exact continuous_induced_dom
  dsimp only
  intro S hS
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hS
  let f : (∀ i, H (R i)) → ∀ i, Y i := Pi.map fun i => project (R i)
  have h : ∀ s u, f u = p s → u ∈ matchSpace R := by
    intro s u eq i j x a b
    have e (i) : project (R i) (u i) = rs A.ring le_top s := congrFun eq i
    unfold out
    simp only [e,rs,germ_res_apply]
  have eq : glueAll R cov '' (Subtype.val ⁻¹' V) = p ⁻¹' (f '' V) := by
    ext s
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.val,hu,funext ((glueEq R cov u _).mp rfl)⟩
    · rintro ⟨u,hu,e⟩
      exact ⟨⟨u,h s u e⟩,hu,(glueEq R cov _ s).mpr (congrFun e)⟩
  rw [eq]
  exact (IsOpenMap.piMap (fun i => op (R i)) (Eventually.of_forall fun i =>
    sur (R i)) V hv).preimage cp


def toH (D : Opens (Cn m)) (u : Coeff D) : hol D :=
  ⟨u.val,by
    obtain ⟨g,hg,eg⟩ := u.property
    apply (holomorphicIff D.isOpen).mpr
    intro x hx
    exact (((powerDifferentiable hg).differentiableAt (D.isOpen.mem_nhds hx)).congr_of_eventuallyEq
      (localEq eg hx)).differentiableWithinAt⟩

def prodH (D : Opens (Cn m)) (u v : hol D) : hol D :=
  ⟨u.val * v.val,by
    apply (holomorphicIff D.isOpen).mpr
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply (((powerDifferentiable u.property).mul (powerDifferentiable v.property)).differentiableAt
      (D.isOpen.mem_nhds hx)).congr_of_eventuallyEq
    exact localEq (fun z => by simp [evD]) hx⟩

lemma projMul (P : Disk A) (u v : H P) :
    project P (prodH P.D u v) = project P u * project P v := by
  apply section_ext A.ring
  intro x h
  rw [map_mul]
  change out P ⟨x,h⟩ _ = out P ⟨x,h⟩ _ * out P ⟨x,h⟩ _
  unfold out
  rw [projected,projected,projected,← map_mul]
  congr 1
  apply Subtype.ext
  exact Germ.coe_eq.mpr (localEq (g := extD P.D u.val * extD P.D v.val)
    (fun z => by simp [evD,prodH]) ((P.cut (pt P ⟨x,h⟩)).mp h))

lemma contProject (P : Disk A) (sur : Function.Surjective P.lift) :
    @Continuous _ _ _ P.space (project P) := by
  let := P.space
  obtain ⟨a,ha⟩ := sur (1 : Scalars A.ring P.W)
  let f := fun u : H P => fun i => coeff (P := P) (prodH P.D u (toH P.D (a i)))
  have cf : Continuous f := continuous_pi fun _ =>
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  have eq : project P = P.lift ∘ f := by
    funext u
    change _ = ∑ i, project P (prodH P.D u (toH P.D (a i))) * (row P i)
    simp only [projMul,mul_assoc,← Finset.mul_sum]
    have H : (∑ i, project P (toH P.D (a i)) * row P i) = 1 := ha
    rw [H,mul_one]
  rw [eq]
  exact continuous_coinduced_rng.comp cf

lemma saturation {E G : Type} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [AddCommGroup G] (p : E →+ G) {U : Set E} (hu : IsOpen U) :
    IsOpen (p ⁻¹' (p '' U)) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y,hy,h⟩
  have t := (continuousAt_id.add (show ContinuousAt (fun _ : E => y - x) x from continuousAt_const)).preimage_mem_nhds
    (hu.mem_nhds (show x + (y - x) ∈ U by rwa [add_comm,sub_add_cancel]))
  apply mem_of_superset t
  intro z hz
  exact ⟨z + (y-x),hz,by erw [map_add,map_sub,h,sub_self,add_zero]⟩

lemma openProject (P : Disk A) (sur : Function.Surjective (project P)) :
    @IsOpenMap _ _ _ P.space (project P) := by
  choose r hr using fun i => sur (row P i)
  let f := fun a : Fin P.rank → Coeff P.D => ∑ i, prodH P.D (toH P.D (a i)) (r i)
  have cf : Continuous f := continuous_finsetSum _ fun i _ =>
    (((show Continuous (fun a : Fin P.rank → Coeff P.D => (a i).val) from continuous_subtype_val.comp (continuous_apply i))).mul continuous_const).subtype_mk _
  let p : H P →+ Scalars A.ring P.W := ⟨⟨project P,projZero P⟩,projAdd P⟩
  have eq : P.lift = p ∘ f := by
    funext a
    change _ = p (∑ i, prodH P.D (toH P.D (a i)) (r i))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (show P.q (a i) * (row P i) = project P (prodH P.D (toH P.D (a i)) (r i)) by
      rw [projMul,hr]; rfl)
  intro U hu
  change IsOpen (P.lift ⁻¹' (p '' U))
  erw [eq,preimage_comp]
  apply IsOpen.preimage cf
  exact saturation p hu

def single (P : Disk A) : Disk A :=
  { P with
    rank := 1
    row := fun _ => (1 : Scalars A.ring P.W)
    gen := by
      intro V h t x hx
      refine ⟨V,le_rfl,hx,fun _ => t,?_⟩
      rw [rid]
      let a : Scalars A.ring V := t
      change (∑ _ : Fin 1, a * A.ring.obj.map (homOfLE h).op 1) = a
      simp }

lemma onto (lift : ∀ P : Disk A, Function.Surjective P.lift) (P : Disk A) :
    Function.Surjective (project P) := by
  intro s
  obtain ⟨a,ha⟩ := lift (single P) s
  change Fin 1 → Coeff P.D at a
  refine ⟨toH P.D (a 0),?_⟩
  change (∑ i : Fin 1, P.q (a i) * 1) = s at ha
  simp at ha
  exact ha

lemma diskBaire (coord : ChartQuotient.coordinateType) (cov : cover R)
    (lift : ∀ P : Disk A, Function.Surjective P.lift) (q : ℕ) :
    let := Directions.globalTopology A
    BaireSpace (Fin q → GlobalHolomorphic A) := by
  let := Directions.globalTopology A
  let : ∀ i, MetrizableSpace (H (R i)) := fun i => holMet (R i).D
  let : ∀ i, IsCompletelyMetrizableSpace (H (R i)) := fun i => holCM (R i).D
  let : IsCompletelyMetrizableSpace (matchSpace R) :=
    (closedSpace R coord).isCompletelyMetrizableSpace
  have op : IsOpenQuotientMap (glueAll R cov) :=
    ⟨surGlue R cov (onto lift),contGlue R coord cov (onto lift) (fun P => contProject P (lift P)),
      openGlue R cov (onto lift) (fun P => openProject P (onto lift P))⟩
  exact (IsOpenQuotientMap.piMap (fun _ : Fin q => op)).baireSpace

end FourVolumes.AN05.SteinEmbedding.Local
end

noncomputable section
open Topology TopologicalSpace Set Filter TopCat.Presheaf CategoryTheory
namespace FourVolumes.AN05.SteinEmbedding
open FourVolumes.AN05.Minimal
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {X : TopCat.{0}} {A : ComplexSpace X} {n m e q : ℕ}

/-- Rank pieces in a zero-dimensional chart are singletons or empty. On a path component in that chart each global function has countable connected image. -/
lemma discrete (st : IsStein A) (dim : DimensionLE A 0) : DiscreteTopology X := by
  let := complexSpaceLocallyPathConnected A
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨m,C,hx⟩ := A.cover x
  have an : IsAnalyticSubset C.ambient (range C.coord) := by
    rw [C.image]
    exact ⟨C.ambient.isOpen,fun _ h => h.1,fun _ hy =>
      ⟨_,C.ambient.isOpen,hy,Subset.rfl,C.count,C.eqn,C.holo,fun _ hz =>
        ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩⟩⟩
  let R : RankTests m := ⟨0,fun _ => 0,fun _ => 0,0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  obtain ⟨S,hs,eq,hp⟩ := rankPieces R an ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have ct : (range C.coord).Countable := by
    rw [← eq]
    apply hs.sUnion
    intro P h
    obtain ⟨_,d,V,g,W,p,hg,rfl,_,_,inv,_⟩ := hp P h
    rcases V.eq_empty_or_nonempty with rfl|hv
    · simp
    have hd := Ratios.chart_dim C dim hg hv inv.injOn
      (fun z hz => eq ▸ mem_sUnion_of_mem (mem_image_of_mem g hz) h)
    obtain rfl := Nat.eq_zero_of_le_zero hd
    exact (Set.to_countable V).image g
  have cd : (C.domain : Set X).Countable :=
    Set.countable_coe_iff.mp (by
      let : Countable (range C.coord) := ct
      exact (show Function.Injective (Set.rangeFactorization C.coord) from
        fun _ _ h => C.embedding.injective (congrArg Subtype.val h)).countable)
  let T := pathComponentIn (C.domain : Set X) x
  have ht : T ∈ 𝓝 x := pathComponentIn_mem_nhds (C.domain.isOpen.mem_nhds hx)
  rw [isOpen_iff_mem_nhds]
  rintro y (rfl : y = x)
  apply mem_of_superset ht
  intro z hz
  by_contra ne
  obtain ⟨s,ds⟩ := st.2.2.2.1 z _ ne
  have hc := (cd.mono (show T ⊆ C.domain from pathComponentIn_subset)).image (globalValue A s)
  exact ds (hc.isTotallyDisconnected _ Subset.rfl
    ((isPathConnected_pathComponentIn hx).isConnected.isPreconnected.image _ (Polyhedron.cont s).continuousOn)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ (mem_of_mem_nhds ht)))

lemma glue [DiscreteTopology X] (t : ∀ x : X, St A x) :
    ∃ s : GlobalHolomorphic A, ∀ x, globalGerm A s x = t x := by
  let D : X → Opens X := fun x => ⟨{x},isOpen_discrete _⟩
  choose W hw m s hs using fun x => exists_le_germ_eq A.ring.obj (t x) (show x ∈ D x from rfl)
  have hc : IsCompatible A.ring.obj W s := by
    intro i j
    by_cases h : i = j
    · subst j; rfl
    apply TopCat.Presheaf.section_ext A.ring
    intro z hz
    exact (h ((show z = i from hw i hz.1).symm.trans (hw j hz.2))).elim
  have cov : iSup W = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,m x⟩
  obtain ⟨a,ha,_⟩ := TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring W ⊤ (fun i => homOfLE le_top) cov.ge s hc
  refine ⟨a,fun x => ?_⟩
  rw [← hs x,← ha x,germ_res_apply]
  rfl


lemma pad {x : X} {d : ℕ} {s : Fin d → St A x} (hs : Spans A x s)
    (h : d ≤ m) : ∃ r : Fin m → St A x, Spans A x r := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨s,hs⟩
  | succ k _ ih =>
    obtain ⟨r,hr⟩ := ih
    let := A.localRing x
    refine ⟨Fin.snoc r 0,?_,fun t ht => ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simpa using hr.1 j
    obtain ⟨c,hc⟩ := hr.2 t ht
    refine ⟨Fin.snoc c 0,?_⟩
    rw [Fin.sum_univ_castSucc]
    simpa using hc

lemma translated (b : X → Cn m) (bound : EmbeddingDimensionLE A m)
    [DiscreteTopology X] :
    ∃ F : Fin m → GlobalHolomorphic A, tupleValue A F = b ∧
      ∀ x : X, Spans A x (fun i => globalGerm A (F i) x - scalar A x (b x i)) := by
  choose r hr using fun x => show ∃ r : Fin m → St A x, Spans A x r from by
    obtain ⟨d,h,hd⟩ := bound x
    obtain ⟨s,hs⟩ := hd.1
    exact pad hs h
  choose F hF using fun i => glue (A := A) (fun x => r x i + scalar A x (b x i))
  refine ⟨F,?_,fun x => by simp only [hF,add_sub_cancel_right]; exact hr x⟩
  funext x i
  obtain ⟨v,hv,hc,hu⟩ := Polyhedron.residue A x
  change globalValue A (F i) x = _
  rw [hv,hF,map_add,(hu _).mpr ((hr x).1 i),zero_add]
  exact hc _

lemma zero (st : IsStein A) (hd : DimensionLE A 0) (bound : EmbeddingDimensionLE A e)
    (pos : 1 ≤ m) (le : e ≤ m) : HasSteinEmbedding A m := by
  let := st.1
  let := discrete st hd
  let : Countable X := countable_of_Lindelof_of_discrete
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat X
  let i : Fin m := ⟨0,by omega⟩
  let b := fun x : X => fun k : Fin m => if k = i then ((j x : ℝ) : ℂ) else 0
  have emb : IsClosedEmbedding b := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one
    intro x y h
    refine le_trans ?_ (dist_le_pi_dist (b x) (b y) i)
    simpa only [b,ite_true,Complex.isometry_ofReal.dist_eq] using
      (show 1 ≤ dist (j x : ℝ) (j y : ℝ) from Nat.pairwise_one_le_dist (hj.ne h))
  obtain ⟨F,hF,sp⟩ := translated (A := A) b (fun x => by
    obtain ⟨d,h,hd⟩ := bound x
    exact ⟨d,h.trans le,hd⟩)
  refine ⟨F,?_,?_,?_⟩ <;> rw [hF]
  · exact emb.isProperMap
  · exact emb
  · intro x
    exact Minimal.tuple A x _ (b x) (sp x)

open Directions
lemma tupleBaire (st : IsStein A) :
    let := globalTopology A
    BaireSpace (Fin q → GlobalHolomorphic A) := by
  let := st.1
  choose P h using Lifting.diskAt A
  obtain ⟨S,hS,hs⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => ((P x).W : Set X)) (fun x => (P x).W.isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,h x⟩)
  let : Countable S := hS
  let R := fun x : S => P x.val
  have cov : Local.cover R := by
    intro x
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  exact Local.diskBaire R ChartQuotient.coordinates cov Lifting.liftPatch q

lemma chooseTuple (proper : FourVolumes.AN05.Expected.properTuple)
    (pairs : FourVolumes.AN05.Expected.pairSeparation)
    (dirs : FourVolumes.AN05.Expected.directionSeparation)
    (st : IsStein A) (hn : 1 ≤ n) (hd : DimensionLE A n) (hb : cotangentBound A e)
    (hq : n + 1 ≤ q) (he : e ≤ q)
    (baire : letI := globalTopology A; BaireSpace (Fin q → GlobalHolomorphic A)) :
    ∃ T : Fin (n+1+q) → GlobalHolomorphic A,
      IsProperMap (tupleValue A T) ∧ IsClosedEmbedding (tupleValue A T) ∧
      ∀ m (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
        (v : Cn m), v ∈ tangent A C x → killed A C x T v → v = 0 := by
  obtain ⟨F,h,df,pr⟩ := proper A st hn hd
  have df' : discreteFibers A F := by
    intro z
    convert df z using 1
    ext x
    exact funext_iff.symm
  let := globalTopology A
  let : BaireSpace (Fin q → GlobalHolomorphic A) := baire
  obtain ⟨H,sep,det⟩ := (dense_of_mem_residual
    (inter_mem (pairs A st F df hq) (dirs A F st hd df' hb he))).nonempty
  let T := Fin.append (Fin.snoc F h) H
  let p : Cn (n+1+q) → Cn n × ℂ := fun z =>
    (fun i => z (i.castSucc.castAdd q), z ((Fin.last n).castAdd q))
  have cp : Continuous p := by unfold p; fun_prop
  have eq : p ∘ tupleValue A T = fun x => (tupleValue A F x,globalValue A h x) := by
    ext x <;> simp [p,T,tupleValue]
  have pt : IsProperMap (tupleValue A T) :=
    isProperMap_of_comp_of_t2 (continuous_pi fun i => Polyhedron.cont (T i)) cp (eq.symm ▸ pr)
  refine ⟨T,pt,.of_continuous_injective_isClosedMap pt.continuous ?_ pt.isClosedMap,?_⟩
  · intro x y xy
    by_contra ne
    have E := congrArg p xy
    change (p ∘ tupleValue A T) x = (p ∘ tupleValue A T) y at E
    rw [eq] at E
    obtain ⟨j,hj⟩ := sep x y ne (congrFun (congrArg Prod.fst E))
    exact hj (by simpa [tupleValue,T] using congrFun xy (j.natAdd (n+1)))
  · intro m C x v hv k
    apply det m C x v hv
    · intro i g l
      apply k (i.castSucc.castAdd q) g
      simpa [T] using l
    · intro i g l
      apply k (i.natAdd (n+1)) g
      simpa [T] using l


/-- A difference of lifts lies in the ideal generated by the chart equations. Its derivative vanishes on the common kernel, even for a nonradical ideal. -/
lemma tangent_eq (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    {v : Cn m} (hv : v ∈ tangent A C x) {f g : Cn m → ℂ}
    (df : D (C.coord x) f) (dg : D (C.coord x) g)
    (eq : C.proj x (rg _ df) = C.proj x (rg _ dg)) :
    fderiv ℂ f (C.coord x) v = fderiv ℂ g (C.coord x) v := by
  let a := C.coord x
  have hk := (C.kernel x _).mp (show C.proj x (rg _ df - rg _ dg) = 0 by
    rw [map_sub,eq,sub_self])
  obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hk
  choose p dp ep using fun i => rep (r i)
  have he : f - g =ᶠ[𝓝 a] fun z => ∑ i, p i z * C.eqn i z := by
    apply Germ.coe_eq.mp
    have h := congrArg (germRing a).subtype hr.symm
    rw [map_sum] at h
    let t := fun i z => p i z * C.eqn i z
    have et : (fun z => ∑ i, p i z * C.eqn i z) = ∑ i, t i := by ext; simp [t]
    change _ = Germ.coeRingHom (𝓝 a) _
    rw [et,map_sum]
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← ep i]
    rfl
  have de (i) := (D.ofHolo C.ambient.isOpen (C.inside x) (C.holo i)).atPt
  have dz (i) : C.eqn i a = 0 := by
    have h : a ∈ range C.coord := ⟨x,rfl⟩
    rw [C.image] at h
    exact h.2 i
  apply sub_eq_zero.mp
  change (fderiv ℂ f a - fderiv ℂ g a) v = 0
  rw [← fderiv_sub df.atPt dg.atPt,he.fderiv_eq,
    fderiv_fun_sum (fun i _ => (dp i).atPt.fun_mul (de i)),sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : fderiv ℂ (C.eqn i) a v = 0 := (Submodule.mem_iInf _).mp hv i
  rw [fderiv_fun_mul (dp i).atPt (de i)]
  simp [a] at hi dz
  simp [hi,dz]


/-- Lift a minimal spanning family and differentiate its local retraction on the tangent space. -/
lemma cotangent (bound : EmbeddingDimensionLE A e) : cotangentBound A e := by
  intro m C x
  obtain ⟨d,le,hd⟩ := bound x.val
  obtain ⟨s,hs⟩ := hd.1
  choose f df zf ef using fun i => lift_zero C x (s i) (hs.1 i)
  let a := C.coord x
  let F := fun z i => f i z
  have dF : D a F := D.pi df
  have sp : Spans A x.val (fun i => C.proj x (rg _ (dF.eval i)) - scalar A x.val (F a i)) := by
    change Spans A x.val (fun i => C.proj x (rg (f i) (df i)) - scalar A x.val (f i (C.coord x)))
    simpa only [ef,zf,map_zero,sub_zero] using hs
  obtain ⟨G,dG,hG,inv⟩ := retract C x dF sp
  let L := (fderiv ℂ F a).toLinearMap.comp (tangent A C x).subtype
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v h
    change fderiv ℂ F a v.val = 0 at h
    have di : D a (@id (Cn m)) := Eventually.of_forall fun _ => differentiableAt_id
    apply Subtype.ext
    funext i
    have eq := tangent_eq C x v.property (di.eval i) ((dG.comp dF).eval i)
      (inv (rg _ (di.eval i))).symm
    rw [fderiv_apply di.atPt,fderiv_apply (dG.comp dF).atPt,
      fderiv_comp a dG.atPt dF.atPt, fderiv_id] at eq
    simpa [a] using (show v.val i = fderiv ℂ G (F a) (fderiv ℂ F a v.val) i from eq).trans
      (by rw [h,map_zero]; rfl)
  exact le_trans (LinearMap.finrank_le_finrank_of_injective inj) (by simpa [Cn] using le)


lemma leftInverse {a : Cn m} {P : Cn m → Cn n} (dp : D a P)
    (inj : Function.Injective (fderiv ℂ P a)) :
    ∃ G : Cn n → Cn m, D (P a) G ∧ ∀ᶠ z in 𝓝 a, G (P z) = z := by
  obtain ⟨l,hl⟩ := (fderiv ℂ P a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let L := l.toContinuousLinearMap
  have dl : ∀ z, D z L := fun _ => Eventually.of_forall fun _ => L.differentiableAt
  have d := (dl _).comp dp
  have eq : fderiv ℂ (L ∘ P) a = ContinuousLinearMap.id ℂ _ := by
    rw [fderiv_comp a L.differentiableAt dp.atPt,L.fderiv]
    exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun hl z
  obtain ⟨U,hU,o,k⟩ := mem_nhds_iff.mp d
  have H : HolomorphicMapOn (L ∘ P) U := (holomorphicMapIff o).mpr
    fun z hz => (show DifferentiableAt ℂ (L ∘ P) z from hU hz).differentiableWithinAt
  obtain ⟨V,W,g,hv,_,hw,ho,hg,_,_,inv,_⟩ :=
    holomorphicInverse H k (by rw [eq]; exact Function.bijective_id)
  have dg : D (L (P a)) g := D.pi fun i => D.ofHolo hg.1 hw (hg.2 i)
  exact ⟨g ∘ L,dg.comp (dl _),(ho.1.eventually_mem hv).mono fun _ hz => inv hz⟩

lemma appendD {a : Cn m} {F : Cn m → Cn n} {G : Cn m → Cn q}
    (df : D a F) (dg : D a G) : D a (fun z => Fin.append (F z) (G z)) := by
  apply D.pi
  intro i
  cases i using Fin.addCases with
  | left j => simpa using df.eval j
  | right j => simpa using dg.eval j

/-- Append the chart equations to the lifted tuple to obtain an ambient immersion. In the quotient its left inverse still works with all equation slots set to zero. -/
lemma immersion (T : Fin n → GlobalHolomorphic A)
    (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    (det : ∀ v, v ∈ tangent A C x → killed A C x T v → v = 0) :
    ∃ B : AnalyticChart A.toLocalComplexSheaf n, ∃ h : x.val ∈ B.domain,
      coords A x.val B h = (fun i => globalGerm A (T i) x.val) ∧
      B.coord ⟨x.val,h⟩ = tupleValue A T x.val := by
  let a := C.coord x
  choose f df ef using fun i => show ∃ f, ∃ d : D a f,
      C.proj x (rg _ d) = globalGerm A (T i) x.val from by
    obtain ⟨g,hg⟩ := C.onto x (globalGerm A (T i) x.val)
    obtain ⟨f,d,rfl⟩ := rep g
    exact ⟨f,d,hg⟩
  let F := fun z i => f i z
  let E := fun z i => C.eqn i z
  have dF : D a F := D.pi df
  have dE : D a E := D.pi fun i => D.ofHolo C.ambient.isOpen (C.inside x) (C.holo i)
  let P := fun z => Fin.append (F z) (E z)
  have dP : D a P := appendD dF dE
  have inj : Function.Injective (fderiv ℂ P a) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v h
    have zero (i) : fderiv ℂ (fun z => P z i) a v = 0 := by
      rw [fderiv_apply dP.atPt,ContinuousLinearMap.comp_apply,h,map_zero]
    have hv : v ∈ tangent A C x := by
      apply (Submodule.mem_iInf _).mpr
      intro i
      change fderiv ℂ (C.eqn i) a v = 0
      simpa [P,E] using zero (i.natAdd n)
    apply det v hv
    intro i g hg
    obtain ⟨b,eb,hb⟩ := hg
    obtain ⟨u,du,rfl⟩ := rep b
    have eq : u =ᶠ[𝓝 a] g := Germ.coe_eq.mp eb
    rw [← eq.fderiv_eq,tangent_eq C x hv du (df i) (hb.trans (ef i).symm)]
    simpa [P,F,a] using zero (i.castAdd C.count)
  obtain ⟨G,dG,inv⟩ := leftInverse dP inj
  let J := fun w : Cn n => Fin.append w (0 : Cn C.count)
  have dj : D (F a) J := appendD (F := id) (G := fun _ => 0)
    (Eventually.of_forall fun _ => differentiableAt_id)
    (Eventually.of_forall fun _ => differentiableAt_const _)
  have eq : J (F a) = P a := by
    have h : a ∈ range C.coord := ⟨x,rfl⟩
    rw [C.image] at h
    have he : E a = 0 := funext h.2
    simp [P,J,he]
  have du : D (J (F a)) G := eq.symm ▸ dG
  have back : G (J (F a)) = a := (congrArg G eq).trans inv.self_of_nhds
  have same (i) : C.proj x (rg _ ((dj.comp dF).eval i)) = C.proj x (rg _ (dP.eval i)) := by
    cases i using Fin.addCases with
    | left j =>
      congr 1
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun z => by simp [J,P]
    | right j =>
      have h : rg _ ((dj.comp dF).eval (j.natAdd n)) = 0 := by
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun z => by simp [J]
      rw [h,map_zero]
      symm
      apply (C.kernel x _).mpr
      apply Ideal.subset_span
      refine ⟨j,Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun z => ?_))⟩
      simp [P,E]
  have split : Split C x F (G ∘ J) := by
    refine ⟨dF,du.comp dj,back,fun t => ?_⟩
    obtain ⟨u,hu,rfl⟩ := rep t
    have dg : D (P a) (u ∘ G) := hu.compAt dG inv.self_of_nhds
    refine (comp_eq (C.proj x) dP (dj.comp dF) eq same dg).trans ?_
    exact congrArg (C.proj x) (Subtype.ext (Germ.coe_eq.mpr (inv.mono fun z hz => congrArg u hz)))
  obtain ⟨B,hu,hv⟩ := patch_exists x split
  have hx : x.val ∈ B.dom := (B.mem _).mpr ⟨x.property,hu,hv⟩
  exact ⟨B.chart,hx,funext fun i => (chart_coords B ⟨_,hx⟩ i).trans (ef i),
    funext fun i => (Polyhedron.value C x _ _ (ef i)).symm⟩


/-- The differential of each nearby regular parametrization embeds its source into the full tangent space at the corresponding chart point. -/
lemma dimension_of_bound (h : cotangentBound A n) : DimensionLE A n := by
  rintro x d ⟨m,C,hx,hd⟩
  let a := C.coord ⟨x,hx⟩
  obtain ⟨Z,hz,fr⟩ := hd.1
  have eq : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ range C.coord :=
    (Germ.coe_eq.mp (show ((fun z => z ∈ Z) : Germ (𝓝 a) Prop) =
      ((fun z => z ∈ range C.coord) : Germ (𝓝 a) Prop) from hz)).mono fun _ e => iff_of_eq e
  obtain ⟨b,⟨hb,U,V,f,g,hu,hf,hg,mf,mg,l,r⟩,he⟩ :=
    (fr.and_eventually eq.eventually_nhds).exists
  obtain ⟨y,rfl⟩ := he.self_of_nhds.mp hb
  let w := f (C.coord y)
  have hw : w ∈ V := mf ⟨hu,hb⟩
  have gw : g w = C.coord y := l ⟨hu,hb⟩
  have dg := (Ratios.diff_map hg).differentiableAt (hg.1.mem_nhds hw)
  have df : DifferentiableAt ℂ f (g w) :=
    (Ratios.diff_map hf).differentiableAt (hf.1.mem_nhds (mg hw).1)
  have inv : f ∘ g =ᶠ[𝓝 w] id := (hg.1.eventually_mem hw).mono fun z hz => r hz
  have inj : Function.Injective (fderiv ℂ g w) := by
    have t := inv.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp w df dg,fderiv_id] at t
    exact Function.LeftInverse.injective (g := fderiv ℂ f (g w))
      (fun z => DFunLike.congr_fun t z)
  have mem (v : Cn d) : fderiv ℂ g w v ∈ tangent A C y := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    have zero : C.eqn i ∘ g =ᶠ[𝓝 w] fun _ => 0 := by
      have t : Tendsto g (𝓝 w) (𝓝 (C.coord y)) := gw ▸ dg.continuousAt
      filter_upwards [t.eventually he,hg.1.eventually_mem hw] with z ez hz
      have h' := ez.mp (mg hz).2
      rw [C.image] at h'
      exact h'.2 i
    have de : DifferentiableAt ℂ (C.eqn i) (g w) := by
      rw [gw]
      exact (D.ofHolo C.ambient.isOpen (C.inside y) (C.holo i)).atPt
    have k := zero.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp w de dg,fderiv_fun_const,gw] at k
    exact DFunLike.congr_fun k v
  have hl := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℂ g w).toLinearMap.codRestrict (tangent A C y) mem)
    (fun _ _ e => inj (congrArg Subtype.val e))
  exact le_trans (by simpa [Cn] using hl) (h m C y)

lemma manifold_bound (reg : ∀ x : X, RegularOfDimension A x n) :
    EmbeddingDimensionLE A n := by
  intro x
  obtain ⟨C,hx,_⟩ := reg x
  obtain ⟨d,hd⟩ := finite_dimension A x
  refine ⟨d,hd.2 ?_,hd⟩
  let y : C.domain := ⟨x,hx⟩
  let s := fun i => C.proj y (translateGerm 0 (C.coord y) (coordinateGerm i))
  obtain ⟨_,v,_,hv,hc,hu,hk⟩ := SpaceCharts.chartAlgebra C y
  have hs (i) : ¬ IsUnit (s i) := by
    apply (hu _).mp
    unfold s
    rw [hv,SpaceCharts.value_translate]
    rfl
  refine ⟨s,hs,fun t ht => ?_⟩
  have mem : t ∈ Ideal.span (range s) := hk ▸ (show t ∈ RingHom.ker v from (hu _).mpr ht)
  obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  refine ⟨fun i => v (r i),n,fun i => r i - scalar A x (v (r i)),s,?_,hs,?_⟩
  · intro i
    apply (hu _).mp
    rw [map_sub,scalar_eq A x C.domain hx,hc,sub_self]
  · simp only [sub_mul,Finset.sum_sub_distrib,hr]

theorem steinEmbedding_conditional
    (proper : FourVolumes.AN05.Expected.properTuple)
    (pairs : FourVolumes.AN05.Expected.pairSeparation)
    (dirs : FourVolumes.AN05.Expected.directionSeparation) :
    FourVolumes.AN05.Expected.steinEmbedding := by
  intro X A n e st hn dim bound
  obtain ⟨T,pr,emb,det⟩ := chooseTuple proper pairs dirs st hn dim (cotangent bound)
    (le_max_left _ _) (le_max_right _ _) (tupleBaire st)
  refine ⟨T,pr,emb,fun x => ?_⟩
  obtain ⟨m,C,h⟩ := A.cover x
  exact immersion T C ⟨x,h⟩ (det m C _)


theorem zeroSteinEmbedding_conditional : FourVolumes.AN05.Expected.zeroSteinEmbedding := by
  intro X A e st hd bound
  exact zero st hd bound (le_max_left _ _) (le_max_right _ _)

lemma manifold_of_positive (positive : FourVolumes.AN05.Expected.steinEmbedding) :
    FourVolumes.AN05.Expected.steinManifoldEmbedding := by
  intro X A n st reg
  have bound := manifold_bound reg
  have dim := dimension_of_bound (cotangent bound)
  cases n with
  | zero => exact zero st dim bound (by decide) (by decide)
  | succ k =>
    convert positive A st (Nat.succ_pos k) dim bound using 1
    omega

theorem steinManifoldEmbedding_conditional
    (proper : FourVolumes.AN05.Expected.properTuple)
    (pairs : FourVolumes.AN05.Expected.pairSeparation)
    (dirs : FourVolumes.AN05.Expected.directionSeparation) :
    FourVolumes.AN05.Expected.steinManifoldEmbedding :=
  manifold_of_positive (steinEmbedding_conditional proper pairs dirs)

end FourVolumes.AN05.SteinEmbedding

theorem _root_.«FourVolumes».«AN05».«steinEmbedding» : _root_.«FourVolumes».«AN05».«Expected».«steinEmbedding» :=
  @_root_.«FourVolumes».«AN05».«SteinEmbedding».«steinEmbedding_conditional» (@_root_.«FourVolumes».«AN05».«properTuple») (@_root_.«FourVolumes».«AN05».«pairSeparation») (@_root_.«FourVolumes».«AN05».«directionSeparation»)
theorem _root_.«FourVolumes».«AN05».«steinManifoldEmbedding» : _root_.«FourVolumes».«AN05».«Expected».«steinManifoldEmbedding» :=
  @_root_.«FourVolumes».«AN05».«SteinEmbedding».«steinManifoldEmbedding_conditional» (@_root_.«FourVolumes».«AN05».«properTuple») (@_root_.«FourVolumes».«AN05».«pairSeparation») (@_root_.«FourVolumes».«AN05».«directionSeparation»)
theorem _root_.«FourVolumes».«AN05».«zeroSteinEmbedding» : _root_.«FourVolumes».«AN05».«Expected».«zeroSteinEmbedding» :=
  @_root_.«FourVolumes».«AN05».«SteinEmbedding».«zeroSteinEmbedding_conditional»
