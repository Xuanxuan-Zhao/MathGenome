import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Spaces
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.Category.Ring.Limits

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05
variable {X Y : TopCat.{u}} (A : ComplexSpace X)

/-- The underlying ring of the analytic stalk, with commutativity supplied by a chart. -/
def LocalAnalyticRing (x : X) : Type u := analyticStalk A.ring x

instance (x : X) : CommRing (LocalAnalyticRing A x) where
  __ := (inferInstance : Ring (analyticStalk A.ring x))
  mul_comm := by
    obtain ⟨n,e,h⟩ := A.cover x
    let y : e.domain := ⟨x,h⟩
    intro a b
    obtain ⟨s,rfl⟩ := e.onto y a
    obtain ⟨t,rfl⟩ := e.onto y b
    exact (map_mul (e.proj y) s t).symm.trans
      ((congrArg (e.proj y) (mul_comm s t)).trans (map_mul (e.proj y) t s))

instance (x : X) : IsLocalRing (LocalAnalyticRing A x) := A.localRing x

abbrev meromorphicStalk (x : X) := FractionRing (LocalAnalyticRing A x)

def NormalAt (x : X) : Prop :=
  _root_.IsDomain (LocalAnalyticRing A x) ∧ IsIntegrallyClosed (LocalAnalyticRing A x)

def AnalyticallyNormal : Prop := SpaceReduced A ∧ ∀ x, NormalAt A x

def regularLocus : Opens X :=
  ⟨{x | RegularPoint A x}, isOpen_iff_forall_mem_open.mpr fun x hx => by
    obtain ⟨d,e,h,h0⟩ := hx
    exact ⟨e.domain,fun y hy => ⟨d,e,hy,h0⟩,e.domain.isOpen,h⟩⟩

variable {A} {B : ComplexSpace Y}

/-- Isomorphism of the restricted spaces, on points and on structure sheaves. -/
def IsoOverRegular (f : HolomorphicMorphism B A) : Prop :=
  IsHomeomorph (fun y : {y : Y // f.map y ∈ regularLocus A} =>
    (⟨f.map y.val,y.property⟩ : regularLocus A)) ∧
  ∀ U : Opens X, U ≤ regularLocus A → Function.Bijective (f.pull.hom.app (op U))

def IsNormalization (f : HolomorphicMorphism B A) : Prop :=
  SpaceReduced A ∧ AnalyticallyNormal B ∧ FiniteHolomorphic f ∧
  Function.Surjective f.map ∧ IsoOverRegular f ∧ Dense (f.map ⁻¹' (regularLocus A : Set X))

variable (A)
def sectionResidue (U : Opens X) (x : X) (hx : x ∈ U) :
    Scalars A.ring U →+* IsLocalRing.ResidueField (LocalAnalyticRing A x) :=
  (IsLocalRing.residue (LocalAnalyticRing A x)).comp
    (TopCat.Presheaf.germ A.ring.obj U x hx).hom

def constantResidue (x : X) : ℂ →+* IsLocalRing.ResidueField (LocalAnalyticRing A x) :=
  (sectionResidue A ⊤ x trivial).comp (A.scalar ⊤)

abbrev regPart (U : Opens X) := U ⊓ regularLocus A

def WeakBound (U : Opens X) (s : Scalars A.ring (regPart A U)) : Prop :=
  ∀ x ∈ U, ¬ RegularPoint A x →
    ∃ (V : Opens X) (M : ℝ), x ∈ V ∧ ∀ y ∈ V, ∀ hy : y ∈ regPart A U,
      ∃ c : ℂ, sectionResidue A _ y hy s = constantResidue A y c ∧ ‖c‖ ≤ M

def weakSections (U : Opens X) : Subring (Scalars A.ring (regPart A U)) where
  carrier := {s | WeakBound A U s}
  zero_mem' := by
    intro x hx _
    exact ⟨U,0,hx,fun y _ _ => ⟨0,by simp,by simp⟩⟩
  one_mem' := by
    intro x hx _
    exact ⟨U,1,hx,fun y _ _ => ⟨1,by simp,by simp⟩⟩
  neg_mem' := by
    intro s hs x hx h
    obtain ⟨V,M,hV,b⟩ := hs x hx h
    refine ⟨V,M,hV,fun y hy hr => ?_⟩
    obtain ⟨c,e,l⟩ := b y hy hr
    exact ⟨-c,by rw [map_neg,map_neg,e],by rwa [norm_neg]⟩
  add_mem' := by
    intro s t hs ht x hx h
    obtain ⟨V,M,hV,b⟩ := hs x hx h
    obtain ⟨W,N,hW,d⟩ := ht x hx h
    refine ⟨V ⊓ W,M+N,⟨hV,hW⟩,fun y hy hr => ?_⟩
    obtain ⟨c,e,l⟩ := b y hy.1 hr
    obtain ⟨a,r,k⟩ := d y hy.2 hr
    exact ⟨c+a,by rw [map_add,map_add,e,r],(norm_add_le _ _).trans (add_le_add l k)⟩
  mul_mem' := by
    intro s t hs ht x hx h
    obtain ⟨V,M,hV,b⟩ := hs x hx h
    obtain ⟨W,N,hW,d⟩ := ht x hx h
    refine ⟨V ⊓ W,M*N,⟨hV,hW⟩,fun y hy hr => ?_⟩
    obtain ⟨c,e,l⟩ := b y hy.1 hr
    obtain ⟨a,r,k⟩ := d y hy.2 hr
    exact ⟨c*a,by rw [map_mul,map_mul,e,r],by
      rw [norm_mul]
      exact mul_le_mul l k (norm_nonneg _) ((norm_nonneg _).trans l)⟩

def regIncl {U V : Opens X} (i : V ⟶ U) : regPart A V ⟶ regPart A U :=
  homOfLE (inf_le_inf i.le le_rfl)

lemma residue_res {U V : Opens X} (i : V ⟶ U) (y : X) (hy : y ∈ V) (s : Scalars A.ring U) :
    sectionResidue A V y hy (A.ring.obj.map i.op s) = sectionResidue A U y (i.le hy) s :=
  congrArg (IsLocalRing.residue (LocalAnalyticRing A y))
    (TopCat.Presheaf.germ_res_apply A.ring.obj i y hy s)

def weakRestriction {U V : Opens X} (i : V ⟶ U) : weakSections A U →+* weakSections A V :=
  ((A.ring.obj.map (regIncl A i).op).hom.comp (weakSections A U).subtype).codRestrict
    (weakSections A V) (by
      intro s x hx h
      obtain ⟨W,M,hw,b⟩ := s.property x (i.le hx) h
      refine ⟨W,M,hw,fun y hy hr => ?_⟩
      obtain ⟨c,e,l⟩ := b y hy ((regIncl A i).le hr)
      exact ⟨c,(residue_res A (regIncl A i) y hr s.val).trans e,l⟩)

def weakPresheaf : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (weakSections A U.unop)
  map i := RingCat.ofHom (weakRestriction A i.unop)
  map_id U := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (A.ring.obj.map_id (op (regPart A U.unop))) s.val
  map_comp {U V W} i j := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (A.ring.obj.map_comp (regIncl A i.unop).op (regIncl A j.unop).op) s.val

open TopCat.Presheaf

def weakSheaf : Rings X := by
  refine ⟨weakPresheaf A, (isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro ι U sf compat
  let R := fun i => regPart A (U i)
  let S : ∀ i, Scalars A.ring (R i) := fun i => (sf i).val
  have hc : IsCompatible A.ring.obj R S := by
    intro i j
    let k : R i ⊓ R j ⟶ regPart A (U i ⊓ U j) :=
      homOfLE (show R i ⊓ R j ≤ regPart A (U i ⊓ U j) from
        fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩)
    have eq : A.ring.obj.map (regIncl A (Opens.infLELeft (U i) (U j))).op (S i) =
        A.ring.obj.map (regIncl A (Opens.infLERight (U i) (U j))).op (S j) :=
      congrArg Subtype.val (compat i j)
    have e := congrArg (fun t => A.ring.obj.map k.op t) eq
    dsimp only at e
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp] at e
    exact e
  have cover : regPart A (iSup U) ≤ iSup R := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx.1
    exact Opens.mem_iSup.mpr ⟨i,hi,hx.2⟩
  obtain ⟨s,hs,uniq⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring R (regPart A (iSup U))
    (fun i => regIncl A (Opens.leSupr U i)) cover S hc
  have hb : WeakBound A (iSup U) s := by
    intro x hx h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨V,M,hv,b⟩ := (sf i).property x hi h
    refine ⟨V ⊓ U i,M,⟨hv,hi⟩,fun y hy hr => ?_⟩
    have hi' : y ∈ R i := ⟨hy.2,hr.2⟩
    obtain ⟨c,e,l⟩ := b y hy.1 hi'
    refine ⟨c,?_,l⟩
    have er := residue_res A (regIncl A (Opens.leSupr U i)) y hi' s
    rw [hs i] at er
    exact er.symm.trans e
  refine ⟨⟨s,hb⟩,fun i => Subtype.ext (hs i),?_⟩
  intro t ht
  exact Subtype.ext (uniq t.val (fun i => congrArg Subtype.val (ht i)))

abbrev weakStalk (x : X) := analyticStalk (weakSheaf A) x

namespace Expected
def LocalAnalyticRingType := type_of% (@LocalAnalyticRing.{u})
def meromorphicStalkType := type_of% (@meromorphicStalk.{u})
def NormalAtType := type_of% (@NormalAt.{u})
def AnalyticallyNormalType := type_of% (@AnalyticallyNormal.{u})
def regularLocusType := type_of% (@regularLocus.{u})
def IsoOverRegularType := type_of% (@IsoOverRegular.{u})
def IsNormalizationType := type_of% (@IsNormalization.{u})
def sectionResidueType := type_of% (@sectionResidue.{u})
def constantResidueType := type_of% (@constantResidue.{u})
def regPartType := type_of% (@regPart.{u})
def WeakBoundType := type_of% (@WeakBound.{u})
def weakSectionsType := type_of% (@weakSections.{u})
def regInclType := type_of% (@regIncl.{u})
def weakRestrictionType := type_of% (@weakRestriction.{u})
def weakPresheafType := type_of% (@weakPresheaf.{u})
def weakSheafType := type_of% (@weakSheaf.{u})
def weakStalkType := type_of% (@weakStalk.{u})
end Expected
end FourVolumes.AN05
