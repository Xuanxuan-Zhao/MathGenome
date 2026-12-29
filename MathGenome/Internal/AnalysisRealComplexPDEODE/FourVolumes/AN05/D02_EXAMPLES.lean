import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_EXAMPLES
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NormalCone
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_SINGULAR

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NORMALIZATION
noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology Set TopCat.Presheaf
namespace FourVolumes.AN05.PlaneCurve
open SpaceCharts
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : TopCat.{0}} {n m : ℕ} (p : C(X, Cn n))

/-- Sections are functions locally given by an ambient holomorphic representative. -/
def loc : TopCat.LocalPredicate (fun _ : X => ℂ) where
  pred {U} f := ∀ x : U, ∃ a : Model.Rep n, p x.val ∈ a.V ∧
    ∀ᶠ y in 𝓝 x.val, ∀ h : y ∈ U, f ⟨y,h⟩ = a.f (p y)
  res i f h x := by
    obtain ⟨a,m,H⟩ := h ⟨x.val,i.le x.property⟩
    exact ⟨a,m,H.mono fun _ b t => b (i.le t)⟩
  locality f h x := by
    obtain ⟨L,m,i,H⟩ := h x
    obtain ⟨a,v,E⟩ := H ⟨x.val,m⟩
    refine ⟨a,v,?_⟩
    filter_upwards [L.isOpen.eventually_mem m,E] with y hy e _
    exact e hy

def sec (U : Opens X) : Subring (U → ℂ) where
  carrier := {s | (loc p).pred (U := U) s}
  zero_mem' := fun _ => ⟨Model.constRep 0,trivial,Eventually.of_forall fun _ _ => rfl⟩
  one_mem' := fun _ => ⟨Model.constRep 1,trivial,Eventually.of_forall fun _ _ => rfl⟩
  neg_mem' := by
    intro s hs x
    obtain ⟨a,m,h⟩ := hs x
    exact ⟨Model.minus a,m,h.mono fun _ e i => congrArg Neg.neg (e i)⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨a,m,h⟩ := hs x
    obtain ⟨b,l,k⟩ := ht x
    exact ⟨Model.plus a b,⟨m,l⟩,(h.and k).mono fun _ e i => congrArg₂ (· + ·) (e.1 i) (e.2 i)⟩
  mul_mem' := by
    intro s t hs ht x
    obtain ⟨a,m,h⟩ := hs x
    obtain ⟨b,l,k⟩ := ht x
    exact ⟨Model.times a b,⟨m,l⟩,(h.and k).mono fun _ e i => congrArg₂ (· * ·) (e.1 i) (e.2 i)⟩

def presh : X.Presheaf RingCat where
  obj U := RingCat.of (sec p U.unop)
  map {U V} i := RingCat.ofHom ({
    toFun := fun s => ⟨fun x => s.val ⟨x.val,i.unop.le x.property⟩,(loc p).res i.unop s.val s.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl } : sec p U.unop →+* sec p V.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sh : Rings X :=
  ⟨presh p,by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (loc p)⟩

abbrev St (x : X) := analyticStalk (sh p) x

lemma equal {x : X} {U V : Opens X} (u : x ∈ U) (v : x ∈ V) (s : sec p U) (t : sec p V) :
    germ (presh p) U x u s = germ (presh p) V x v t ↔
    ∀ᶠ y in 𝓝 x, ∀ (i : y ∈ U) (j : y ∈ V), s.val ⟨y,i⟩ = t.val ⟨y,j⟩ := by
  constructor
  · intro h
    obtain ⟨W,w,i,j,e⟩ := germ_eq (presh p) x u v s t h
    filter_upwards [W.isOpen.eventually_mem w] with y hy _ _
    exact congrArg (fun a : sec p W => a.val ⟨y,hy⟩) e
  intro h
  obtain ⟨W,l,o,m⟩ := mem_nhds_iff.mp (h.and ((U.isOpen.eventually_mem u).and (V.isOpen.eventually_mem v)))
  exact germ_ext (presh p) ⟨W,o⟩ m (homOfLE fun _ a => (l a).2.1)
    (homOfLE fun _ a => (l a).2.2) (Subtype.ext (funext fun y => (l y.property).1 _ _))

/-- Restrict an ambient germ along the coordinate map. Its range models the stalk. -/
def restrictG (x : X) : germRing (p x) →+* Germ (𝓝 x) ℂ where
  toFun g := g.val.compTendsto p (p.continuous.tendsto x)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    rfl
  map_mul' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    rfl

open scoped Classical in
def extSec {U : Opens X} (s : sec p U) (y : X) := if h : y ∈ U then s.val ⟨y,h⟩ else 0

lemma extVal {U : Opens X} (s : sec p U) {y : X} (h : y ∈ U) :
    extSec p s y = s.val ⟨y,h⟩ := dite_eq_left h

def valSec (x : X) (U : Opens X) (h : x ∈ U) :
    Scalars (sh p) U →+* (restrictG p x).range where
  toFun := fun s : sec p U => ⟨(extSec p s : Germ (𝓝 x) ℂ),by
    obtain ⟨a,m,e⟩ := s.property ⟨x,h⟩
    refine ⟨Model.atPoint a _ m,Germ.coe_eq.mpr ?_⟩
    filter_upwards [U.isOpen.eventually_mem h,e] with y hy he
    exact (he hy).symm.trans (extVal p s hy).symm⟩
  map_zero' := Subtype.ext (Germ.coe_eq.mpr
    ((U.isOpen.eventually_mem h).mono fun _ m => extVal p 0 m))
  map_one' := Subtype.ext (Germ.coe_eq.mpr
    ((U.isOpen.eventually_mem h).mono fun _ m => extVal p 1 m))
  map_add' s t := by
    apply Subtype.ext
    change (extSec p (s+t) : Germ (𝓝 x) ℂ) = ↑(extSec p s + extSec p t)
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.eventually_mem h] with y m
    simp only [Pi.add_apply,extVal p _ m]
    rfl
  map_mul' s t := by
    apply Subtype.ext
    change (extSec p (s*t) : Germ (𝓝 x) ℂ) = ↑(extSec p s * extSec p t)
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.eventually_mem h] with y m
    simp only [Pi.mul_apply,extVal p _ m]
    rfl

def region (a : Model.Rep n) : Opens X := ⟨p ⁻¹' a.V,a.V.isOpen.preimage p.continuous⟩
def induced (a : Model.Rep n) : sec p (region p a) :=
  ⟨fun y => a.f (p y.val),fun x => ⟨a,x.property,Eventually.of_forall fun _ _ => rfl⟩⟩

lemma present (x : X) :
    ∃ E : St p x ≃+* (restrictG p x).range, ∀ U h s,
      E (germ (presh p) U x h s) = valSec p x U h s := by
  apply stalkPresentation (sh p) x (valSec p x)
  · intro U V i h s
    apply Subtype.ext
    change (extSec p ((presh p).map i.op s) : Germ (𝓝 x) ℂ) = ↑(extSec p s)
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.eventually_mem h] with y m
    exact (extVal p _ m).trans (extVal p s (i.le m)).symm
  · intro U h s t e
    have w : extSec p s =ᶠ[𝓝 x] extSec p t := Germ.coe_eq.mp (congrArg Subtype.val e)
    apply (equal p h h s t).mpr
    filter_upwards [w] with y hy i j
    exact (extVal p s i).symm.trans (hy.trans (extVal p t j))
  · rintro ⟨_,g,rfl⟩
    obtain ⟨a,m,rfl⟩ := Model.repExists g
    refine ⟨region p a,m,induced p a,Subtype.ext (Germ.coe_eq.mpr ?_)⟩
    filter_upwards [(region p a).isOpen.eventually_mem (show x ∈ region p a from m)] with y hy
    exact extVal p _ hy

def viewSt (x : X) : St p x →+* Germ (𝓝 x) ℂ :=
  (restrictG p x).range.subtype.comp (present p x).choose.toRingHom

lemma inj (x : X) : Function.Injective (viewSt p x) :=
  Subtype.val_injective.comp (present p x).choose.injective

def pr (x : X) : germRing (p x) →+* St p x :=
  (present p x).choose.symm.toRingHom.comp (restrictG p x).rangeRestrict

lemma onto (x : X) : Function.Surjective (pr p x) :=
  (present p x).choose.symm.surjective.comp (restrictG p x).rangeRestrict_surjective

lemma view_pr (x : X) (g : germRing (p x)) :
    viewSt p x (pr p x g) = restrictG p x g :=
  congrArg Subtype.val ((present p x).choose.apply_symm_apply _)

lemma view_sec {x : X} {U : Opens X} (h : x ∈ U) (s : sec p U) :
    viewSt p x (germ (presh p) U x h s) = (extSec p s : Germ (𝓝 x) ℂ) :=
  congrArg Subtype.val ((present p x).choose_spec U h s)

lemma unitSt (x : X) (g : St p x) :
    IsUnit g ↔ Germ.value (viewSt p x g) ≠ 0 := by
  refine ⟨fun h => ((h.map (viewSt p x)).map Germ.valueRingHom).ne_zero,?_⟩
  obtain ⟨b,rfl⟩ := onto p x g
  obtain ⟨a,rfl⟩ := translate_onto 0 (p x) b
  rw [view_pr]
  intro h
  apply IsUnit.map
  apply IsUnit.map
  rw [germUnit,← value_translate 0 (p x)]
  generalize translateGerm 0 (p x) a = c at *
  obtain ⟨_,f,_,rfl⟩ := c
  exact h

def O : LocalComplexSheaf X where
  ring := sh p
  comm U := fun (a b : sec p U) => mul_comm a b
  scalar U := {
    toFun := fun c => (⟨fun _ => c,fun _ => ⟨Model.constRep c,trivial,
      Eventually.of_forall fun _ _ => rfl⟩⟩ : sec p U)
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  natural _ _ := rfl
  localRing x := by
    let := (viewSt p x).domain_nontrivial
    exact IsLocalRing.of_surjective' ((pr p x).comp (translateGerm 0 (p x)))
      ((onto p x).comp (translate_onto 0 (p x)))

lemma reduced (x : X) : IsReduced (St p x) := by
  constructor
  rintro g ⟨k,h⟩
  apply inj p x
  have e := congrArg (viewSt p x) h
  rw [map_pow,map_zero] at e
  rw [map_zero]
  obtain ⟨f,hf⟩ := (show ∃ f : X → ℂ, (f : Germ (𝓝 x) ℂ) = viewSt p x g from Germ.inductionOn (p := fun g => ∃ f : X → ℂ, (f : Germ (𝓝 x) ℂ) = g) (viewSt p x g) fun f => ⟨f,rfl⟩)
  rw [← hf] at e ⊢
  change ((f ^ k : X → ℂ) : Germ (𝓝 x) ℂ) = 0 at e
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp e).mono fun y hy =>
    eq_zero_of_pow_eq_zero (show f y ^ k = 0 from hy))

def mkChart (U : Opens X) (V : Opens (Cn n))
    (emb : IsEmbedding (fun x : U => p x.val)) {k : ℕ}
    (f : Fin k → Cn n → ℂ) (H : ∀ i, HolomorphicOn (f i) V)
    (image : range (fun x : U => p x.val) = {z | z ∈ V ∧ ∀ i, f i z = 0})
    (inside : ∀ x : U, p x.val ∈ V)
    (ker : ∀ (x : U) (g : germRing (p x.val)), pr p x.val g = 0 ↔
      g ∈ Ideal.span (range fun i => ambientGerm (f i) V.isOpen (H i) _ (inside x))) :
    AnalyticChart (O p) n where
  domain := U
  coord x := p x.val
  embedding := emb
  ambient := V
  count := k
  eqn := f
  holo := H
  image := image
  inside := inside
  proj x := pr p x.val
  onto x := onto p x.val
  kernel := ker
  constants x c g h := by
    apply inj p x.val
    erw [view_pr,view_sec]
    change g.val.compTendsto p (p.continuous.tendsto x.val) = _
    rw [h]
    apply Germ.coe_eq.mpr
    filter_upwards [U.isOpen.eventually_mem x.property] with y hy
    exact (extVal p ((O p).scalar U c) hy).symm
  sections W g hg x hx := by
    let a : Model.Rep n := ⟨W,g,hg⟩
    let L := U ⊓ region p a
    let s : sec p L := ⟨fun y => g (p y.val),fun y =>
      ⟨a,y.property.2,Eventually.of_forall fun _ _ => rfl⟩⟩
    refine ⟨L,inf_le_left,s,⟨x.property,hx⟩,fun y => ⟨y.property.2,?_⟩⟩
    apply inj p y.val
    erw [view_pr,view_sec]
    apply Germ.coe_eq.mpr
    filter_upwards [L.isOpen.eventually_mem y.property] with z hz
    exact extVal p s hz

variable {S : Set (Cn 2)}
abbrev coord (S : Set (Cn 2)) : C(TopCat.of S,Cn 2) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Local generators of the vanishing ideal present the reduced structure. -/
lemma planeChart (h : IsAnalyticSubset univ S) (x : S) :
    ∃ e : AnalyticChart (O (coord S)) 2, x ∈ e.domain ∧
      (∀ y, e.coord y = y.val.val) ∧
      ∀ y (g : Cn 2 → ℂ), ∀ (a : germRing y.val.val), a.val = (g : Germ (𝓝 y.val.val) ℂ) →
        ∀ (b : germRing (e.coord y)), b.val = (g : Germ (𝓝 (e.coord y)) ℂ) →
          e.proj y b = pr (coord S) y.val a := by
  obtain ⟨V,o,m,k,f,H,K⟩ := Reduction.localCoordinates reducedGenerators h x.val trivial
  let U : Opens (TopCat.of S) := ⟨Subtype.val ⁻¹' V,o.preimage continuous_subtype_val⟩
  have im : range (fun y : U => (coord S) y.val) = {z | z ∈ V ∧ ∀ i, f i z = 0} := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨y.property,fun i => ?_⟩
      have t : ∀ᶠ z in 𝓝 y.val.val, z ∈ S → f i z = 0 :=
        (K _ y.property (ambientGerm (f i) o (H i) _ y.property)).mpr
          (Ideal.subset_span (mem_range_self i))
      exact t.self_of_nhds y.val.property
    rintro ⟨v,l⟩
    have b : z ∈ S := by
      by_contra hn
      obtain ⟨W,w,a,_,r,d,D,J⟩ := h.2.2 z trivial
      obtain ⟨i,hi⟩ := not_forall.mp (mt (J z a).mpr hn)
      have nz := ((powerDifferentiable (D i)).continuousOn.continuousAt
        (w.mem_nhds a)).eventually_ne hi
      have t : Reduction.V S z 1 := by
        change ∀ᶠ y in 𝓝 z, y ∈ S → (1 : ℂ) = 0
        filter_upwards [nz,w.eventually_mem a] with y hy yw ys
        exact (hy ((J y yw).mp ys i)).elim
      have le : Ideal.span (range fun j => ambientGerm (f j) o (H j) z v) ≤
          RingHom.ker (germValue z) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact l j
      exact one_ne_zero (show (1 : ℂ) = 0 from RingHom.mem_ker.mp (le ((K z v 1).mp t)))
    exact ⟨⟨⟨z,b⟩,v⟩,rfl⟩
  have ker (y : U) (g : germRing y.val.val) : pr (coord S) y.val g = 0 ↔
      g ∈ Ideal.span (range fun i => ambientGerm (f i) o (H i) _ y.property) := by
    rw [← K,← map_eq_zero_iff _ (inj (coord S) y.val),view_pr]
    obtain ⟨_,a,_,rfl⟩ := g
    change ((a ∘ Subtype.val : S → ℂ) : Germ (𝓝 y.val) ℂ) = ↑(0 : S → ℂ) ↔
      ∀ᶠ z in 𝓝 y.val.val, z ∈ S → a z = 0
    erw [Germ.coe_eq,nhds_subtype_eq_comap ,EventuallyEq,eventually_comap]
    exact ⟨fun t => t.mono fun z hz m => hz ⟨z,m⟩ rfl,
      fun t => t.mono fun _ hz b e => (congrArg a e).trans (hz (e ▸ b.property))⟩
  refine ⟨mkChart (coord S) U ⟨V,o⟩ (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    f H im (fun y => y.property) ker,m,fun _ => rfl,?_⟩
  intro y g a ha b hb
  exact congrArg (pr (coord S) y.val) (Subtype.ext (hb.trans ha.symm))

def base (h : IsAnalyticSubset univ S) : ComplexSpace (TopCat.of S) where
  toLocalComplexSheaf := O (coord S)
  hausdorff := inferInstance
  cover x := ⟨2,(planeChart h x).choose,(planeChart h x).choose_spec.1⟩

variable {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
abbrev line (ι : Type) [TopologicalSpace ι] : C(TopCat.of (ι × ℂ),Cn 1) :=
  ⟨fun x _ => x.2,continuous_pi fun _ => continuous_snd⟩

def sheet (i : ι) : Opens (TopCat.of (ι × ℂ)) :=
  ⟨{x | x.1 = i},(isOpen_discrete {i}).preimage continuous_fst⟩

def lineHomeo (i : ι) : sheet i ≃ₜ Cn 1 where
  toFun x := line ι x.val
  invFun z := ⟨(i,z 0),rfl⟩
  left_inv x := Subtype.ext (Prod.ext (Eq.symm x.property) rfl)
  right_inv z := funext fun _ => congrArg z (Subsingleton.elim _ _)
  continuous_toFun := (line ι).continuous.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk (continuous_apply _)).subtype_mk _

def upChart (i : ι) : AnalyticChart (O (line ι)) 1 :=
  mkChart (line ι) (sheet i) ⊤ (lineHomeo i).isEmbedding (k := 0)
    Fin.elim0 (fun i => Fin.elim0 i) (by
      rw [show range (fun x : sheet i => line ι x.val) = univ from
        (lineHomeo i).surjective.range_eq]
      ext; simp) (fun _ => trivial) (by
      intro x g
      rw [Set.range_eq_empty,Ideal.span_empty,Submodule.mem_bot]
      refine ⟨fun h => ?_,fun h => h ▸ map_zero _⟩
      have e := (view_pr (line ι) x.val g).symm.trans
        ((congrArg (viewSt (line ι) x.val) h).trans (map_zero _))
      obtain ⟨_,f,_,rfl⟩ := g
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      have t := ((lineHomeo i).symm.continuous.tendsto ((lineHomeo i) x))
      rw [Homeomorph.symm_apply_apply] at t
      have b : ∀ᶠ y in 𝓝 x.val, f (line ι y) = 0 := Germ.coe_eq.mp e
      filter_upwards [t.eventually (continuous_subtype_val.continuousAt.eventually b)] with z hz
      change f ((lineHomeo i) ((lineHomeo i).symm z)) = 0 at hz
      rwa [Homeomorph.apply_symm_apply] at hz)

def upstairs (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] :
    ComplexSpace (TopCat.of (ι × ℂ)) where
  toLocalComplexSheaf := O (line ι)
  hausdorff := inferInstance
  cover x := ⟨1,upChart x.1,rfl⟩

lemma regNormal {A : ComplexSpace X} {x : X} (h : RegularPoint A x) : NormalAt A x := by
  obtain ⟨d,e,m,k⟩ := h
  let y : e.domain := ⟨x,m⟩
  let f : Rn d →+* LocalAnalyticRing A x := (e.proj y).comp (translateGerm 0 (e.coord y))
  have b : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr ?_,(e.onto y).comp (translate_onto _ _)⟩
    intro a ha
    have b := (e.kernel y _).mp ha
    have : IsEmpty (Fin e.count) := by rw [k]; infer_instance
    rw [Set.range_eq_empty,Ideal.span_empty,Submodule.mem_bot] at b
    exact (map_eq_zero_iff _ (Reduction.bij _ _).injective).mp b
  let := germIntegrallyClosed d
  let E := RingEquiv.ofBijective f b
  exact ⟨E.symm.injective.isDomain E.symm,IsIntegrallyClosed.of_equiv E⟩

/-- Common parametrization data for finitely many smooth sheets. The inverse is
only required to be locally holomorphic off the origin. -/
structure Family (S : Set (Cn 2)) (ι : Type) [TopologicalSpace ι] where
  ana : IsAnalyticSubset univ S
  f : ι × ℂ → S
  cont : Continuous f
  diff : ∀ i, Differentiable ℂ (fun z : Cn 1 => (f (i,z 0)).val)
  inv : S → ι × ℂ
  right : ∀ z, f (inv z) = z
  left : ∀ x, (f x).val ≠ 0 → inv (f x) = x
  inverse : ∀ z : S, z.val ≠ 0 → ∃ (i : ι) (g : Cn 2 → ℂ),
    (∀ᶠ w in 𝓝 z.val, DifferentiableAt ℂ g w) ∧
    ∀ᶠ w in 𝓝 z.val, ∀ h : w ∈ S, inv ⟨w,h⟩ = (i,g w)
  zero : ∀ x, (f x).val = 0 ↔ x.2 = 0
  bound : ∀ R : ℝ, ∃ M : ℝ, ∀ x, ‖(f x).val‖ ≤ R → ‖x.2‖ ≤ M

namespace Family
variable (D : Family S ι)
def F (i : ι) (z : Cn 1) := (D.f (i,z 0)).val
def map : TopCat.of (ι × ℂ) ⟶ TopCat.of S := TopCat.ofHom ⟨D.f,D.cont⟩

lemma near (x : ι × ℂ) : ∀ᶠ y in 𝓝 x, y.1 = x.1 :=
  (sheet x.1).isOpen.eventually_mem (show x ∈ sheet x.1 from rfl)

def pull : (sh (coord S)) ⟶ directImage D.map (sh (line ι)) where
  hom.app U := RingCat.ofHom ({
    toFun := fun s => ⟨fun x => s.val ⟨D.f x.val,x.property⟩,by
      intro x
      obtain ⟨a,m,e⟩ := s.property ⟨D.f x.val,x.property⟩
      have o := a.V.isOpen.preimage (D.diff x.val.1).continuous
      let b : Model.Rep 1 := ⟨⟨D.F x.val.1 ⁻¹' a.V,o⟩,a.f ∘ D.F x.val.1,
        (holomorphicIff o).mpr ((powerDifferentiable a.H).comp
          (D.diff x.val.1).differentiableOn fun _ h => h)⟩
      refine ⟨b,m,?_⟩
      filter_upwards [near x.val,D.cont.continuousAt.eventually e] with y hy he h
      exact (he h).trans (congrArg a.f (congrArg (fun i => (D.f (i,y.2)).val) hy))⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl } :
      sec (coord S) U.unop →+* sec (line ι) ((Opens.map D.map).obj U.unop))
  hom.naturality {U V} _ := rfl

lemma pullView (x : ι × ℂ) (b : St (coord S) (D.f x)) :
    viewSt (line ι) x (analyticPullback (upstairs ι) (base D.ana) D.map D.pull x b) =
      (viewSt (coord S) (D.f x) b).compTendsto D.f (D.cont.tendsto x) := by
  obtain ⟨U,h,s,rfl⟩ := exists_germ_eq (presh (coord S)) b
  have eq : analyticPullback (upstairs ι) (base D.ana) D.map D.pull x
      (germ (presh (coord S)) U _ h s) =
      germ (presh (line ι)) ((Opens.map D.map).obj U) x h (D.pull.hom.app (op U) s) := by
    unfold analyticPullback
    erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply,← ConcreteCategory.comp_apply,
      stalkPushforward_germ]
    rfl
  rw [eq]
  erw [view_sec,view_sec]
  apply Germ.coe_eq.mpr
  filter_upwards [D.cont.continuousAt.eventually (U.isOpen.eventually_mem h)] with y hy
  exact (extVal (line ι) _ (show y ∈ (Opens.map D.map).obj U from hy)).trans
    (extVal (coord S) s hy).symm

lemma pullUnit (x : ι × ℂ) (b : St (coord S) (D.f x)) :
    IsUnit (analyticPullback (upstairs ι) (base D.ana) D.map D.pull x b) → IsUnit b := by
  erw [unitSt (line ι),unitSt (coord S),pullView]
  generalize viewSt (coord S) (D.f x) b = g
  induction g using Germ.inductionOn
  exact id

lemma represented (x : ι × ℂ) :
    ∃ (d : AnalyticChart (O (coord S)) 2),
      LocallyRepresented (upstairs ι) (base D.ana) D.map D.pull
        (upChart x.1) d ⟨x,rfl⟩ := by
  obtain ⟨d,m,c,P⟩ := planeChart D.ana (D.f x)
  have t : D.F x.1 (line ι x) ∈ d.ambient := by
    have a := d.inside ⟨D.f x,m⟩
    rw [c] at a
    exact a
  let L := fun z : Cn 1 => D.f (x.1,z 0)
  have l : Continuous L := D.cont.comp (continuous_const.prodMk (continuous_apply _))
  let V := L ⁻¹' d.domain ∩ D.F x.1 ⁻¹' d.ambient
  have o : IsOpen V := (d.domain.isOpen.preimage l).inter
    (d.ambient.isOpen.preimage (D.diff x.1).continuous)
  have H : HolomorphicMapOn (D.F x.1) V :=
    (holomorphicMapIff o).mpr (D.diff x.1).differentiableOn
  refine ⟨d,V,D.F x.1,⟨m,t⟩,subset_univ _,H,fun _ h => h.2,?_⟩
  intro y hy
  have k : y.val.1 = x.1 := y.property
  have eq : L (line ι y.val) = D.f y.val := congrArg D.f (Prod.ext k.symm rfl)
  have u : D.f y.val ∈ d.domain := eq ▸ (show L (line ι y.val) ∈ d.domain from hy.1)
  let w : d.domain := ⟨D.f y.val,u⟩
  have b : D.F x.1 (line ι y.val) = d.coord w :=
    (congrArg Subtype.val eq).trans (c w).symm
  refine ⟨u,b,?_⟩
  intro g a ha
  let r := Cone.pull (D.F x.1) H hy b a
  have hr : r.val = (g ∘ D.F x.1 : Germ (𝓝 (line ι y.val)) ℂ) := by
    have T : Tendsto (D.F x.1) (𝓝 (line ι y.val)) (𝓝 (d.coord w)) := b ▸ (D.diff x.1).continuous.tendsto _
    exact congrArg (fun u : Germ (𝓝 (d.coord w)) ℂ => u.compTendsto (D.F x.1) T) ha
  have ex : ∃ a' : germRing w.val.val, a'.val = (g : Germ (𝓝 w.val.val) ℂ) := by
    rw [← c w]
    exact ⟨a,ha⟩
  obtain ⟨a',ha'⟩ := ex
  refine ⟨r,hr,?_⟩
  change pr (line ι) y.val r = analyticPullback (upstairs ι) (base D.ana) D.map D.pull
    y.val (d.proj w a)
  rw [P w g a' ha' a ha]
  apply inj (line ι) y.val
  erw [view_pr,pullView,view_pr]
  unfold restrictG
  dsimp only [RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [hr,ha']
  apply Germ.coe_eq.mpr
  filter_upwards [near y.val] with z hz
  exact congrArg g (congrArg (fun i => (D.f (i,z.2)).val) (hz.trans k).symm)

def morph : HolomorphicMorphism (upstairs ι) (base D.ana) where
  map := D.map
  pull := D.pull
  scalar _ _ := Subtype.ext rfl
  localMap := D.pullUnit
  representative x := ⟨1,2,upChart x.1,(D.represented x).choose,rfl,
    (D.represented x).choose_spec⟩

omit [DiscreteTopology ι] in
lemma invCont (z : S) (hn : z.val ≠ 0) : ContinuousAt D.inv z := by
  obtain ⟨i,g,d,e⟩ := D.inverse z hn
  have h : D.inv =ᶠ[𝓝 z] (fun y => (i,g y.val)) :=
    (continuous_subtype_val.continuousAt.eventually e).mono fun y hy => hy y.property
  exact (continuousAt_const.prodMk (d.self_of_nhds.continuousAt.comp
    continuous_subtype_val.continuousAt)).congr h.symm

omit [DiscreteTopology ι] in
lemma regular (z : S) (hn : z.val ≠ 0) : RegularPoint (base D.ana) z := by
  obtain ⟨e,m,c,_⟩ := planeChart D.ana z
  obtain ⟨i,g,d,h⟩ := D.inverse z hn
  let G : Cn 2 → Cn 1 := fun w _ => g w
  let x : e.domain := ⟨z,m⟩
  have a : e.coord x = z.val := c x
  have b : D.f (i,g z.val) = z := by rw [← h.self_of_nhds z.property,D.right]
  have t : Tendsto (fun u : Cn 1 => D.f (i,u 0)) (𝓝 (G z.val)) (𝓝 z) := by
    have l : Continuous (fun u : Cn 1 => D.f (i,u 0)) :=
      D.cont.comp (continuous_const.prodMk (continuous_apply _))
    simpa only [show D.f (i,G z.val 0) = z from b] using l.tendsto (G z.val)
  apply Singular.makeRegular (A := base D.ana) e reducedQuotientIff (reduced (coord S)) x
    (k := 1)
  rw [a]
  apply Singular.regOfLocal (Z := range e.coord) (x := z.val) (F := G) (q := D.F i) ⟨x,a⟩
  · filter_upwards [d,h] with w dw hw
    refine ⟨differentiableAt_pi.mpr (fun _ => dw),?_⟩
    rintro ⟨y,rfl⟩
    rw [c] at hw ⊢
    exact congrArg Subtype.val ((congrArg D.f (hw y.val.property).symm).trans (D.right y.val))
  have r : Tendsto (D.F i) (𝓝 (G z.val)) (𝓝 z.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp t
  filter_upwards [t.eventually (e.domain.isOpen.eventually_mem m),r.eventually h,
    r.eventually (isOpen_ne.eventually_mem hn)] with u hu he ne
  refine ⟨D.diff i u,⟨⟨D.f (i,u 0),hu⟩,c _⟩,?_⟩
  have j := congrArg Prod.snd ((he (D.f (i,u 0)).property).symm.trans (D.left (i,u 0) ne))
  exact funext fun k => j.trans (congrArg u (Subsingleton.elim 0 k))

lemma finite [Finite ι] : FiniteHolomorphic D.morph := by
  constructor
  · intro K h
    obtain ⟨R,b⟩ := h.exists_bound_of_continuousOn (f := fun z : S => z.val)
      continuous_subtype_val.continuousOn
    obtain ⟨M,l⟩ := D.bound R
    apply ((isCompact_univ (X := ι)).prod (isCompact_closedBall (0 : ℂ) M)).of_isClosed_subset
      (h.isClosed.preimage D.cont)
    intro x hx
    exact ⟨trivial,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact l x (b _ hx))⟩
  intro z
  change Set.Finite {x | D.f x = z}
  by_cases hz : z.val = 0
  · apply (Set.finite_range fun i : ι => (i,(0 : ℂ))).subset
    intro x hx
    have e : x.2 = 0 := (D.zero x).mp ((congrArg Subtype.val hx).trans hz)
    exact ⟨x.1,Prod.ext rfl e.symm⟩
  apply (Set.finite_singleton (D.inv z)).subset
  intro x hx
  change D.f x = z at hx
  subst z
  exact (D.left x hz).symm

lemma sectionsBij (U : Opens (TopCat.of S)) (nz : ∀ z ∈ U, z.val ≠ 0) :
    Function.Bijective (D.pull.hom.app (op U)) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext z
    obtain ⟨x,hx⟩ : ∃ x, D.f x = z.val := ⟨_,D.right _⟩
    rcases z with ⟨z,hz⟩
    dsimp at hx
    subst z
    exact congrArg (fun a : sec (line ι) ((Opens.map D.map).obj U) => a.val ⟨x,hz⟩) h
  intro s
  let V := (Opens.map D.map).obj U
  let j : U → V := fun z => ⟨D.inv z.val,show D.f (D.inv z.val) ∈ U by rw [D.right]; exact z.property⟩
  let t : U → ℂ := fun z => (s : sec (line ι) V).val (j z)
  have ht : t ∈ sec (coord S) U := by
    intro z
    obtain ⟨i,g,d,h⟩ := D.inverse z.val (nz _ z.property)
    obtain ⟨a,m,e⟩ := (s : sec (line ι) V).property (j z)
    let G : Cn 2 → Cn 1 := fun w _ => g w
    have k : G z.val.val ∈ a.V := by
      change line ι (D.inv z.val) ∈ a.V at m
      rw [h.self_of_nhds z.val.property] at m
      exact m
    have dg : ∀ᶠ w in 𝓝 z.val.val, DifferentiableAt ℂ G w :=
      d.mono fun _ dw => differentiableAt_pi.mpr fun _ => dw
    obtain ⟨W,l,o,b⟩ := mem_nhds_iff.mp (dg.and
      (dg.self_of_nhds.continuousAt.eventually (a.V.isOpen.eventually_mem k)))
    refine ⟨⟨⟨W,o⟩,a.f ∘ G,(holomorphicIff o).mpr ((powerDifferentiable a.H).comp
      (fun _ u => (l u).1.differentiableWithinAt) (fun _ u => (l u).2))⟩,b,?_⟩
    filter_upwards [(D.invCont z.val (nz _ z.property)).eventually e,
      continuous_subtype_val.continuousAt.eventually h] with y ey hy u
    exact (ey (j ⟨y,u⟩).property).trans (congrArg (fun x => a.f (line ι x)) (hy y.property))
  refine ⟨⟨t,ht⟩,Subtype.ext (funext fun x : V => ?_)⟩
  exact congrArg (s : sec (line ι) V).val (Subtype.ext (D.left x.val (nz _ x.property)))

lemma result [Finite ι] (N : Expected.finiteNormalization.{0})
    (bad : ∀ z : S, z.val = 0 → ¬ NormalAt (base D.ana) z)
    (P : ι → ℂ → Cn 2) (eq : ∀ x, (D.f x).val = P x.1 x.2) :
    exampleType S ι P := by
  have reg (z : S) : RegularPoint (base D.ana) z ↔ z.val ≠ 0 :=
    ⟨fun h e => bad z e (regNormal h),D.regular z⟩
  have norm : IsNormalization D.morph := by
    refine ⟨reduced (coord S),⟨reduced (line ι),fun x =>
      regNormal ⟨1,upChart x.1,rfl,rfl⟩⟩,D.finite,fun z => ⟨_,D.right z⟩,
      ⟨?_,fun U h => D.sectionsBij U (fun z hz => (reg z).mp (h hz))⟩,?_⟩
    · let R := regularLocus (base D.ana)
      let T := {x : ι × ℂ // D.f x ∈ R}
      let j : R → T := fun z => ⟨D.inv z.val,by rw [D.right]; exact z.property⟩
      apply isHomeomorph_iff_exists_inverse.mpr
      refine ⟨(D.cont.comp continuous_subtype_val).subtype_mk _,j,?_,?_,?_⟩
      · intro x
        exact Subtype.ext (D.left x.val ((reg _).mp x.property))
      · intro z
        exact Subtype.ext (D.right z.val)
      apply Continuous.subtype_mk
      exact continuous_iff_continuousAt.mpr fun z =>
        (D.invCont z.val ((reg _).mp z.property)).comp continuous_subtype_val.continuousAt
    · apply (dense_univ.prod (dense_compl_singleton (0 : ℂ))).mono
      intro x hx
      exact (reg (D.f x)).mpr (mt (D.zero x).mp hx.2)
  refine ⟨base D.ana,upstairs ι,D.morph,?_,fun x => ⟨upChart x.1,rfl,rfl,fun _ => rfl⟩,
    eq,reg,bad,norm,fun g hg => N.2.1 _ g norm hg⟩
  intro x
  obtain ⟨e,m,b,_⟩ := planeChart D.ana x
  exact ⟨e,m,b⟩

end Family

lemma analyticEq (f : Cn 2 → ℂ) (d : Differentiable ℂ f) (h : ∀ z, z ∈ S ↔ f z = 0) :
    IsAnalyticSubset univ S :=
  ⟨isOpen_univ,subset_univ _,fun _ _ => ⟨univ,isOpen_univ,trivial,subset_univ _,1,
    fun _ => f,fun _ => (holomorphicIff isOpen_univ).mpr d.differentiableOn,
    fun z _ => ⟨fun m _ => (h z).mp m,fun b => (h z).mpr (b 0)⟩⟩⟩

lemma param_mem (t : ℂ) : param t ∈ cusp := by
  simp [param,cusp]
  ring

lemma param_inv (z : cusp) : param (z.val 1 / z.val 0) = z.val := by
  have h : z.val 1 ^ 2 = z.val 0 ^ 3 := z.property
  by_cases k : z.val 0 = 0
  · have e : z.val 1 = 0 := by simpa [k] using h
    ext i; fin_cases i <;> simp [param,k,e]
  have a : (z.val 1 / z.val 0) ^ 2 = z.val 0 := by
    rw [div_pow,h]; field_simp
  have b : (z.val 1 / z.val 0) ^ 3 = z.val 1 := by
    rw [pow_succ,a]; field_simp
  ext i; fin_cases i <;> simp [param,a,b]

def cuspFam : Family cusp Unit where
  ana := analyticEq (fun z => z 1 ^ 2 - z 0 ^ 3) (by fun_prop) (fun _ => sub_eq_zero.symm)
  f x := ⟨param x.2,param_mem _⟩
  cont := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp [param] <;> fun_prop
  diff _ := by
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp [param] <;> fun_prop
  inv z := ((),z.val 1 / z.val 0)
  right z := Subtype.ext (param_inv z)
  left x h := by
    have k : x.2 ≠ 0 := fun e => h (by ext i; fin_cases i <;> simp [param,e])
    apply Prod.ext (Subsingleton.elim _ _)
    change x.2 ^ 3 / x.2 ^ 2 = x.2
    field_simp
  inverse z hn := by
    have k : z.val 0 ≠ 0 := fun e => hn (by rw [← param_inv z,e]; ext i; fin_cases i <;> simp [param])
    refine ⟨(),fun w => w 1 / w 0,?_,Eventually.of_forall fun _ _ => rfl⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne k] with w hw
    simp only [div_eq_mul_inv]
    have a : DifferentiableAt ℂ (fun a : Cn 2 => a 0) w := by fun_prop
    exact (show DifferentiableAt ℂ (fun a : Cn 2 => a 1) w by fun_prop).mul (a.inv (show w 0 ≠ 0 from hw))
  zero x := by
    constructor
    · intro h
      simpa [param] using congrFun (show param x.2 = 0 from h) 0
    intro h; ext i; fin_cases i <;> simp [param,h]
  bound R := by
    refine ⟨R+1,fun x h => ?_⟩
    have e : ‖x.2 ^ 2‖ ≤ R := (norm_le_pi_norm (param x.2) 0).trans h
    rw [norm_pow] at e
    nlinarith [sq_nonneg (‖x.2‖ - 1)]

lemma axes_mem (b : Bool) (t : ℂ) : axes b t ∈ node := by
  cases b <;> simp [axes,node]

def nodeFam : Family node Bool where
  ana := analyticEq (fun z => z 0 * z 1) (by fun_prop) (fun _ => Iff.rfl)
  f x := ⟨axes x.1 x.2,axes_mem _ _⟩
  cont := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases b <;> fin_cases i <;> simp [axes] <;> fun_prop
  diff b := by
    apply differentiable_pi.mpr
    intro i
    cases b <;> fin_cases i <;> simp [axes] <;> fun_prop
  inv z := if z.val 0 = 0 then (false,z.val 1) else (true,z.val 0)
  right z := by
    apply Subtype.ext
    have h : z.val 0 * z.val 1 = 0 := z.property
    by_cases k : z.val 0 = 0
    · ext i; fin_cases i <;> simp [axes,k]
    have a := (mul_eq_zero.mp h).resolve_left k
    ext i; fin_cases i <;> simp [axes,k,a]
  left x h := by
    rcases x with ⟨b,t⟩
    have k : t ≠ 0 := fun e => h (by cases b <;> ext i <;> fin_cases i <;> simp [axes,e])
    cases b <;> simp [axes,k]
  inverse z hn := by
    by_cases k : z.val 0 = 0
    · have a : z.val 1 ≠ 0 := fun b => hn (by ext i; fin_cases i <;> simp [k,b])
      refine ⟨false,fun w => w 1,Eventually.of_forall (fun _ => by fun_prop),?_⟩
      filter_upwards [(continuous_apply 1).continuousAt.eventually_ne a] with w hw m
      exact ite_eq_left ((mul_eq_zero.mp (show w 0 * w 1 = 0 from m)).resolve_right hw)
    refine ⟨true,fun w => w 0,Eventually.of_forall (fun _ => by fun_prop),?_⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne k] with w hw _
    exact ite_eq_right hw
  zero x := by
    rcases x with ⟨b,t⟩
    change axes b t = 0 ↔ t = 0
    constructor
    · intro h
      cases b
      · exact congrFun h 1
      · exact congrFun h 0
    intro h; cases b <;> ext i <;> fin_cases i <;> simp [axes,h]
  bound R := by
    refine ⟨R,?_⟩
    rintro ⟨b,t⟩ h
    cases b
    · exact (norm_le_pi_norm (axes false t) 1).trans h
    · exact (norm_le_pi_norm (axes true t) 0).trans h

variable (H : IsAnalyticSubset univ S) (z : S)

def axisGerm (j : Fin 2) : LocalAnalyticRing (base H) z :=
  pr (coord S) z (ambientGerm (fun w => w j) isOpen_univ
    ((holomorphicIff isOpen_univ).mpr (by fun_prop)) _ trivial)

def evalSt : LocalAnalyticRing (base H) z →+* Germ (𝓝 z) ℂ := viewSt (coord S) z

lemma eval_axis (j : Fin 2) :
    evalSt H z (axisGerm H z j) = ((fun w : S => w.val j) : Germ (𝓝 z) ℂ) :=
  view_pr (coord S) z _

lemma axis_ne (j : Fin 2) (γ : ℂ → S) (t : Tendsto γ (𝓝 0) (𝓝 z))
    (h : ∀ u, (γ u).val j = u) : axisGerm H z j ≠ 0 := by
  intro e
  have eq := (eval_axis H z j).symm.trans ((congrArg (evalSt H z) e).trans (map_zero _))
  have l : ∀ᶠ w in 𝓝 z, w.val j = 0 := Germ.coe_eq.mp eq
  obtain ⟨u,hu,ne⟩ := ((t.mono_left nhdsWithin_le_nhds |>.eventually l).and
    (self_mem_nhdsWithin : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0)).exists
  exact ne ((h u).symm.trans hu)

lemma nodeBad (x : node) (h : x.val = 0) : ¬ NormalAt (base nodeFam.ana) x := by
  rintro ⟨dom,_⟩
  let γ := fun b t => (⟨axes b t,axes_mem b t⟩ : node)
  have t (b) : Tendsto (γ b) (𝓝 0) (𝓝 x) := by
    have q : γ b 0 = x := by
      apply Subtype.ext
      rw [h]
      cases b <;> ext i <;> fin_cases i <;> simp [γ,axes]
    have c : Continuous (γ b) := nodeFam.cont.comp (continuous_const.prodMk continuous_id)
    simpa [q] using c.tendsto 0
  have e : axisGerm nodeFam.ana x 0 * axisGerm nodeFam.ana x 1 = 0 := by
    apply (show Function.Injective (evalSt nodeFam.ana x) from inj (coord node) x)
    rw [map_mul,eval_axis,eval_axis,map_zero]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun y => y.property)
  exact (mul_ne_zero (axis_ne nodeFam.ana x 0 _ (t true) (fun _ => rfl))
    (axis_ne nodeFam.ana x 1 _ (t false) (fun _ => rfl))) e

/-- A restriction of an ambient germ has no linear term after substitution. -/
lemma param_deriv (g : Cn 2 → ℂ) (d : DifferentiableAt ℂ g (param 0)) :
    HasDerivAt (g ∘ param) 0 0 := by
  have e : HasDerivAt param 0 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [param] using! (hasDerivAt_id' (0 : ℂ)).pow 2
    · simpa [param] using! (hasDerivAt_id' (0 : ℂ)).pow 3
  simpa using d.hasFDerivAt.comp_hasDerivAt 0 e

/-- In a normal local domain the relation forces x to divide y. The resulting
quotient would pull back to the parameter, contradicting the derivative calculation. -/
lemma cuspBad (x : cusp) (h : x.val = 0) : ¬ NormalAt (base cuspFam.ana) x := by
  rintro ⟨dom,ic⟩
  let H := cuspFam.ana
  let a := axisGerm H x 0
  let b := axisGerm H x 1
  have rel : b ^ 2 = a ^ 3 := by
    apply (show Function.Injective (evalSt H x) from inj (coord cusp) x)
    unfold a b
    rw [map_pow,map_pow,eval_axis,eval_axis]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun y => y.property)
  have dvd : a ∣ b := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ⟨a,rel.trans (pow_succ _ _)⟩
  obtain ⟨u,hu⟩ := dvd
  obtain ⟨v,rfl⟩ := onto (coord cusp) x u
  obtain ⟨g,m,rfl⟩ := Model.repExists v
  have eq := congrArg (evalSt H x) hu
  unfold a b at eq
  rw [map_mul,eval_axis,eval_axis] at eq
  have E : evalSt H x (pr (coord cusp) x (Model.atPoint g _ m)) =
      ((fun w : cusp => g.f w.val) : Germ (𝓝 x) ℂ) := view_pr (coord cusp) x _
  rw [E] at eq
  have l : ∀ᶠ w in 𝓝 x, w.val 1 = w.val 0 * g.f w.val := Germ.coe_eq.mp eq
  let γ := fun t => (⟨param t,param_mem t⟩ : cusp)
  have q : γ 0 = x := by
    apply Subtype.ext
    rw [h]
    ext i; fin_cases i <;> simp [γ,param]
  have c : Continuous γ := cuspFam.cont.comp ((show Continuous (fun _ : ℂ => ()) from continuous_const).prodMk continuous_id)
  have t : Tendsto γ (𝓝 0) (𝓝 x) := q ▸ c.tendsto 0
  have gm : param 0 ∈ g.V := by rw [show param 0 = x.val from congrArg Subtype.val q]; exact m
  have d := param_deriv g.f ((powerDifferentiable g.H).differentiableAt (g.V.isOpen.mem_nhds gm))
  have e : g.f ∘ param =ᶠ[𝓝[≠] 0] (fun t => t) := by
    filter_upwards [(t.mono_left nhdsWithin_le_nhds).eventually l,self_mem_nhdsWithin] with y hy ny
    change y ^ 3 = y ^ 2 * g.f (param y) at hy
    rw [pow_succ] at hy
    exact (mul_left_cancel₀ (pow_ne_zero 2 (show y ≠ 0 from ny)) hy).symm
  have w := (d.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_id).mp e
  exact zero_ne_one (d.unique ((hasDerivAt_id' (0 : ℂ)).congr_of_eventuallyEq w))

end PlaneCurve
open PlaneCurve

theorem normalizationExamples_conditional (N : Expected.finiteNormalization.{0}) :
    Expected.normalizationExamples :=
  ⟨cuspFam.result N cuspBad _ (fun _ => rfl),
    nodeFam.result N nodeBad _ (fun _ => rfl),coneRegularity,coneNormal⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«normalizationExamples» : _root_.«FourVolumes».«AN05».«Expected».«normalizationExamples» :=
  @_root_.«FourVolumes».«AN05».«normalizationExamples_conditional» (@_root_.«FourVolumes».«AN05».«finiteNormalization».{0})
