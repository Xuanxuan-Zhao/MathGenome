import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.HomotopyOperator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Analysis.Calculus.MeanValue
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ComplexForms
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SheafInjectives

noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Set
open scoped ContDiff Topology
universe u
namespace JointExpansions.AN19
open FormsSpec
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type u} [AddCommGroup V] [Module ℂ V] {k : ℕ} {U : Opens E}

/-- A single finite list of basis directions suffices locally along a whole
homotopy, including the endpoints. -/
theorem finiteAlongHomotopy {a : Raw E V k} (ha : admissible U a)
    {H : ℝ × E → E} (hc : ContinuousOn H (Icc 0 1 ×ˢ (U : Set E)))
    (hm : MapsTo H (Icc 0 1 ×ˢ (U : Set E)) U) {x : E} (hx : x ∈ U) :
    ∃ s : Set (Ix V), s.Finite ∧
      ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i ∉ s, a i (H (t,y)) = 0 := by
  apply (isCompact_Icc (a := (0 : ℝ)) (b := 1)).induction_on
    (p := fun T => ∃ s : Set (Ix V), s.Finite ∧
      ∀ᶠ y in 𝓝 x, ∀ t ∈ T, ∀ i ∉ s, a i (H (t,y)) = 0)
  · exact ⟨∅, finite_empty, Eventually.of_forall fun _ _ ht => False.elim ht⟩
  · rintro S T h ⟨s,hs,e⟩
    exact ⟨s,hs,e.mono fun y hy t ht => hy t (h ht)⟩
  · rintro S T ⟨s,hs,e⟩ ⟨r,hr,f⟩
    refine ⟨s ∪ r,hs.union hr,(e.and f).mono ?_⟩
    rintro y ⟨hy,gy⟩ t (ht|ht) i hi
    · exact hy t ht i (fun h => hi (.inl h))
    · exact gy t ht i (fun h => hi (.inr h))
  · intro t ht
    obtain ⟨s,hs,e⟩ := ha.2 _ (hm (show (t,x) ∈ _ from ⟨ht,hx⟩))
    have ev := (hc (t,x) ⟨ht,hx⟩).eventually e
    rw [nhdsWithin_prod_eq, U.isOpen.nhdsWithin_eq hx] at ev
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp ev
    exact ⟨A,hA,s,hs,mem_of_superset hB fun y hy t' ht' =>
      hAB (show (t',y) ∈ A ×ˢ B from ⟨ht',hy⟩)⟩

namespace FormsSpec.Model
attribute [local instance] FormsSpec.vecFiltered
variable (M : Model E V)

theorem squareZero (k : ℕ) : M.d k ≫ M.d (k+1) = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  obtain ⟨U⟩ := W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (M.d (k+1)).hom.app (op U) ((M.d k).hom.app (op U) a) = 0
  obtain ⟨b,hb,he⟩ := (M.forms k U _).mp ⟨a,rfl⟩
  apply M.faithful
  rw [map_zero]
  funext i x
  rw [M.deriv _ _ _ (fun j => extDeriv (b j)) (fun j y => (M.deriv k U a b he j y).symm)]
  exact extDeriv_extDeriv_apply ((hb.1 i).contDiffAt (U.isOpen.mem_nhds x.property)) (by simp)

theorem inc_injective (U : Opens E) :
    Function.Injective (M.inc.hom.app (op U)) := by
  intro a b h
  apply M.inj
  funext x
  apply (Module.Free.chooseBasis ℂ V).repr.injective
  ext i
  rw [← M.augment U a i x Fin.elim0, ← M.augment U b i x Fin.elim0, h]

theorem inc_mono : Mono M.inc where
  right_cancellation {Z} f g h := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    obtain ⟨U⟩ := W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply M.inc_injective U
    exact congrArg (fun t : Z ⟶ M.Ω 0 => t.hom.app (op U) a) h

theorem constantSection (U : Opens E) (v : V) :
    ∃! a : Sec M.C U, ∀ x, M.val U a x = v := by
  obtain ⟨a,ha⟩ := (M.image U (fun _ => v)).mpr (IsLocallyConstant.const v)
  exact ⟨a,congrFun ha,fun b hb => M.inj U ((funext hb).trans ha.symm)⟩

theorem section_constant (h : contracts U) (a : Sec M.C U) :
    ∃ v, ∀ x, M.val U a x = v := by
  obtain ⟨p,hp,H,hH,hm,he⟩ := h
  refine ⟨M.val U a ⟨p,hp⟩, fun x => ?_⟩
  let f : Icc (0 : ℝ) 1 → U := fun t => ⟨H (t,x),hm ⟨t.property,x.property⟩⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    exact hH.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun t => ⟨t.property,x.property⟩
  have hl := (M.image U _).mp ⟨a,rfl⟩
  have e := (hl.comp_continuous cf).apply_eq_of_preconnectedSpace
    (⟨1,by simp⟩ : Icc (0 : ℝ) 1) ⟨0,by simp⟩
  change M.val U a (f _) = M.val U a (f _) at e
  exact (congrArg (M.val U a) (Subtype.ext (he x x.property).2)).symm.trans
    (e.trans (congrArg (M.val U a) (Subtype.ext (he x x.property).1)))

theorem vanishes_of_exact (hc : comparison M U)
    (he : ∀ k (a : Sec (M.Ω (k+1)) U), (M.d (k+1)).hom.app (op U) a = 0 →
      ∃ b, (M.d k).hom.app (op U) b = a) : vanishes M.C U := by
  intro I k a ha
  obtain ⟨e⟩ := hc I k
  let z : LinearMap.ker ((I.cocomplex.d (k+1) (k+2)).hom.app (op U)).hom := ⟨a,ha⟩
  have hz : (Submodule.Quotient.mk z : cohom ((I.cocomplex.d k (k+1)).hom.app (op U)).hom
      ((I.cocomplex.d (k+1) (k+2)).hom.app (op U)).hom) = 0 := by
    obtain ⟨y,hy⟩ := e.surjective (Submodule.Quotient.mk z)
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← hy, ← map_zero e]
    exact congrArg e ((Submodule.Quotient.mk_eq_zero _).mpr (he k b.val b.property))
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

theorem inc_closed (U : Opens E) (a : Sec M.C U) :
    (M.d 0).hom.app (op U) (M.inc.hom.app (op U) a) = 0 := by
  obtain ⟨b,_,hb⟩ := (M.forms 0 U _).mp ⟨M.inc.hom.app (op U) a,rfl⟩
  apply M.faithful
  rw [map_zero]
  funext i x
  rw [M.deriv _ _ _ b hb]
  have hl := (M.image U _).mp ⟨a,rfl⟩
  have ho := U.isOpen.isOpenMap_subtype_val (M.val U a ⁻¹' {M.val U a x}) (hl _)
  have e : b i =ᶠ[𝓝 (x : E)] Function.const E (b i x) := by
    refine (ho.eventually_mem (show (x : E) ∈ _ from ⟨x,rfl,rfl⟩)).mono ?_
    rintro _ ⟨y,hy,rfl⟩
    change M.val U a y = M.val U a x at hy
    ext v
    simp only [Function.const_apply,hb,M.augment,hy]
  ext v
  simp [extDeriv,e.fderiv_eq,fderiv_const,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem derivative_zero (b : E → Alt E 0) (x : E) (h : extDeriv b x = 0) :
    fderiv ℝ b x = 0 := by
  ext v w
  have e := congrArg (fun f : Alt E 1 => f (fun _ => v)) h
  rw [show w = (0 : Fin 1).removeNth (fun _ => v) from Subsingleton.elim _ _]
  simpa [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply] using e

theorem exact_zero (U : Opens E) (a : Sec (M.Ω 0) U)
    (ha : (M.d 0).hom.app (op U) a = 0) : ∃ b, M.inc.hom.app (op U) b = a := by
  obtain ⟨b,hb,he⟩ := (M.forms 0 U _).mp ⟨a,rfl⟩
  have hd (i : Ix V) (x : E) (hx : x ∈ U) : fderiv ℝ (b i) x = 0 := by
    apply derivative_zero
    have e := M.deriv 0 U a b he i ⟨x,hx⟩
    rw [ha,map_zero] at e
    exact e.symm
  let g (x : U) (i : Ix V) := b i x Fin.elim0
  have hg (x : U) : (Function.support (g x)).Finite := by
    obtain ⟨s,hs,es⟩ := hb.2 _ x.property
    apply hs.subset
    intro i hi
    by_contra hn
    exact hi (by simp [g,es.self_of_nhds i hn])
  let f (x : U) := (Module.Free.chooseBasis ℂ V).repr.symm (Finsupp.ofSupportFinite (g x) (hg x))
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp U.isOpen _ x.property
    refine ((continuous_subtype_val.tendsto x).eventually
      (Metric.ball_mem_nhds _ hr)).mono fun y hy => ?_
    have eq (i : Ix V) : b i y = b i x := by
      apply (convex_ball (x : E) r).is_const_of_fderivWithin_eq_zero
        (((hb.1 i).differentiableOn (by simp)).mono hs) _ hy (Metric.mem_ball_self hr)
      intro z hz
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz,hd i z (hs hz)]
    apply congrArg (Module.Free.chooseBasis ℂ V).repr.symm
    ext i
    exact congrArg (fun t : Alt E 0 => t Fin.elim0) (eq i)
  obtain ⟨c,hc⟩ := (M.image U f).mpr hf
  refine ⟨c,M.faithful 0 U ?_⟩
  funext i x
  ext v
  rw [M.augment,hc,← he,show v = Fin.elim0 from Subsingleton.elim _ _]
  simp [f,g]

theorem ball_contracts (p : E) {r : ℝ} (hr : 0 < r) :
    contracts (⟨Metric.ball p r,Metric.isOpen_ball⟩ : Opens E) := by
  refine ⟨p,Metric.mem_ball_self hr,fun z => (1-z.1) • p + z.1 • z.2,?_,?_,?_⟩
  · exact ((contDiff_const.sub contDiff_fst).smul contDiff_const |>.add
      (contDiff_fst.smul contDiff_snd)).contDiffOn
  · intro z hz
    exact convex_ball p r (Metric.mem_ball_self hr) hz.2 (sub_nonneg.mpr hz.1.2)
      hz.1.1 (sub_add_cancel _ _)
  · intro x _
    simp

def positiveExact (U : Opens E) : Prop :=
  ∀ k (a : Sec (M.Ω (k+1)) U), (M.d (k+1)).hom.app (op U) a = 0 →
    ∃ b, (M.d k).hom.app (op U) b = a

theorem resolution_of_contractions
    (hp : ∀ W : Opens E, contracts W → M.positiveExact W) : resolution M := by
  refine ⟨M.inc_mono,?_,M.squareZero,?_,?_⟩
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    exact ModuleCat.hom_ext (LinearMap.ext (M.inc_closed W.unop))
  · exact fun W a => ⟨M.exact_zero W a,by rintro ⟨b,rfl⟩; exact M.inc_closed W b⟩
  · intro j W a ha x hx
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp W.isOpen _ hx
    let B : Opens E := ⟨Metric.ball x r,Metric.isOpen_ball⟩
    have i : B ≤ W := hs
    refine ⟨B,i,Metric.mem_ball_self hr,hp B (ball_contracts x hr) j _ ?_⟩
    have e := (M.d (j+1)).hom.naturality (homOfLE i).op
    change (((M.Ω (j+1)).obj.map (homOfLE i).op ≫ (M.d (j+1)).hom.app (op B))) a = 0
    rw [e,ModuleCat.comp_apply,ha,map_zero]

theorem calculate (hc : comparison M U) (h : contracts U) (he : M.positiveExact U) :
    contractibleCalculation M U :=
  ⟨M.vanishes_of_exact hc he,M.constantSection U,M.section_constant h,he⟩

end FormsSpec.Model

namespace LocalSections
attribute [local instance] FormsSpec.vecFiltered
variable {A : Type u} [AddCommGroup A] [Module ℂ A]

structure Rule (E : Type u) [NormedAddCommGroup E] (A : Type u)
    [AddCommGroup A] [Module ℂ A] where
  space : E → Submodule ℂ (E → A)
  local_mem : ∀ {x} {f g : E → A}, f =ᶠ[𝓝 x] g → f ∈ space x → g ∈ space x

def prolong (f : U → A) (x : E) : A := by
  classical
  exact if h : x ∈ U then f ⟨x,h⟩ else 0

omit [NormedSpace ℝ E] [Module ℂ A] in
@[simp] theorem prolong_apply (f : U → A) (x : E) (h : x ∈ U) :
    prolong f x = f ⟨x,h⟩ := by simp [prolong,h]

variable (R : Rule E A)

def sections (U : Opens E) : Submodule ℂ (U → A) where
  carrier := {f | ∀ x ∈ U, prolong f ∈ R.space x}
  zero_mem' x hx := R.local_mem (f := 0)
    ((U.isOpen.eventually_mem hx).mono fun y hy => (prolong_apply 0 y hy).symm)
    (Submodule.zero_mem _)
  add_mem' {f g} hf hg x hx := R.local_mem (f := prolong f + prolong g)
    ((U.isOpen.eventually_mem hx).mono fun y hy => by change y ∈ U at hy; simp [prolong,hy])
    (Submodule.add_mem _ (hf x hx) (hg x hx))
  smul_mem' c f hf x hx := R.local_mem (f := c • prolong f)
    ((U.isOpen.eventually_mem hx).mono fun y hy => by change y ∈ U at hy; simp [prolong,hy])
    (Submodule.smul_mem _ c (hf x hx))

def restrict {W : Opens E} (h : W ≤ U) : sections R U →ₗ[ℂ] sections R W where
  toFun f := ⟨fun x => f.val ⟨x,h x.property⟩,fun x hx =>
    R.local_mem ((W.isOpen.eventually_mem hx).mono fun y hy => by
      change y ∈ W at hy; simp [prolong,hy,h hy]) (f.property x (h hx))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def presheaf : TopCat.Presheaf (ModuleCat.{u} ℂ) (Space E) where
  obj W := ModuleCat.of ℂ (sections R W.unop)
  map h := ModuleCat.ofHom (restrict R (leOfHom h.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : VS E := by
  refine ⟨presheaf R,(TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro ι W a ha
  have cover (x : ↥(iSup W)) : ∃ i, x.val ∈ W i := Opens.mem_iSup.mp x.property
  choose j hj using cover
  let f (x : ↥(iSup W)) := (a (j x)).val ⟨x,hj x⟩
  have hf (i : ι) (x : E) (hx : x ∈ W i) :
      f ⟨x,le_iSup W i hx⟩ = (a i).val ⟨x,hx⟩ := by
    let y : ↥(iSup W) := ⟨x,le_iSup W i hx⟩
    exact congrArg (fun b : sections R (W (j y) ⊓ W i) => b.val ⟨x,hj y,hx⟩) (ha (j y) i)
  have mem : f ∈ sections R (iSup W) := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    refine R.local_mem ?_ ((a i).property x hi)
    exact ((W i).isOpen.eventually_mem hi).mono fun y hy => by
      rw [prolong_apply _ _ hy,prolong_apply _ _ (le_iSup W i hy),hf i y hy]
  refine ⟨⟨f,mem⟩,fun i => Subtype.ext (funext fun x => hf i x x.property),?_⟩
  intro b hb
  apply Subtype.ext
  funext x
  exact congrArg (fun c : sections R (W (j x)) => c.val ⟨x,hj x⟩) (hb (j x))

variable (E V)
def constants : Rule E V where
  space x := {
    carrier := {f | ∀ᶠ y in 𝓝 x, f y = f x}
    zero_mem' := Eventually.of_forall fun _ => rfl
    add_mem' := fun {_ _} hf hg => (Eventually.and hf hg).mono fun _ hy =>
      congrArg₂ (· + ·) hy.1 hy.2
    smul_mem' := fun c _ hf => Eventually.mono hf fun _ hy => congrArg (c • ·) hy }
  local_mem := fun h hf => ((Eventually.and hf h)).mono fun _ hy =>
    hy.2.symm.trans (hy.1.trans h.self_of_nhds)

abbrev Values (k : ℕ) := Ix V → Alt E k

def smooth (k : ℕ) : Rule E (Values E V k) where
  space x := {
    carrier := {f | (∀ i, ContDiffAt ℝ ∞ (fun y => f y i) x) ∧
      ∃ s : Set (Ix V), s.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ i ∉ s, f y i = 0}
    zero_mem' := ⟨fun _ => contDiffAt_const,∅,finite_empty,Eventually.of_forall fun _ _ _ => rfl⟩
    add_mem' := by
      rintro f g ⟨hf,s,hs,e⟩ ⟨hg,t,ht,d⟩
      refine ⟨fun i => (hf i).add (hg i),s ∪ t,hs.union ht,(e.and d).mono ?_⟩
      intro y hy i hi
      exact (congrArg₂ (· + ·) (hy.1 i fun h => hi (.inl h))
        (hy.2 i fun h => hi (.inr h))).trans (add_zero _)
    smul_mem' := by
      rintro c f ⟨hf,s,hs,e⟩
      exact ⟨fun i => (contDiffAt_const (c := c)).smul (hf i),s,hs,e.mono fun y hy i hi =>
        (congrArg (c • ·) (hy i hi)).trans (by ext; simp)⟩ }
  local_mem := by
    rintro x f g h ⟨hf,s,hs,e⟩
    exact ⟨fun i => (hf i).congr_of_eventuallyEq (h.symm.mono fun y hy => congrFun hy i),
      s,hs,(e.and h).mono fun y hy i hi => (congrFun hy.2 i).symm.trans (hy.1 i hi)⟩

variable {E V}
omit [NormedSpace ℝ E] in
theorem constants_iff (f : U → V) : f ∈ sections (constants E V) U ↔ IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  constructor
  · intro hf x
    have e : ∀ᶠ y in 𝓝 (x : E), prolong f y = prolong f x := hf x x.property
    exact ((continuous_subtype_val.tendsto x).eventually e).mono fun y hy => by
      rwa [prolong_apply f y y.property,prolong_apply f x x.property] at hy
  · intro hf x hx
    have ho := U.isOpen.isOpenMap_subtype_val.image_mem_nhds (hf ⟨x,hx⟩)
    refine Eventually.mono ho ?_
    rintro _ ⟨y,hy,rfl⟩
    rw [prolong_apply f y y.property,prolong_apply f x hx]
    exact hy

theorem smooth_iff (f : U → Values E V k) :
    f ∈ sections (smooth E V k) U ↔ admissible U (fun i y => prolong f y i) := by
  constructor
  · intro hf
    exact ⟨fun i x hx => ((hf x hx).1 i).contDiffWithinAt,fun x hx => (hf x hx).2⟩
  · intro hf x hx
    exact ⟨fun i => (hf.1 i).contDiffAt (U.isOpen.mem_nhds hx),hf.2 x hx⟩

variable {B : Type u} [AddCommGroup B] [Module ℂ B]
variable {R} {S : Rule E B}

structure Operator (R : Rule E A) (S : Rule E B) where
  D : (E → A) → E → B
  germ : ∀ {f g x}, f =ᶠ[𝓝 x] g → D f x = D g x
  maps : ∀ {x f}, f ∈ R.space x → D f ∈ S.space x
  add : ∀ {x f g}, f ∈ R.space x → g ∈ R.space x → D (f+g) x = D f x + D g x
  smul : ∀ c : ℂ, ∀ {x f}, f ∈ R.space x → D (c • f) x = c • D f x

variable (P : Operator R S)
def Operator.linear (U : Opens E) : sections R U →ₗ[ℂ] sections S U where
  toFun a := ⟨fun x => P.D (prolong a.val) x,fun x hx =>
    S.local_mem ((U.isOpen.eventually_mem hx).mono fun y hy => (prolong_apply (fun z : U => P.D (prolong a.val) z) y hy).symm)
      (P.maps (a.property x hx))⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    refine (P.germ ?_).trans (P.add (a.property x x.property) (b.property x x.property))
    exact (U.isOpen.eventually_mem x.property).mono fun y hy => by
      change y ∈ U at hy
      simp [prolong,hy]
  map_smul' c a := by
    apply Subtype.ext
    funext x
    refine (P.germ ?_).trans (P.smul c (a.property x x.property))
    exact (U.isOpen.eventually_mem x.property).mono fun y hy => by
      change y ∈ U at hy
      simp [prolong,hy]

def Operator.morphism : sheaf R ⟶ sheaf S := ⟨{
  app W := ModuleCat.ofHom (Operator.linear P W.unop)
  naturality := by
    rintro ⟨U⟩ ⟨W⟩ h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext x
    have i : W ≤ U := leOfHom h.unop
    change P.D (prolong (restrict R i a).val) x = P.D (prolong a.val) x
    apply P.germ
    exact (W.isOpen.eventually_mem x.property).mono fun y hy => by
      rw [prolong_apply _ _ hy,prolong_apply _ _ (i hy)]
      rfl
}⟩

open ContinuousAlternatingMap

variable (E V)
def exterior (k : ℕ) : Operator (smooth E V k) (smooth E V (k+1)) where
  D f x i := extDeriv (fun y => f y i) x
  germ h := funext fun i => (EventuallyEq.extDeriv (h.mono fun _ e => congrFun e i)).self_of_nhds
  maps := by
    rintro x f ⟨hf,s,hs,e⟩
    refine ⟨fun i => ?_,s,hs,e.eventually_nhds.mono ?_⟩
    · exact (alternatizeUncurryFinCLM ℝ E ℂ (n := k)).contDiff.contDiffAt.comp x
        ((hf i).fderiv_right (m := ∞) (by simp))
    · intro y hy i hi
      have hz : (fun z => f z i) =ᶠ[𝓝 y] Function.const E 0 := hy.mono fun z hz => hz i hi
      ext v
      simp [extDeriv,hz.fderiv_eq,alternatizeUncurryFin_apply]
  add := by
    intro x f g hf hg
    funext i
    exact extDeriv_add ((hf.1 i).differentiableAt (by simp)) ((hg.1 i).differentiableAt (by simp))
  smul := by
    intro c x f hf
    funext i
    change extDeriv (c • (fun y => f y i)) x = c • extDeriv (fun y => f y i) x
    rw [extDeriv,extDeriv,fderiv_const_smul ((hf.1 i).differentiableAt (by simp)),
      alternatizeUncurryFin_smul]

def includeConstants : Operator (constants E V) (smooth E V 0) where
  D f x i := constOfIsEmpty ℝ E (Fin 0) ((Module.Free.chooseBasis ℂ V).repr (f x) i)
  germ h := by rw [h.self_of_nhds]
  maps := by
    intro x f hf
    have e : ∀ᶠ y in 𝓝 x, f y = f x := hf
    let v := (Module.Free.chooseBasis ℂ V).repr (f x)
    refine ⟨fun i => ?_,Function.support v,v.hasFiniteSupport,e.mono ?_⟩
    · apply (contDiffAt_const (c := constOfIsEmpty ℝ E (Fin 0) (v i))).congr_of_eventuallyEq
      exact e.mono fun y hy => by simp only [hy,v]
    · intro y hy i hi
      simp only [hy]
      change constOfIsEmpty ℝ E (Fin 0) (v i) = 0
      ext
      simp [Function.notMem_support.mp hi]
  add := by intros; ext; simp
  smul := by intros; ext; simp

def model : Model E V where
  C := sheaf (constants E V)
  Ω k := sheaf (smooth E V k)
  d k := (exterior E V k).morphism
  inc := (includeConstants E V).morphism
  val U := (sections (constants E V) U).subtype
  inj _ := Subtype.val_injective
  image U f := by
    rw [← constants_iff]
    exact ⟨by rintro ⟨a,rfl⟩; exact a.property,fun h => ⟨⟨f,h⟩,rfl⟩⟩
  res _ _ _ := rfl
  coeff k U := {
    toFun a i x := a.val x i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  faithful k U := by
    intro a b h
    exact Subtype.ext (funext fun x => funext fun i => congrFun (congrFun h i) x)
  forms k U f := by
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,(smooth_iff a.val).mp a.property,fun i x =>
        congrFun (prolong_apply a.val x x.property) i⟩
    · rintro ⟨b,hb,he⟩
      let a : U → Values E V k := fun x i => f i x
      have ha : a ∈ sections (smooth E V k) U := by
        intro x hx
        refine (smooth E V k).local_mem (f := fun y i => b i y) ?_
          ⟨fun i => (hb.1 i).contDiffAt (U.isOpen.mem_nhds hx),hb.2 x hx⟩
        exact (U.isOpen.eventually_mem hx).mono fun y hy => by
          rw [prolong_apply a y hy]
          exact funext fun i => he i ⟨y,hy⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  restrict := by intros; rfl
  deriv k U a b h i x := by
    change extDeriv (fun y => prolong a.val y i) x = _
    have eq : (fun y => prolong a.val y i) =ᶠ[𝓝 (x : E)] b i := by
      exact (U.isOpen.eventually_mem x.property).mono fun y hy => by
        exact (congrFun (prolong_apply a.val y hy) i).trans (h i ⟨y,hy⟩).symm
    exact eq.extDeriv.self_of_nhds
  augment U a i x v := by
    change (Module.Free.chooseBasis ℂ V).repr (prolong a.val x) i = _
    rw [prolong_apply a.val x x.property]
    rfl

end LocalSections

/-- Scalar primitive with the support property of integration along H. -/
def scalarHomotopy (U : Opens E) : Prop :=
  ∀ (p : E), p ∈ U → ∀ (H : ℝ × E → E),
    ContDiffOn ℝ ∞ H (Icc 0 1 ×ˢ (U : Set E)) →
    MapsTo H (Icc 0 1 ×ˢ (U : Set E)) U →
    (∀ x ∈ U, H (0,x) = p ∧ H (1,x) = x) →
    ∀ (k : ℕ) (a : E → Alt E (k+1)), ContDiffOn ℝ ∞ a U →
    (∀ x ∈ U, extDeriv a x = 0) →
    ∃ b : E → Alt E k, ContDiffOn ℝ ∞ b U ∧ (∀ x ∈ U, extDeriv b x = a x) ∧
      ∀ x ∈ U, (∀ t ∈ Icc (0 : ℝ) 1, a (H (t,x)) = 0) → b x = 0

theorem FormsSpec.Model.positive_of_scalar (M : Model E V) (hs : scalarHomotopy U)
    (h : contracts U) : M.positiveExact U := by
  obtain ⟨p,hp,H,hH,hm,he⟩ := h
  intro j a ha
  obtain ⟨f,hf,ef⟩ := (M.forms (j+1) U _).mp ⟨a,rfl⟩
  have closed (i : Ix V) (x : E) (hx : x ∈ U) : extDeriv (f i) x = 0 := by
    have e := M.deriv (j+1) U a f ef i ⟨x,hx⟩
    rw [ha,map_zero] at e
    exact e.symm
  choose b hb db supp using fun i => hs p hp H hH hm he j (f i) (hf.1 i) (closed i)
  have adm : admissible (V := V) U b := by
    refine ⟨hb,?_⟩
    intro x hx
    obtain ⟨s,hfin,e⟩ := finiteAlongHomotopy hf hH.continuousOn hm hx
    exact ⟨s,hfin,(e.and (U.isOpen.eventually_mem hx)).mono fun y hy i hi =>
      supp i y hy.2 fun t ht => hy.1 t ht i hi⟩
  obtain ⟨c,hc⟩ := (M.forms j U (fun i x => b i x)).mpr ⟨b,adm,fun _ _ => rfl⟩
  refine ⟨c,M.faithful _ _ ?_⟩
  funext i x
  rw [M.deriv _ _ _ b (by rw [hc]; intros; rfl),db i x x.property,ef]

theorem deRham_of_scalar_and_comparison
    (hs : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (U : Opens E), scalarHomotopy U)
    (hc : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (V : Type u) [AddCommGroup V] [Module ℂ V] (U : Opens E),
      (∀ k, vanishes ((LocalSections.model E V).Ω k) U) ∧ comparison (LocalSections.model E V) U) :
    FormsSpec.deRham.{u} := by
  intro E _ _ _ V _ _
  let M := LocalSections.model E V
  have hp (U : Opens E) := M.positive_of_scalar (hs E U)
  refine ⟨M,M.resolution_of_contractions hp,fun U => ?_⟩
  obtain ⟨hv,hc'⟩ := hc E V U
  exact ⟨hv,hc',fun h => M.calculate hc' h (hp U h)⟩


namespace Cylinder
open ContinuousAlternatingMap MeasureTheory SmoothManifolds
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Cartan's identity for a constant vector, with complex coefficients. -/
theorem cartan {w : E → Alt E (k+1)} {x : E} (v : E)
    (hw : DifferentiableAt ℝ w x) :
    extDeriv (fun y => (w y).curryLeft v) x + (extDeriv w x).curryLeft v =
      fderiv ℝ w x v := by
  let C : Alt E (k+1) →L[ℝ] Alt E k :=
    (ContinuousLinearMap.apply ℝ _ v).comp (curryLeftLI (𝕜 := ℝ) (E := E)
      (F := ℂ) (n := k)).toContinuousLinearMap
  change extDeriv (C ∘ w) x + _ = _
  ext u
  have hr (i : Fin (k+1)) :
      i.succ.removeNth (Fin.cons v u : Fin (k+2) → E) =
        (Fin.cons v (i.removeNth u) : Fin (k+1) → E) :=
    Fin.cons_comp_succ_succAbove v u i
  rw [ContinuousAlternatingMap.add_apply,curryLeft_apply_apply,extDeriv,extDeriv,
    (C.hasFDerivAt.comp x hw.hasFDerivAt).fderiv,alternatizeUncurryFin_apply,
    alternatizeUncurryFin_apply]
  conv_lhs => arg 2; rw [Fin.sum_univ_succ]
  simp only [Fin.removeNth_zero,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,pow_succ,
    C,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    LinearIsometry.coe_toContinuousLinearMap,curryLeftLI_apply,curryLeft_apply_apply,
    Matrix.vecCons,Fin.tail_cons,Fin.val_zero,pow_zero,one_smul,hr,mul_neg_one,neg_smul,
    Finset.sum_neg_distrib]
  abel

def slice (k : ℕ) : Alt (E × ℝ) k →L[ℝ] Alt E k :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)

def insertTime (k : ℕ) : Alt (E × ℝ) (k+1) →L[ℝ] Alt (E × ℝ) k :=
  (ContinuousLinearMap.apply ℝ _ ((0,1) : E × ℝ)).comp
    (curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := ℂ) (n := k)).toContinuousLinearMap

def integrand (w : E × ℝ → Alt (E × ℝ) (k+1)) (z : E × ℝ) : Alt E k :=
  slice k (insertTime k (w z))

theorem deriv_slice (w : E × ℝ → Alt (E × ℝ) k) (x : E) (t : ℝ)
    (h : DifferentiableAt ℝ w (x,t)) :
    extDeriv (fun y => slice k (w (y,t))) x = slice (k+1) (extDeriv w (x,t)) := by
  let f : E → E × ℝ := fun y => (y,t)
  have hf : ContDiff ℝ ∞ f := contDiff_id.prodMk contDiff_const
  have hd (y : E) : fderiv ℝ f y = ContinuousLinearMap.inl ℝ E ℝ := by
    simpa only [f,id_eq,ContinuousLinearMap.inl] using
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)).fderiv
  have e := extDeriv_pullback (f := f) (x := x) h hf.contDiffAt (by simp)
  simp only [hd] at e
  exact e


variable [FiniteDimensional ℝ E]

theorem integral_derivative (F : E × ℝ → Alt E k) (hF : ContDiff ℝ ∞ F) (x : E) :
    extDeriv (fun y => ∫ t in (0 : ℝ)..1, F (y,t)) x =
      ∫ t in (0 : ℝ)..1, extDeriv (fun y => F (y,t)) x := by
  let G (z : E × ℝ) := (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hG : Continuous G := (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hd (y : E) (t : ℝ) : HasFDerivAt (fun z => F (z,t)) (G (y,t)) y := by
    simpa only [G,Function.comp_def,ContinuousLinearMap.inl_apply,
      Prod.mk_add_mk,add_zero,zero_add] using
      (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
        ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const (0,t))
  have hi := HomotopyResults.integral_hasFDerivAt F G hF.continuous hG hd x
  simp only [extDeriv,hi.fderiv,(hd x _).fderiv]
  let : ENormedAddMonoid (E →L[ℝ] Alt E k) :=
    @NormedAddGroup.toENormedAddMonoid (E →L[ℝ] Alt E k) inferInstance
  have hg : IntervalIntegrable (fun t => G (x,t)) volume 0 1 :=
    @Continuous.intervalIntegrable (E →L[ℝ] Alt E k) inferInstance volume inferInstance
      (fun t => G (x,t)) (hG.comp (continuous_const.prodMk continuous_id)) 0 1
  exact (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ)
    (E := E →L[ℝ] Alt E k) (F := Alt E (k+1))
    (alternatizeUncurryFinCLM ℝ E ℂ (n := k)) hg).symm

theorem local_integral (F : E × ℝ → Alt E k)
    (hF : ContDiffOn ℝ ∞ F ((U : Set E) ×ˢ univ)) {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, F (y,t)) x ∧
    extDeriv (fun y => ∫ t in (0 : ℝ)..1, F (y,t)) x =
      ∫ t in (0 : ℝ)..1, extDeriv (fun y => F (y,t)) x := by
  obtain ⟨W,ho,hs,G,hG,he⟩ := UniformExtension.exists_smooth_extension_near_compact
    id F ({x} ×ˢ Icc (0 : ℝ) 1) (isCompact_singleton.prod isCompact_Icc)
    (fun z hz => ⟨_,U.isOpen.prod isOpen_univ,⟨by rw [mem_singleton_iff.mp hz.1]; exact hx,
      trivial⟩,F,hF,fun _ _ => rfl⟩)
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  have e : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, G (y,t) = F (y,t) :=
    (hA.eventually_mem (ha rfl)).mono fun y hy t ht => he (y,t) (hab ⟨hy,hb ht⟩)
  have eq : (fun y => ∫ t in (0 : ℝ)..1, G (y,t)) =ᶠ[𝓝 x]
      (fun y => ∫ t in (0 : ℝ)..1, F (y,t)) := e.mono fun y hy =>
    intervalIntegral.integral_congr (fun t ht => hy t (by simpa using ht))
  refine ⟨(HomotopyResults.smooth_integral G hG).contDiffAt.congr_of_eventuallyEq eq.symm,
    eq.symm.extDeriv.self_of_nhds.trans ((integral_derivative G hG x).trans ?_)⟩
  apply intervalIntegral.integral_congr
  intro t ht
  have et : (fun y => G (y,t)) =ᶠ[𝓝 x] (fun y => F (y,t)) :=
    e.mono fun y hy => hy t (by simpa using ht)
  exact et.extDeriv.self_of_nhds

theorem closed_integral (w : E × ℝ → Alt (E × ℝ) (k+1))
    (hw : ContDiffOn ℝ ∞ w ((U : Set E) ×ˢ univ))
    (hc : ∀ z ∈ (U : Set E) ×ˢ (univ : Set ℝ), extDeriv w z = 0)
    {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, integrand w (y,t)) x ∧
    extDeriv (fun y => ∫ t in (0 : ℝ)..1, integrand w (y,t)) x =
      slice (k+1) (w (x,1)) - slice (k+1) (w (x,0)) := by
  have hb : ContDiffOn ℝ ∞ (integrand w) ((U : Set E) ×ˢ univ) :=
    (slice (E := E) k).contDiff.comp_contDiffOn ((insertTime (E := E) k).contDiff.comp_contDiffOn hw)
  obtain ⟨h1,h2⟩ := local_integral _ hb hx
  refine ⟨h1,h2.trans ?_⟩
  have hd (t : ℝ) := (hw.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
    (show (x,t) ∈ _ from ⟨hx,trivial⟩))).differentiableAt (by simp)
  let d (t : ℝ) := slice (k+1) (fderiv ℝ w (x,t) (0,1))
  have ht : Continuous d := by
    have hf : Continuous (fun t : ℝ => fderiv ℝ w (x,t)) :=
      (hw.fderiv_of_isOpen (m := ∞) (U.isOpen.prod isOpen_univ) (by simp)).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun t => ⟨hx,trivial⟩
    exact (slice (k+1)).continuous.comp (hf.clm_apply continuous_const)
  have ht' (t : ℝ) : HasDerivAt (fun s => slice (k+1) (w (x,s))) (d t) t :=
    (slice (k+1)).hasFDerivAt.comp_hasDerivAt t ((hd t).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
  refine Eq.trans ?_ (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ht' t) (ht.intervalIntegrable 0 1))
  apply intervalIntegral.integral_congr
  intro t _
  have e := cartan (0,1) (hd t)
  rw [hc _ ⟨hx,trivial⟩] at e
  have ez : (0 : Alt (E × ℝ) (k+2)).curryLeft (0,1) = 0 := by ext; simp
  rw [ez,add_zero] at e
  exact (deriv_slice ((insertTime k) ∘ w) x t
    ((insertTime k).differentiableAt.comp _ (hd t))).trans (congrArg (slice (k+1)) e)

def pull (F : E × ℝ → E) (a : E → Alt E k) (z : E × ℝ) : Alt (E × ℝ) k :=
  (a (F z)).compContinuousLinearMap (fderiv ℝ F z)

omit [FiniteDimensional ℝ E] in
theorem pull_smooth {F : E × ℝ → E} {a : E → Alt E k}
    (hf : ContDiffOn ℝ ∞ F ((U : Set E) ×ˢ univ)) (ha : ContDiffOn ℝ ∞ a U)
    (hm : MapsTo F ((U : Set E) ×ˢ univ) U) :
    ContDiffOn ℝ ∞ (pull F a) ((U : Set E) ×ˢ univ) := by
  have hd := hf.fderiv_of_isOpen (m := ∞) (U.isOpen.prod isOpen_univ) (by simp)
  have hc : ContDiffOn ℝ ∞ (fun z => (compContinuousLinearMapCLM (fderiv ℝ F z) :
      Alt E k →L[ℝ] Alt (E × ℝ) k)) ((U : Set E) ×ˢ univ) :=
    (cpolynomialOn_compContinuousLinearMapCLM (𝕜 := ℝ) (E := E × ℝ)
      (F := E) (G := ℂ) (ι := Fin k) univ).contDiffOn.comp hd (mapsTo_univ _ _)
  exact hc.clm_apply (ha.comp hf hm)

omit [FiniteDimensional ℝ E] in
theorem endpoint {F : E × ℝ → E} (a : E → Alt E k) {x : E} (hx : x ∈ U)
    (t : ℝ) (hf : DifferentiableAt ℝ F (x,t)) (g : E → E)
    (he : ∀ y ∈ U, F (y,t) = g y) :
    slice k (pull F a (x,t)) = (a (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  have hi : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have eq : F ∘ (fun y => (y,t)) =ᶠ[𝓝 x] g := (U.isOpen.eventually_mem hx).mono he
  have ed := (hf.hasFDerivAt.comp x hi).fderiv
  rw [eq.fderiv_eq] at ed
  unfold pull
  rw [he x hx,ed]
  rfl

theorem primitive : scalarHomotopy U := by
  intro p hp H hH hm he j a ha hd
  let F (z : E × ℝ) := H (Real.smoothTransition z.2,z.1)
  have ht (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  have hf : ContDiffOn ℝ ∞ F ((U : Set E) ×ˢ univ) :=
    hH.comp (((Real.smoothTransition.contDiff.comp contDiff_snd).prodMk contDiff_fst).contDiffOn)
      fun z hz => ⟨ht _,hz.1⟩
  have hfm : MapsTo F ((U : Set E) ×ˢ univ) U := fun z hz => hm ⟨ht _,hz.1⟩
  have hw := pull_smooth hf ha hfm
  have hs (z : E × ℝ) (hz : z ∈ (U : Set E) ×ˢ univ) :=
    hf.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds hz)
  have hc : ∀ z ∈ (U : Set E) ×ˢ (univ : Set ℝ), extDeriv (pull F a) z = 0 := by
    intro z hz
    unfold pull
    rw [extDeriv_pullback ((ha.contDiffAt (U.isOpen.mem_nhds (hfm hz))).differentiableAt
      (by simp)) (hs z hz) (by simp),hd _ (hfm hz)]
    ext
    rfl
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, integrand (pull F a) (y,t),
    fun x hx => (closed_integral _ hw hc hx).1.contDiffWithinAt,?_,?_⟩
  · intro x hx
    rw [(closed_integral _ hw hc hx).2,
      endpoint a hx 1 ((hs _ ⟨hx,trivial⟩).differentiableAt (by simp)) id (fun y hy => by
        simpa [F] using (he y hy).2),
      endpoint a hx 0 ((hs _ ⟨hx,trivial⟩).differentiableAt (by simp)) (Function.const E p)
        (fun y hy => by simpa [F] using (he y hy).1),fderiv_id,fderiv_const]
    ext v
    change a x v - a p (fun _ => 0) = a x v
    have ez : a p (fun _ => 0) = 0 := (a p).map_coord_zero (0 : Fin (j+1)) rfl
    rw [ez,sub_zero]
  · intro x hx h
    have hz (t : ℝ) : integrand (pull F a) (x,t) = 0 := by
      have e : pull F a (x,t) = 0 := by
        unfold pull
        rw [show a (F (x,t)) = 0 from h _ (ht t)]
        ext
        rfl
      simp [integrand,e]
    simp [hz]
end Cylinder

theorem complexFormsResolution (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Type u) [AddCommGroup V] [Module ℂ V] :
    resolution (LocalSections.model E V) ∧
    ∀ U : Opens E, contracts U → (LocalSections.model E V).positiveExact U :=
  let M := LocalSections.model E V
  let h := fun U : Opens E => M.positive_of_scalar (U := U) Cylinder.primitive
  ⟨M.resolution_of_contractions h,h⟩

namespace SmoothWeights

/-- Globally smooth weights subordinate to a cover of an arbitrary coordinate
open. Local finiteness is only required on that open. -/
theorem partition [FiniteDimensional ℝ E] (W : U → Opens E) (hW : ∀ x, x.val ∈ W x) :
    ∃ a : ℕ → E → ℝ, (∀ i, ContDiff ℝ ∞ (a i)) ∧
      (∀ i, a i = 0 ∨ ∃ x, tsupport (a i) ⊆ W x) ∧
      ∀ x ∈ U, ∃ N : ℕ, ∀ᶠ y in 𝓝 x, (∀ i ≥ N, a i y = 0) ∧
        ∑ i ∈ Finset.range N, a i y = 1 := by
  classical
  cases isEmpty_or_nonempty (↥U) with
  | inl h =>
    exact ⟨fun _ => 0,fun _ => contDiff_const,fun _ => Or.inl rfl,
      fun x hx => isEmptyElim (⟨x,hx⟩ : U)⟩
  | inr h =>
    have bump (x : U) : ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ W x ∧
        x.val ∈ interior {y | b y = 1} := by
      obtain ⟨S,ho,hs,hc⟩ := normal_exists_closure_subset isClosed_singleton
        (W x).isOpen (singleton_subset_iff.mpr (hW x))
      obtain ⟨T,ht,hu,hv⟩ := normal_exists_closure_subset isClosed_singleton ho hs
      obtain ⟨b,hb,_,he,hb1⟩ := exists_contDiff_support_eq_eq_one_iff
        (n := ⊤) ho isClosed_closure hv
      refine ⟨b,hb,by rwa [tsupport,he],mem_interior_iff_mem_nhds.mpr ?_⟩
      exact mem_of_superset (ht.mem_nhds (hu rfl)) fun y hy => (hb1 y).mp (subset_closure hy)
    choose b hb hs he using bump
    obtain ⟨f,hf⟩ := (isLindelof_univ (X := ↥U)).indexed_countable_subcover
      (fun x : U => Subtype.val ⁻¹' interior {y | b x y = 1})
      (fun _ => isOpen_interior.preimage continuous_subtype_val)
      (fun x _ => mem_iUnion.mpr ⟨x,he x⟩)
    let r (n : ℕ) (y : E) := ∏ i ∈ Finset.range n, (1 - b (f i) y)
    have step (n : ℕ) (y : E) : r (n+1) y = r n y * (1 - b (f n) y) :=
      Finset.prod_range_succ _ _
    have smooth (n : ℕ) : ContDiff ℝ ∞ (r n) := by
      induction n with
      | zero => simp [r,contDiff_const]
      | succ n ih =>
        rw [show r (n+1) = fun y => r n y * (1 - b (f n) y) from funext (step n)]
        exact ih.mul (contDiff_const.sub (hb _))
    let a (n : ℕ) (y : E) := r n y - r (n+1) y
    refine ⟨a,fun i => (smooth i).sub (smooth (i+1)),fun i => Or.inr ⟨f i,?_⟩,?_⟩
    · apply Subset.trans _ (hs (f i))
      apply closure_mono
      intro y hy
      contrapose! hy
      simp [Function.notMem_support.mp hy,a,step]
    · intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hf (mem_univ (⟨x,hx⟩ : U)))
      have hn' : x ∈ interior {y | b (f n) y = 1} := hn
      refine ⟨n+1,(isOpen_interior.eventually_mem hn').mono ?_⟩
      intro y hy
      have eq : b (f n) y = 1 := show y ∈ {z | b (f n) z = 1} from interior_subset hy
      have hz (i : ℕ) (hi : n+1 ≤ i) : r i y = 0 := by
        induction i,hi using Nat.le_induction with
        | base => rw [step,eq,sub_self,mul_zero]
        | succ i _ ih => rw [step,ih,zero_mul]
      refine ⟨fun i hi => by unfold a; rw [hz i hi,hz (i+1) (by omega),sub_zero],?_⟩
      change ∑ i ∈ Finset.range (n+1), (r i y - r (i+1) y) = 1
      rw [Finset.sum_range_sub' (fun i => r i y),hz _ le_rfl,sub_zero]
      simp [r]
end SmoothWeights

namespace LocalSections
open SmoothWeights
attribute [local instance] FormsSpec.vecFiltered

def weight (E V : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℂ V] (k : ℕ) (a : E → ℝ) (ha : ContDiff ℝ ∞ a) :
    Operator (smooth E V k) (smooth E V k) where
  D f x := a x • f x
  germ h := congrArg _ h.self_of_nhds
  maps := by
    rintro x f ⟨hf,s,hs,e⟩
    refine ⟨fun i => ha.contDiffAt.smul (hf i),s,hs,e.mono ?_⟩
    intro y hy i hi
    change a y • f y i = 0
    rw [hy i hi]; ext; simp
  add := by intros; exact smul_add _ _ _
  smul := by intro c x f _; ext i v; change a x • c • f x i v = c • a x • f x i v; exact smul_comm _ _ _

abbrev formSheaf (E V : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℂ V] (k : ℕ) := sheaf (smooth E V k)

theorem weight_apply (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (s : Sec (formSheaf E V k) U) (x : U) :
    (((weight E V k a ha).morphism.hom.app (op U)) s).val x = a x • s.val x := by
  change a x • prolong s.val x = _
  rw [prolong_apply s.val x x.property]

theorem form_fine [FiniteDimensional ℝ E] (V : Type u) [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (W : U → Opens E) (hW : ∀ x, x.val ∈ W x) :
    ∃ T : ℕ → (formSheaf E V k ⟶ formSheaf E V k),
    (∀ i, T i = 0 ∨ ∃ x : U, ∀ y ∉ W x, ∃ B : Opens E, y ∈ B ∧
      ∀ D : Opens E, D ≤ B → (T i).hom.app (op D) = 0) ∧
    ∀ x ∈ U, ∃ B : Opens E, x ∈ B ∧ ∃ N : ℕ, ∀ D : Opens E, D ≤ B →
      (∀ i ≥ N, (T i).hom.app (op D) = 0) ∧
      ∀ s : Sec (formSheaf E V k) D, (∑ i ∈ Finset.range N, (T i).hom.app (op D) s) = s := by
  obtain ⟨a,ha,hs,he⟩ := partition W hW
  let T := fun i => (weight E V k (a i) (ha i)).morphism
  have hz (i : ℕ) (D : Opens E) (h : ∀ x ∈ D, a i x = 0) :
      (T i).hom.app (op D) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    refine (weight_apply _ (ha i) s x).trans ?_
    change a i x • s.val x = (0 : Values E V k)
    rw [h x x.property]; ext; simp
  refine ⟨T,fun i => ?_,?_⟩
  · rcases hs i with h|⟨x,hx⟩
    · left
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext D
      exact hz i D.unop fun y _ => by rw [h]; rfl
    · right
      refine ⟨x,fun y hy => ⟨⟨_,(isClosed_tsupport (a i)).isOpen_compl⟩,
        fun h => hy (hx h),fun D hd => hz i D ?_⟩⟩
      exact fun z h => Function.notMem_support.mp fun e => hd h (subset_tsupport _ e)
  · intro x hx
    obtain ⟨N,hn⟩ := he x hx
    obtain ⟨B,hB,ho,hxB⟩ := mem_nhds_iff.mp hn
    refine ⟨⟨B,ho⟩,hxB,N,fun D hd => ⟨fun i hi => hz i D fun y hy =>
      (hB (hd hy)).1 i hi,fun s => ?_⟩⟩
    apply Subtype.ext
    funext y
    let ev : sections (smooth E V k) D →ₗ[ℂ] Values E V k :=
      (LinearMap.proj y).comp (sections (smooth E V k) D).subtype
    change ev (∑ i ∈ Finset.range N, (T i).hom.app (op D) s) = ev s
    refine (map_sum ev (fun i => (T i).hom.app (op D) s) (Finset.range N)).trans ?_
    have e (i : ℕ) : ev ((T i).hom.app (op D) s) = a i y • ev s := weight_apply _ (ha i) s y
    calc
      _ = ∑ i ∈ Finset.range N, a i y • ev s := Finset.sum_congr rfl fun i _ => e i
      _ = (∑ i ∈ Finset.range N, a i y) • ev s := Finset.sum_smul.symm
      _ = ev s := by rw [(hB (hd y.property)).2]; exact one_smul ℝ _
end LocalSections
end JointExpansions.AN19

end

/-!
### Comparison by dimension shifting

Write G A for arbitrary families of germs and Q A for the cokernel of A → G A.
The proof uses a fine resolution argument in complex vector sheaves. In
particular we never have to change coefficients or impose a topology on V.
On the given open, fineness passes to Q and makes G A → Q A onto on sections.
Injectives are fine since they are retracts of their families of germs.
-/
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace JointExpansions.AN19
open FormsSpec
namespace Shift
attribute [local instance] FormsSpec.vecFiltered
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E : Type u} [NormedAddCommGroup E] {A B C : VS E} {U W : Opens E}
abbrev St (A : VS E) (x : E) := ↥(stalk A.obj x)
abbrev atX (f : A ⟶ B) (x : E) : St A x →ₗ[ℂ] St B x :=
  ((stalkFunctor (ModuleCat.{u} ℂ) (X := Space E) x).map f.hom).hom
abbrev app (f : A ⟶ B) (U : Opens E) : Sec A U →ₗ[ℂ] Sec B U := (f.hom.app (op U)).hom
abbrev res (A : VS E) (h : W ≤ U) : Sec A U →ₗ[ℂ] Sec A W :=
  (A.obj.map (homOfLE h).op).hom
abbrev gm (A : VS E) (x : U) : Sec A U →ₗ[ℂ] St A x := (germ A.obj U x x.property).hom

lemma extS {s t : Sec A U} (h : ∀ x : U, gm A x s = gm A x t) : s = t :=
  section_ext A U s t fun x hx => h ⟨x,hx⟩

lemma nat (f : A ⟶ B) (x : U) (s : Sec A U) :
    atX f x (gm A x s) = gm B x (app f U s) :=
  stalkFunctor_map_germ_apply U x x.property f.hom s

lemma gr (h : W ≤ U) (s : Sec A U) (x : W) :
    gm A x (res A h s) = gm A (⟨x,h x.property⟩ : U) s :=
  germ_res_apply A.obj (homOfLE h) x x.property s

/-- Glue a family of stalk elements that locally comes from actual sections. -/
lemma realize (g : ∀ x : U, St A x)
    (h : ∀ x : U, ∃ (W : Opens E) (i : W ≤ U), x.val ∈ W ∧
      ∃ s : Sec A W, ∀ y : W, gm A y s = g ⟨y,i y.property⟩) :
    ∃ s : Sec A U, ∀ x : U, gm A x s = g x := by
  choose W i hx s hs using h
  have hc : U ≤ iSup W := fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  have he : IsCompatible A.obj W s := by
    intro x y
    change res A (inf_le_left : W x ⊓ W y ≤ _) (s x) =
      res A (inf_le_right : W x ⊓ W y ≤ _) (s y)
    apply extS
    intro z
    rw [gr,gr,hs,hs]
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' A W U (fun x => homOfLE (i x)) hc s he
  refine ⟨t,fun x => ?_⟩
  have e : res A (i x) t = s x := ht x
  exact (gr (i x) t ⟨x,hx x⟩).symm.trans (by rw [e,hs])

lemma localLift {f : A ⟶ B} (b : Sec B U) (x : U)
    (h : gm B x b ∈ LinearMap.range (atX f x)) :
    ∃ (W : Opens E) (i : W ≤ U), x.val ∈ W ∧ ∃ s : Sec A W, app f W s = res B i b := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨V,hv,c,rfl⟩ := exists_germ_eq A.obj a
  have e := (nat f (⟨x,hv⟩ : V) c).symm.trans ha
  obtain ⟨W,hw,i,j,h⟩ := germ_eq B.obj x hv x.property _ _ e
  refine ⟨W,leOfHom j,hw,res A (leOfHom i) c,?_⟩
  exact (congrArg (fun r => (ModuleCat.Hom.hom r) c) (f.hom.naturality i.op)).trans h

structure Row (f : A ⟶ B) (g : B ⟶ C) : Prop where
  inj : ∀ x, Function.Injective (atX f x)
  exact : ∀ x, Function.Exact (atX f x) (atX g x)
  sur : ∀ x, Function.Surjective (atX g x)

variable {f : A ⟶ B} {g : B ⟶ C}

lemma Row.secInj (h : Row f g) (U : Opens E) : Function.Injective (app f U) := by
  intro a b e
  apply extS
  intro x
  apply h.inj x
  rw [nat,nat,e]

lemma Row.secExact (h : Row f g) (U : Opens E) : Function.Exact (app f U) (app g U) := by
  intro b
  constructor
  · intro hb
    have lift (x : U) : gm B x b ∈ LinearMap.range (atX f x) :=
      (h.exact x _).mp (by rw [nat,hb,map_zero])
    choose a ha using fun x : U => show ∃ a, atX f x a = gm B x b from lift x
    obtain ⟨s,hs⟩ := realize a (by
      intro x
      obtain ⟨W,i,hx,t,ht⟩ := localLift b x (lift x)
      refine ⟨W,i,hx,t,fun y => h.inj y ?_⟩
      rw [nat,ht,gr]; exact (ha _).symm)
    exact ⟨s,extS fun x => by rw [← nat,hs,ha]⟩
  · rintro ⟨s,rfl⟩
    apply extS
    intro x
    rw [← nat,← nat,map_zero]
    exact (h.exact x _).mpr ⟨_,rfl⟩

lemma exactAt {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (x : E) :
    Function.Exact (atX f x) (atX g x) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp h x)

lemma rowCoker (f : A ⟶ B) [Mono f] : Row f (cokernel.π f) where
  inj x := (ModuleCat.mono_iff_injective _).mp (stalk_mono_of_mono f x)
  exact := exactAt (ShortComplex.exact_cokernel f)
  sur x := by
    let T := TopCat.Sheaf.forget (ModuleCat.{u} ℂ) (Space E) ⋙ stalkFunctor _ x
    exact (ModuleCat.epi_iff_surjective _).mp (T.map_epi (cokernel.π f))

def families (A : VS E) : TopCat.Presheaf (ModuleCat.{u} ℂ) (Space E) where
  obj U := ModuleCat.of ℂ (∀ x : U.unop, St A x)
  map {_ V} i := ModuleCat.ofHom {
    toFun a (x : V.unop) := a ⟨x,leOfHom i.unop x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def G (A : VS E) : VS E :=
  ⟨families A,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} ℂ)) _).mpr
    (toTypes_isSheaf (Space E) fun x => St A x)⟩

def j (A : VS E) : A ⟶ G A := ⟨{
  app U := ModuleCat.ofHom {
    toFun a x := gm A (U := U.unop) x a
    map_add' s t := funext fun x => map_add (gm A x) s t
    map_smul' c s := funext fun x => map_smul (gm A x) c s }
  naturality := by
    rintro ⟨U⟩ ⟨W⟩ i
    exact ModuleCat.hom_ext (LinearMap.ext fun a => funext (gr (leOfHom i.unop) a))
}⟩

instance (A : VS E) : Mono (j A) where
  right_cancellation {Z} f g e := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact extS (U := U.unop) fun x =>
      congrArg (fun t : Z ⟶ G A => app t U.unop s x) e

abbrev Q (A : VS E) := cokernel (j A)
abbrev p (A : VS E) : G A ⟶ Q A := cokernel.π (j A)

def Gm (f : A ⟶ B) : G A ⟶ G B := ⟨{
  app U := ModuleCat.ofHom {
    toFun a x := atX f x (a x)
    map_add' s t := funext fun x => map_add (atX f x) (s x) (t x)
    map_smul' c s := funext fun x => map_smul (atX f x) c (s x) }
  naturality := by intros; rfl
}⟩

lemma square (f : A ⟶ B) : j A ≫ Gm f = f ≫ j B :=
  Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun s => funext fun x => nat f (U := U.unop) x s)))

def Qm (f : A ⟶ B) : Q A ⟶ Q B := cokernel.map _ _ f (Gm f) (square f)

lemma psq (f : A ⟶ B) : p A ≫ Qm f = Gm f ≫ p B := by
  unfold Qm p
  simp [cokernel.map]

lemma appComp (f : A ⟶ B) (g : B ⟶ C) (s : Sec A U) :
    app (f ≫ g) U s = app g U (app f U s) := rfl

lemma atComp (f : A ⟶ B) (g : B ⟶ C) (x : E) (a : St A x) :
    atX (f ≫ g) x a = atX g x (atX f x a) := by
  unfold atX
  change ((stalkFunctor _ (X := Space E) x).map (f.hom ≫ g.hom)).hom a = _
  rw [Functor.map_comp]
  rfl

lemma jnat (f : A ⟶ B) (x : E) (s : St A x) :
    atX (Gm f) x (atX (j A) x s) = atX (j B) x (atX f x s) := by
  rw [← atComp,square,atComp]

lemma pnat (f : A ⟶ B) (x : E) (s : St (G A) x) :
    atX (Qm f) x (atX (p A) x s) = atX (p B) x (atX (Gm f) x s) := by
  rw [← atComp,psq,atComp]

lemma papp (f : A ⟶ B) (s : Sec (G A) U) :
    app (Qm f) U (app (p A) U s) = app (p B) U (app (Gm f) U s) := by
  rw [← appComp,psq,appComp]

lemma Row.gSur (h : Row f g) (U : Opens E) : Function.Surjective (app (Gm g) U) := by
  intro t
  choose s hs using fun x : U => h.sur x (t x)
  exact ⟨s,funext hs⟩

lemma Row.gExact (h : Row f g) (U : Opens E) :
    Function.Exact (app (Gm f) U) (app (Gm g) U) := by
  intro s
  constructor
  · intro e
    choose a ha using fun x : U => (h.exact x (s x)).mp (congrFun e x)
    exact ⟨a,funext ha⟩
  · rintro ⟨a,rfl⟩
    exact funext fun x => (h.exact x _).mpr ⟨a x,rfl⟩

lemma stalkExactOfLocal (h : ∀ U (s : Sec B U), app g U s = 0 →
    ∀ x : U, ∃ (W : Opens E) (i : W ≤ U), x.val ∈ W ∧ ∃ a, app f W a = res B i s)
    (z : f ≫ g = 0) (x : E) : Function.Exact (atX f x) (atX g x) := by
  intro b
  constructor
  · intro hb
    obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq B.obj b
    have e : gm C (⟨x,hx⟩ : U) (app g U s) = gm C (⟨x,hx⟩ : U) 0 := by
      rw [← nat,map_zero]; exact hb
    obtain ⟨W,hw,i,j,hij⟩ := germ_eq C.obj x hx hx _ _ e
    have eq : app g W (res B (leOfHom i) s) = 0 := by
      exact (congrArg (fun r => (ModuleCat.Hom.hom r) s) (g.hom.naturality i.op)).trans
        (hij.trans (map_zero (res C (leOfHom j))))
    obtain ⟨D,d,hd,t,ht⟩ := h W _ eq ⟨x,hw⟩
    refine ⟨gm A (⟨x,hd⟩ : D) t,?_⟩
    change atX f (⟨x,hd⟩ : D).val _ = _
    rw [nat,ht,gr,gr]
  · rintro ⟨a,rfl⟩
    rw [← atComp,z]
    change ((stalkFunctor (ModuleCat.{u} ℂ) (X := Space E) x).map
      (0 : A.obj ⟶ C.obj)).hom a = 0
    rw [Functor.map_zero]
    rfl

lemma Row.gRow (h : Row f g) : Row (Gm f) (Gm g) where
  inj x := stalkFunctor_map_injective_of_app_injective (f := (Gm f).hom)
    (fun U a b e => by apply funext; intro y; exact h.inj y (congrFun e y)) x
  exact := by
    apply stalkExactOfLocal
    · intro U s hs x
      obtain ⟨a,ha⟩ := (h.gExact U s).mp hs
      refine ⟨U,le_rfl,x.property,a,?_⟩
      exact ha
    · apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      exact ModuleCat.hom_ext (LinearMap.ext fun a =>
        (h.gExact U.unop _).mpr ⟨a,rfl⟩)
  sur x := by
    intro t
    obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq (G C).obj t
    obtain ⟨b,rfl⟩ := h.gSur U s
    exact ⟨_,nat (Gm g) (⟨x,hx⟩ : U) b⟩

lemma jp (A : VS E) (x : E) (a : St A x) : atX (p A) x (atX (j A) x a) = 0 :=
  ((rowCoker (j A)).exact x _).mpr ⟨a,rfl⟩

/-- The quotient preserves short exact sequences, checked on stalks. -/
lemma Row.qRow (h : Row f g) : Row (Qm f) (Qm g) where
  inj x := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a
    obtain ⟨a,rfl⟩ := (rowCoker (j A)).sur x a
    rw [pnat]
    intro ha
    obtain ⟨b,hb⟩ := ((rowCoker (j B)).exact x _).mp ha
    have e : atX g x b = 0 := (rowCoker (j C)).inj x (by
      rw [← jnat,hb,map_zero]
      exact (h.gRow.exact x _).mpr ⟨a,rfl⟩)
    obtain ⟨c,rfl⟩ := (h.exact x _).mp e
    rw [← jnat] at hb
    rw [← h.gRow.inj x hb,jp]
  exact x := by
    intro b
    constructor
    · obtain ⟨b,rfl⟩ := (rowCoker (j B)).sur x b
      rw [pnat]
      intro hb
      obtain ⟨c,hc⟩ := ((rowCoker (j C)).exact x _).mp hb
      obtain ⟨d,rfl⟩ := h.sur x c
      rw [← jnat] at hc
      obtain ⟨a,ha⟩ := (h.gRow.exact x (b - atX (j B) x d)).mp (by rw [map_sub,hc,sub_self])
      exact ⟨atX (p A) x a,by rw [pnat,ha,map_sub,jp,sub_zero]⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨a,rfl⟩ := (rowCoker (j A)).sur x a
      rw [pnat,pnat,(h.gRow.exact x _).mpr ⟨a,rfl⟩,map_zero]
  sur x := by
    intro c
    obtain ⟨c,rfl⟩ := (rowCoker (j C)).sur x c
    obtain ⟨b,rfl⟩ := h.gRow.sur x c
    exact ⟨_,pnat g x b⟩


def ZeroOn (f : A ⟶ B) (W : Opens E) : Prop := ∀ x : W, ∀ a, atX f x a = 0

structure Parts (A : VS E) (U : Opens E) (W : U → Opens E) where
  T : ℕ → (A ⟶ A)
  sub : ∀ i, ZeroOn (T i) U ∨ ∃ x, ∀ y ∉ W x, ∃ B : Opens E, y ∈ B ∧ ZeroOn (T i) B
  sum : ∀ x : U, ∃ B : Opens E, x.val ∈ B ∧ ∃ N : ℕ,
    (∀ i ≥ N, ZeroOn (T i) B) ∧ ∀ y : B, ∀ a, ∑ i ∈ Finset.range N, atX (T i) y a = a

def Fine (A : VS E) (U : Opens E) : Prop :=
  ∀ W : U → Opens E, (∀ x, x.val ∈ W x) → Nonempty (Parts A U W)

lemma local_at (f : A ⟶ B) (D : Opens E) (h : ∀ W ≤ D, ∀ s, app f W s = 0) :
    ZeroOn f D := by
  intro x a
  obtain ⟨W,i,hx,s,rfl⟩ := exists_le_germ_eq A.obj a x.property
  exact (nat f (⟨x,hx⟩ : W) s).trans (by rw [h W i,map_zero])

lemma sum_at (T : ℕ → (A ⟶ A)) (D : Opens E) (N : ℕ)
    (h : ∀ W ≤ D, ∀ s, ∑ i ∈ Finset.range N, app (T i) W s = s) :
    ∀ x : D, ∀ a, ∑ i ∈ Finset.range N, atX (T i) x a = a := by
  intro x a
  obtain ⟨W,i,hx,s,rfl⟩ := exists_le_germ_eq A.obj a x.property
  have e := congrArg (gm A (⟨x,hx⟩ : W)) (h W i s)
  rw [map_sum] at e
  exact (Finset.sum_congr rfl fun n _ => nat (T n) (⟨x,hx⟩ : W) s).trans e

lemma ZeroOn.q {t : A ⟶ A} (h : ZeroOn t W) : ZeroOn (Qm t) W := by
  intro x a
  obtain ⟨b,rfl⟩ := (rowCoker (j A)).sur x a
  have e : ZeroOn (Gm t) W := local_at _ _ fun D i s => by
    apply funext
    intro y
    exact h ⟨y,i y.property⟩ (s y)
  rw [pnat,e x,map_zero]

lemma Fine.q (h : Fine A U) : Fine (Q A) U := by
  intro W hw
  obtain ⟨P⟩ := h W hw
  refine ⟨⟨fun i => Qm (P.T i),fun i => ?_,fun x => ?_⟩⟩
  · rcases P.sub i with e|⟨y,hy⟩
    · exact Or.inl e.q
    · refine Or.inr ⟨y,fun z hz => ?_⟩
      obtain ⟨D,hd,e⟩ := hy z hz
      exact ⟨D,hd,e.q⟩
  · obtain ⟨D,hd,N,hz,hs⟩ := P.sum x
    refine ⟨D,hd,N,fun i hi => (hz i hi).q,fun y a => ?_⟩
    obtain ⟨b,rfl⟩ := (rowCoker (j A)).sur y a
    have e := sum_at (fun i => Gm (P.T i)) D N (by
      intro W l s
      funext z
      rw [Finset.sum_apply]
      exact hs ⟨z,l z.property⟩ (s z)) y b
    simp only [pnat,← map_sum,e]

lemma Fine.retract (h : Fine B U) (f : A ⟶ B) (g : B ⟶ A) (e : f ≫ g = 𝟙 A) : Fine A U := by
  intro W hw
  obtain ⟨P⟩ := h W hw
  let T := fun i => f ≫ P.T i ≫ g
  have z (i : ℕ) (D : Opens E) (hz : ZeroOn (P.T i) D) : ZeroOn (T i) D := by
    intro x a
    simp only [T,atComp,hz x,map_zero]
  refine ⟨⟨T,fun i => ?_,fun x => ?_⟩⟩
  · rcases P.sub i with t|⟨y,hy⟩
    · exact Or.inl (z i _ t)
    · refine Or.inr ⟨y,fun u hu => ?_⟩
      obtain ⟨D,hd,t⟩ := hy u hu
      exact ⟨D,hd,z i D t⟩
  · obtain ⟨D,hd,N,hz,hs⟩ := P.sum x
    refine ⟨D,hd,N,fun i hi => z i _ (hz i hi),fun y a => ?_⟩
    simp only [T,atComp,← map_sum,hs y]
    rw [← atComp,e]
    change ((stalkFunctor (ModuleCat.{u} ℂ) (X := Space E) y).map (𝟙 A.obj)).hom a = a
    rw [CategoryTheory.Functor.map_id]
    rfl

lemma extendLift (b : Sec (Q A) U) (x : U) :
    ∃ W : Opens E, x.val ∈ W ∧ ∃ s : Sec (G A) U,
      ∀ y : U, y.val ∈ W → gm (Q A) y (app (p A) U s) = gm (Q A) y b := by
  classical
  obtain ⟨W,i,hx,t,ht⟩ := localLift (f := p A) b x ((rowCoker (j A)).sur x _)
  let s : Sec (G A) U := fun y => if hy : y.val ∈ W then t ⟨y,hy⟩ else 0
  have hs : res (G A) i s = t := by
    funext y
    change (if hy : y.val ∈ W then t ⟨y,hy⟩ else (0 : St A y)) = _
    rw [dite_eq_left y.property]
  refine ⟨W,hx,s,fun y hy => ?_⟩
  have eq : res (Q A) i (app (p A) U s) = res (Q A) i b := by
    rw [← ht,← hs]
    exact congrArg (fun r => (ModuleCat.Hom.hom r) s) ((p A).hom.naturality (homOfLE i).op).symm
  exact (gr i _ (⟨y,hy⟩ : W)).symm.trans (by rw [eq,gr])


/-- Extend local lifts as discontinuous families, then sum after applying the partition. -/
lemma Fine.lift (h : Fine A U) : Function.Surjective (app (p A) U) := by
  classical
  intro b
  choose W hw s hs using extendLift b
  obtain ⟨P⟩ := h W hw
  have lifts (i : ℕ) : ∃ t : Sec (G A) U,
      ∀ x : U, atX (Qm (P.T i)) x (gm (Q A) x (app (p A) U t)) =
        atX (Qm (P.T i)) x (gm (Q A) x b) := by
    rcases P.sub i with e|⟨y,hy⟩
    · exact ⟨0,fun x => (e.q x _).trans (e.q x _).symm⟩
    · refine ⟨s y,fun x => ?_⟩
      by_cases hx : x.val ∈ W y
      · rw [hs y x hx]
      obtain ⟨D,hd,e⟩ := hy _ hx
      exact (e.q ⟨x,hd⟩ _).trans (e.q ⟨x,hd⟩ _).symm
  choose t ht using lifts
  let r (i : ℕ) := app (Gm (P.T i)) U (t i)
  let a : Sec (G A) U := fun x => ∑ᶠ i, r i x
  refine ⟨a,extS fun x => ?_⟩
  obtain ⟨B,hx,N,hz,he⟩ := P.sum x
  let D := B ⊓ U
  have l : D ≤ U := inf_le_right
  let z : D := ⟨x,hx,x.property⟩
  have eq : res (G A) l a = res (G A) l (∑ i ∈ Finset.range N, r i) := by
    funext y
    let w : U := ⟨y,l y.property⟩
    change (∑ᶠ i, r i w) = (∑ i ∈ Finset.range N, r i) w
    rw [Finset.sum_apply]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hge => hi (hz i hge ⟨y,y.property.1⟩ (t i w)))
  have eg : gm (G A) x a = gm (G A) x (∑ i ∈ Finset.range N, r i) :=
    (gr l a z).symm.trans (by rw [eq,gr])
  rw [← nat,eg,nat,map_sum,map_sum]
  refine (Finset.sum_congr rfl ?_).trans ((sum_at (fun i => Qm (P.T i)) B N ?_) ⟨x,hx⟩ (gm (Q A) x b))
  · intro i _
    unfold r
    rw [← papp,← nat,ht]
  · intro W hw a
    apply extS
    intro y
    rw [map_sum]
    obtain ⟨v,hv⟩ := (rowCoker (j A)).sur y (gm (Q A) y a)
    have e := sum_at (fun i => Gm (P.T i)) B N (by
      intro D d t
      funext z
      rw [Finset.sum_apply]
      exact he ⟨z,d z.property⟩ (t z)) ⟨y,hw y.property⟩ v
    simp only [← nat,← hv,pnat,← map_sum]
    exact congrArg (atX (p A) y) e

abbrev Defect (f : A ⟶ B) (U : Opens E) := Sec B U ⧸ LinearMap.range (app f U)

/-- For a short exact row with fine middle term, identify the cokernel on sections
with the first obstruction to lifting a section of Q A. The choice of a lift
in G B disappears modulo the image of G A, as verified by `rel`. -/
lemma Row.defect (h : Row f g) (hf : Fine B U) :
    Nonempty (Defect g U ≃ₗ[ℂ] Defect (p A) U) := by
  have lift (c : Sec C U) : ∃ a : Sec (Q A) U, ∃ b : Sec (G B) U,
      app (Gm g) U b = app (j C) U c ∧ app (Qm f) U a = app (p B) U b := by
    obtain ⟨b,hb⟩ := h.gSur U (app (j C) U c)
    have e : app (Qm g) U (app (p B) U b) = 0 := by
      rw [papp,hb]
      exact ((rowCoker (j C)).secExact U _).mpr ⟨c,rfl⟩
    obtain ⟨a,ha⟩ := (h.qRow.secExact U _).mp e
    exact ⟨a,b,hb,ha⟩
  choose a b hb ha using lift
  let q := (LinearMap.range (app (p A) U)).mkQ
  have rel (c : Sec C U) (v : Sec (Q A) U) (w : Sec (G B) U)
      (hw : app (Gm g) U w = app (j C) U c)
      (hv : app (Qm f) U v = app (p B) U w) : q (a c) = q v := by
    obtain ⟨u,hu⟩ := (h.gExact U (b c - w)).mp (by rw [map_sub,hb,hw,sub_self])
    rw [← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨u,h.qRow.secInj U ?_⟩
    rw [papp,hu,map_sub,map_sub,ha,hv]
  let d : Sec C U →ₗ[ℂ] Defect (p A) U := {
    toFun c := q (a c)
    map_add' c t := by
      rw [← map_add]
      exact rel _ _ (b c + b t) (by rw [map_add,hb,hb,map_add]) (by rw [map_add,ha,ha,map_add])
    map_smul' r c := by
      simp only [RingHom.id_apply,← map_smul]
      exact rel _ _ (r • b c) (by rw [map_smul,hb,map_smul]) (by rw [map_smul,ha,map_smul]) }
  have sur : Function.Surjective d := by
    intro y
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨w,hw⟩ := hf.lift (app (Qm f) U v)
    obtain ⟨c,hc⟩ := ((rowCoker (j C)).secExact U (app (Gm g) U w)).mp (by
      rw [← papp,hw]
      exact (h.qRow.secExact U _).mpr ⟨_,rfl⟩)
    exact ⟨c,rel c v w hc.symm hw.symm⟩
  have ker : LinearMap.range (app g U) = LinearMap.ker d := by
    ext c
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨w,rfl⟩
      change q (a _) = _
      rw [rel _ 0 (app (j B) U w) (by rw [← appComp,square,appComp]) (by
        rw [map_zero]
        exact ((rowCoker (j B)).secExact U _).mpr ⟨w,rfl⟩ |>.symm),map_zero]
    · intro e
      obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (app (p A) U))
        (x := a c)).mp e
      obtain ⟨w,hw⟩ := ((rowCoker (j B)).secExact U (b c - app (Gm f) U u)).mp (by
        rw [map_sub,← papp,hu,ha,sub_self])
      refine ⟨w,(rowCoker (j C)).secInj U ?_⟩
      rw [← appComp,← square,appComp,hw,map_sub,hb,(h.gExact U _).mpr ⟨u,rfl⟩,sub_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (d.quotKerEquivOfSurjective sur)⟩

def stage (A : VS E) : ℕ → VS E
  | 0 => A
  | n+1 => stage (Q A) n

abbrev H (A : VS E) (U : Opens E) (n : ℕ) := Defect (p (stage A n)) U

lemma Row.shift (h : Row f g) (hf : Fine B U) (n : ℕ) :
    Nonempty (H C U n ≃ₗ[ℂ] H A U (n+1)) := by
  induction n generalizing A B C with
  | zero =>
    have eq : LinearMap.range (app (p C) U) = LinearMap.range (app (Qm g) U) := by
      ext c
      constructor
      · rintro ⟨a,rfl⟩
        obtain ⟨b,rfl⟩ := h.gSur U a
        exact ⟨_,papp g b⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨b,rfl⟩ := hf.lift a
        exact ⟨_,(papp g b).symm⟩
    obtain ⟨e⟩ := h.qRow.defect hf.q
    exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans e⟩
  | succ n ih => exact ih h.qRow hf.q

lemma Fine.stageFine (h : Fine A U) (n : ℕ) : Fine (stage A n) U := by
  induction n generalizing A with
  | zero => exact h
  | succ n ih => exact ih h.q

lemma Fine.zero (h : Fine A U) (n : ℕ) (a : H A U n) : a = 0 := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((h.stageFine n).lift b)

variable {D : VS E}

lemma cohomDefect {t : B ⟶ C} {v : C ⟶ D} {K : VS E}
    {d : B ⟶ K} {i : K ⟶ C} (hi : Function.Injective (app i U)) (he : Function.Exact (app i U) (app v U)) (e : d ≫ i = t) :
    Nonempty (cohom (app t U) (app v U) ≃ₗ[ℂ] Defect d U) := by
  let k : Sec K U →ₗ[ℂ] LinearMap.ker (app v U) :=
    (app i U).codRestrict _ fun s => (he _).mpr ⟨s,rfl⟩
  have bij : Function.Bijective k := by
    refine ⟨fun s t h' => hi (congrArg Subtype.val h'),?_⟩
    intro a
    obtain ⟨b,hb⟩ := (he _).mp a.property
    exact ⟨b,Subtype.ext hb⟩
  let l := LinearEquiv.ofBijective k bij
  let q := (LinearMap.range (app d U)).mkQ.comp l.symm.toLinearMap
  have sur : Function.Surjective q := (Submodule.mkQ_surjective _).comp l.symm.surjective
  have eq : (LinearMap.range (app t U)).comap (LinearMap.ker (app v U)).subtype =
      LinearMap.ker q := by
    ext a
    obtain ⟨b,rfl⟩ := l.surjective a
    rw [LinearMap.mem_ker]
    change (∃ s, app t U s = app i U b) ↔ Submodule.Quotient.mk (l.symm (l b)) = (0 : Defect d U)
    rw [l.symm_apply_apply,Submodule.Quotient.mk_eq_zero,← e]
    exact ⟨fun ⟨s,hs⟩ => ⟨s,hi hs⟩,fun ⟨s,hs⟩ => ⟨s,congrArg (app i U) hs⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (q.quotKerEquivOfSurjective sur)⟩

lemma secMono (f : A ⟶ B) [Mono f] (U : Opens E) : Function.Injective (app f U) :=
  (rowCoker f).secInj U

lemma secKernel [Mono f] {z : f ≫ g = 0} (h : (ShortComplex.mk f g z).Exact)
    (U : Opens E) : Function.Exact (app f U) (app g U) := by
  have hm : Mono (cokernel.desc f g z) := h.mono_cokernelDesc
  intro b
  rw [← (rowCoker f).secExact U b,← (secMono (cokernel.desc f g z) U).eq_iff,map_zero,
    ← appComp,cokernel.π_desc]

lemma nextExact [Mono f] {z : f ≫ g = 0} (v : C ⟶ D) {w : g ≫ v = 0}
    (h : (ShortComplex.mk g v w).Exact) :
    ∃ e : cokernel.desc f g z ≫ v = 0,
      (ShortComplex.mk (cokernel.desc f g z) v e).Exact := by
  have e : cokernel.desc f g z ≫ v = 0 := by
    rw [← cancel_epi (cokernel.π f),← Category.assoc,cokernel.π_desc,w,comp_zero]
  refine ⟨e,(TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr fun x =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_⟩
  change Function.Exact (atX (cokernel.desc f g z) x) (atX v x)
  intro c
  rw [exactAt h x c]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨atX (cokernel.π f) x b,by rw [← atComp,cokernel.π_desc]⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := (rowCoker f).sur x a
    exact ⟨b,by rw [← atComp,cokernel.π_desc]⟩

/-- Compute positive cohomology of a fine resolution by iterating the shift. -/
lemma compute (X : ℕ → VS E) (d : ∀ n, X n ⟶ X (n+1)) (i : A ⟶ X 0) [Mono i]
    (z : i ≫ d 0 = 0) (h0 : (ShortComplex.mk i (d 0) z).Exact)
    (w : ∀ n, d n ≫ d (n+1) = 0)
    (h : ∀ n, (ShortComplex.mk (d n) (d (n+1)) (w n)).Exact)
    (hf : ∀ n, Fine (X n) U) (k : ℕ) :
    Nonempty (cohom (app (d k) U) (app (d (k+1)) U) ≃ₗ[ℂ] H A U k) := by
  induction k generalizing A X with
  | zero =>
    have hm : Mono (cokernel.desc i (d 0) z) := h0.mono_cokernelDesc
    obtain ⟨e,he⟩ := nextExact (f := i) (z := z) (d 1) (h 0)
    obtain ⟨a⟩ := cohomDefect (secMono _ U) (secKernel he U) (cokernel.π_desc i (d 0) z)
    obtain ⟨b⟩ := (rowCoker i).defect (hf 0)
    exact ⟨a.trans b⟩
  | succ k ih =>
    have hm : Mono (cokernel.desc i (d 0) z) := h0.mono_cokernelDesc
    obtain ⟨e,he⟩ := nextExact (f := i) (z := z) (d 1) (h 0)
    obtain ⟨a⟩ := ih (fun n => X (n+1)) (fun n => d (n+1))
      (cokernel.desc i (d 0) z) e he (fun n => w (n+1)) (fun n => h (n+1)) (fun n => hf (n+1))
    obtain ⟨b⟩ := (rowCoker i).shift (hf 0) k
    exact ⟨a.trans b⟩

def scale (A : VS E) (a : E → ℝ) : G A ⟶ G A := ⟨{
  app W := ModuleCat.ofHom {
    toFun s x := (a x : ℂ) • s x
    map_add' s t := funext fun x => smul_add _ _ _
    map_smul' c s := funext fun x => smul_comm (a x : ℂ) c (s x) }
  naturality := by intros; rfl
}⟩

lemma injCompute (I : InjectiveResolution A) (hf : ∀ n, Fine (I.cocomplex.X n) U) (k : ℕ) :
    Nonempty (cohom (app (I.cocomplex.d k (k+1)) U)
      (app (I.cocomplex.d (k+1) (k+2)) U) ≃ₗ[ℂ] H A U k) :=
  compute I.cocomplex.X (fun n => I.cocomplex.d n (n+1))
    (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀ I.complex_d_comp I.exact_succ hf k

lemma vanishing (h : Fine A U) (hi : ∀ J : VS E, Injective J → Fine J U) :
    vanishes A U := by
  intro I k a ha
  obtain ⟨e⟩ := injCompute I (fun n => hi _ (I.injective n)) k
  let z : LinearMap.ker (app (I.cocomplex.d (k+1) (k+2)) U) := ⟨a,ha⟩
  have hz := e.injective ((h.zero k (e (Submodule.Quotient.mk z))).trans e.map_zero.symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

variable [NormedSpace ℝ E]
lemma formCompute {V : Type u} [AddCommGroup V] [Module ℂ V] (M : Model E V)
    (hr : resolution M) (hf : ∀ n, Fine (M.Ω n) U) (k : ℕ) :
    Nonempty (cohom (app (M.d k) U) (app (M.d (k+1)) U) ≃ₗ[ℂ] H M.C U k) := by
  obtain ⟨hm,hz,w,h0,hs⟩ := hr
  apply compute M.Ω M.d M.inc hz _ w _ hf k
  · apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    intro x
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    apply stalkExactOfLocal (f := M.inc) (g := M.d 0) _ hz
    intro D a ha y
    obtain ⟨b,hb⟩ := (h0 D a).mp ha
    refine ⟨D,le_rfl,y.property,b,?_⟩
    change app M.inc D b = (M.Ω 0).obj.map (𝟙 (op D)) a
    rw [CategoryTheory.Functor.map_id]
    exact hb
  · intro n
    apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    intro x
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact stalkExactOfLocal (fun D a ha y => hs n D a ha y y.property) (w n) x

variable [FiniteDimensional ℝ E]

lemma familiesFine (A : VS E) (U : Opens E) : Fine (G A) U := by
  intro W hw
  obtain ⟨a,ha,hs,he⟩ := SmoothWeights.partition W hw
  let T := fun i => scale A (a i)
  have zero (i : ℕ) (D : Opens E) (hz : ∀ y ∈ D, a i y = 0) : ZeroOn (T i) D := by
    apply local_at
    intro V l s
    funext x
    change (a i x : ℂ) • s x = 0
    rw [hz x (l x.property),Complex.ofReal_zero,zero_smul]
  refine ⟨⟨T,fun i => ?_,fun x => ?_⟩⟩
  · rcases hs i with e|⟨x,hx⟩
    · exact Or.inl (zero i U fun y _ => congrFun e y)
    · refine Or.inr ⟨x,fun y hy => ⟨⟨_,(isClosed_tsupport (a i)).isOpen_compl⟩,
        fun h => hy (hx h),zero i _ ?_⟩⟩
      exact fun z hz => Function.notMem_support.mp fun e => hz (subset_tsupport _ e)
  · obtain ⟨N,hn⟩ := he x x.property
    obtain ⟨D,hD,ho,hx⟩ := mem_nhds_iff.mp hn
    refine ⟨⟨D,ho⟩,hx,N,fun i hi => zero i _ (fun y hy => (hD hy).1 i hi),sum_at T _ N ?_⟩
    intro B l s
    funext y
    rw [Finset.sum_apply]
    change ∑ i ∈ Finset.range N, (a i y : ℂ) • s y = s y
    rw [← Finset.sum_smul,← Complex.ofReal_sum,(hD (l y.property)).2,Complex.ofReal_one,one_smul]

lemma injFine (U : Opens E) (J : VS E) (h : Injective J) : Fine J U :=
  (familiesFine J U).retract (j J) (Injective.factorThru (𝟙 J) (j J))
    (Injective.comp_factorThru _ _)

lemma formsFine (V : Type u) [AddCommGroup V] [Module ℂ V] (U : Opens E) (k : ℕ) :
    Fine ((LocalSections.model E V).Ω k) U := by
  intro W hw
  obtain ⟨T,hs,he⟩ := LocalSections.form_fine V k W hw
  refine ⟨⟨T,fun i => ?_,fun x => ?_⟩⟩
  · rcases hs i with e|⟨x,hx⟩
    · left
      rw [e]
      exact local_at _ _ (fun _ _ _ => rfl)
    · refine Or.inr ⟨x,fun y hy => ?_⟩
      obtain ⟨D,hd,hz⟩ := hx y hy
      refine ⟨D,hd,local_at _ _ ?_⟩
      intro B l s
      unfold app
      rw [hz B l]
      rfl
  · obtain ⟨D,hx,N,hn⟩ := he x x.property
    refine ⟨D,hx,N,fun i hi => local_at _ _ ?_,sum_at T D N fun B l => (hn B l).2⟩
    intro B l s
    unfold app
    rw [(hn B l).1 i hi]
    rfl

end Shift

attribute [local instance] FormsSpec.vecFiltered
/-- The smooth de Rham resolution and its cohomology for arbitrary complex fibers. -/
theorem complexForms : FormsSpec.deRham.{u} := by
  intro E _ _ _ V _ _
  let M := LocalSections.model E V
  obtain ⟨hr,hp⟩ := complexFormsResolution E V
  refine ⟨M,hr,fun U => ?_⟩
  have hf := Shift.formsFine V U
  have hc : comparison M U := by
    intro I k
    obtain ⟨e⟩ := Shift.formCompute M hr hf k
    obtain ⟨d⟩ := Shift.injCompute I (fun n => Shift.injFine U _ (I.injective n)) k
    exact ⟨e.trans d.symm⟩
  exact ⟨fun k => Shift.vanishing (hf k) (Shift.injFine U),hc,
    fun h => M.calculate hc h (hp U h)⟩

end JointExpansions.AN19
