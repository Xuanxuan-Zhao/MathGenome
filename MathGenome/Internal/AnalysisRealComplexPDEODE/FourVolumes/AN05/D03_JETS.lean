import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_JETS
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Sheaves.SheafOfFunctions

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_EXTENSION
noncomputable section
open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf Filter Topology
namespace FourVolumes.AN05.Jets
open Operations Oka
open scoped Classical Pointwise
attribute [local instance] stalkComm
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} (A : ComplexSpace X) (d : X → ℕ)

abbrev Q (x : X) := Jet A x (d x)
abbrev π (x : X) := Ideal.Quotient.mk (power A x (d x))

def products : X.Presheaf RingCat where
  obj U := RingCat.of ((x : U.unop) → Q A d x.val)
  map {U V} i := RingCat.ofHom ({
    toFun := fun s x => s ⟨x.val,i.unop.le x.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl } :
      ((x : U.unop) → Q A d x.val) →+* ((x : V.unop) → Q A d x.val))
  map_id _ := rfl
  map_comp _ _ := rfl

def productSheaf : Rings X :=
  ⟨products A d,by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.Presheaf.toTypes_isSheaf X (Q A d)⟩

def proj : A.ring ⟶ productSheaf A d where
  hom.app U := RingCat.ofHom (RingHom.pi fun x : U.unop =>
    (π A d x.val).comp (st A.ring U.unop x.val x.property))
  hom.naturality {U V} i := by
    ext s
    exact funext fun x : V.unop => congrArg (π A d x.val)
      (stRes A.ring i.unop.le x.property s)

abbrev M : Modules A.ring :=
  (SheafOfModules.pushforward (F := 𝟭 (Opens X)) (R := productSheaf A d)
    (S := A.ring) (proj A d)).obj (reg (productSheaf A d))

def q : reg A.ring ⟶ M A d :=
  SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Opens X)) (R := productSheaf A d)
    (S := A.ring) (proj A d)

variable {U V : Opens X}

def isolated : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, y ≠ x → d y = 0

lemma localLift (hd : isolated d) (t : Sections (M A d) U) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ s : Scalars A.ring V,
      act (q A d) V s = restrict (M A d) h t := by
  let b : (y : U) → Q A d y.val := t
  obtain ⟨D,hD,H⟩ := hd x
  obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (b ⟨x,hx⟩)
  obtain ⟨V,i,hv,s,hs⟩ := exists_le_germ_eq A.ring.obj g
    (show x ∈ U ⊓ D from ⟨hx,hD⟩)
  refine ⟨V,i.trans inf_le_left,hv,s,?_⟩
  apply funext
  rintro ⟨y,hy⟩
  change π A d y (st A.ring V y hy s) = b ⟨y,(i hy).1⟩
  by_cases e : y = x
  · subst y
    exact (congrArg (π A d x) hs).trans hg
  · have ht : power A y (d y) = ⊤ := by rw [H y (i hy).2 e]; simp [power]
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (b ⟨y,(i hy).1⟩)
    rw [← ha]
    apply Ideal.Quotient.eq.mpr
    rw [ht]
    trivial

lemma spanPow {R : Type} [CommRing R] (s : Set R) (k : ℕ) :
    Ideal.span (s ^ k) = Ideal.span s ^ k := by
  induction k with
  | zero => simp [Ideal.span_one]
  | succ k ih => rw [pow_succ,← Ideal.span_mul_span,ih,pow_succ]

lemma generators (hA : IsStein A) (hd : isolated d) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (m : ℕ) (b : Vec A.ring U m),
      ∀ y : X, ∀ hy : y ∈ U, power A y (d y) =
        Ideal.span (Set.range fun j => st A.ring U y hy (b j)) := by
  obtain ⟨D,hD,H⟩ := hd x
  obtain ⟨n,e,hx,F,hF⟩ := hA.2.2.2.2 x
  let U := D ⊓ e.domain
  let a : e.domain := ⟨x,hx⟩
  let f : Vec A.ring U n := fun j =>
    rs A.ring le_top (F j) - rs A.ring inf_le_right (A.scalar e.domain (e.coord a j))
  have fin (k : ℕ) : (Set.range f ^ k).Finite := by
    induction k with
    | zero => rw [pow_zero,← Set.singleton_one]; exact Set.finite_singleton _
    | succ k ih => rw [pow_succ]; exact ih.mul (Set.finite_range f)
  obtain ⟨m,b,_,hb⟩ := (fin (d x)).fin_param
  refine ⟨U,⟨hD,hx⟩,m,b,?_⟩
  intro y hy
  let z : e.domain := ⟨y,hy.2⟩
  let p := st A.ring U y hy
  change _ = Ideal.span (Set.range (p ∘ b))
  rw [Set.range_comp,hb,Set.image_pow,spanPow,← Set.range_comp]
  obtain ⟨v,_,hv,hc,hu,hker⟩ := (SpaceCharts.chartAlgebra e z).2
  have diff (j : Fin n) : p (f j) =
      globalGerm A (F j) y - st A.ring e.domain y hy.2 (A.scalar e.domain (e.coord a j)) := by
    unfold p f
    rw [map_sub,stRes,stRes]
    rfl
  by_cases he : y = x
  · subst y
    change power A x (d x) = Ideal.span (Set.range (p ∘ f)) ^ d x
    have eq (j : Fin n) : p (f j) =
        e.proj a (translateGerm 0 (e.coord a) (coordinateGerm j)) := by
      obtain ⟨g,hg,hg'⟩ := hF a j
      let c := ambientGerm (fun _ : Cn n => e.coord a j) isOpen_univ
        ((holomorphicIff isOpen_univ).2 (differentiableOn_const _)) (e.coord a) (Set.mem_univ _)
      rw [diff,← show e.proj a g = globalGerm A (F j) x from hg']
      change e.proj a g - germ A.ring.obj e.domain a.val a.property (A.scalar e.domain _) = _
      rw [← e.constants a _ c rfl,← map_sub]
      congr 1
      apply Subtype.ext
      change g.val - c.val = _
      rw [hg]
      exact Germ.coe_eq.mpr (show (fun w : Cn n => w j - e.coord a j) =ᶠ[𝓝 (e.coord a)]
        (fun w => (w - e.coord a + 0) j) from Eventually.of_forall fun w => by simp)
    have ker : power A x 1 = RingHom.ker v := by
      unfold power
      rw [pow_one]
      exact Ideal.ext fun t => (hu t).symm
    have pw : power A x (d x) = power A x 1 ^ d x := by simp [power]
    rw [pw,ker,hker]
    exact congrArg (fun g : Fin n → St A x => Ideal.span (Set.range g) ^ d x)
      (funext eq).symm
  · have ne : e.coord z ≠ e.coord a := fun h => he (congrArg Subtype.val (e.embedding.injective h))
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    obtain ⟨g,hg,hg'⟩ := hF z j
    have unit : IsUnit (p (f j)) := by
      by_contra h
      have h0 := (hu _).mpr h
      rw [diff,map_sub,← show e.proj z g = globalGerm A (F j) y from hg',hv] at h0
      have val : germValue (e.coord z) g = e.coord z j := by
        change Germ.valueRingHom g.val = _
        rw [hg]
        rfl
      exact hj (sub_eq_zero.mp ((congrArg₂ (· - ·) val (hc (e.coord a j))).symm.trans h0))
    have top : Ideal.span (Set.range (p ∘ f)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self j)) unit
    rw [top,H y hy.1 he]
    simp [power,← Ideal.one_eq_top]

lemma single (h : V ≤ U) (a : Vec A.ring V 1) :
    familyMap (M A d) (fun _ : Fin 1 => act (q A d) U (1 : Scalars A.ring U)) h a =
      act (q A d) V (a 0) := by
  rw [← amap]
  apply congrArg (act (q A d) V)
  change (∑ i, a i * A.ring.obj.map (homOfLE h).op 1) = a 0
  simp

lemma presentation (hA : IsStein A) (hd : isolated d) : finitelyPresented (M A d) := by
  intro x
  obtain ⟨U,hx,m,b,hb⟩ := generators A d hA hd x
  let s : Fin 1 → Sections (M A d) U := fun _ => act (q A d) U (1 : Scalars A.ring U)
  refine ⟨U,hx,1,s,?_,?_⟩
  · intro V h t y hy
    obtain ⟨W,k,hw,a,ha⟩ := localLift A d hd t y hy
    exact ⟨W,k,hw,fun _ => a,(single A d (k.trans h) (fun _ => a)).trans ha⟩
  let B : Fin m → Vec A.ring U 1 := fun j _ => b j
  have rel (j) : B j ∈ relations (M A d) s le_rfl := by
    change familyMap (M A d) s le_rfl (B j) = 0
    unfold s
    rw [single]
    apply funext
    intro y
    change π A d y.val (st A.ring U y.val y.property (b j)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hb y.val y.property]
    exact Ideal.subset_span (Set.mem_range_self j)
  refine ⟨m,fun j => ⟨_,rel j⟩,?_⟩
  intro W k a y hy
  have ha : familyMap (M A d) s k a.val = 0 := a.property
  unfold s at ha
  rw [single] at ha
  have mem : st A.ring W y hy (a.val 0) ∈ power A y (d y) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrFun ha (⟨y,hy⟩ : W))
  rw [hb y (k hy)] at mem
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  obtain ⟨L,o,hl,t,ht⟩ := common hy (fun L => Scalars A.ring L)
    (fun j L _ z => ∀ h : y ∈ L, st A.ring L y h z = c j)
    (fun j L _ z hz N p => ⟨rs A.ring p z,fun hn => (stRes A.ring p hn z).trans (hz _)⟩)
    (fun j => by
      obtain ⟨N,i,hn,z,hz⟩ := exists_le_germ_eq A.ring.obj (c j) hy
      exact ⟨N,i,hn,z,fun _ => hz⟩)
  obtain ⟨N,p,hn,e⟩ := stEq (mix B (o.trans k) t) (restrictTuple A.ring o a.val) hl (by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1),coord,stComb]
    change (∑ j, st A.ring L y hl (t j) * st A.ring U y _ (b j)) =
      st A.ring L y hl (rs A.ring o (a.val 0))
    simp only [ht,stRes,hc])
  refine ⟨N,p.trans o,hn,restrictTuple A.ring p t,?_⟩
  rw [mixRes,rt] at e
  exact e

lemma epi (hd : isolated d) : modEpi (q A d) := by
  apply (locally_surjective_iff_surjective_on_stalks _).mp
  apply (isLocallySurjective_iff _).mpr
  intro U t x hx
  obtain ⟨V,h,hv,s,hs⟩ := localLift A d hd t x hx
  exact ⟨V,h,⟨s,hs⟩,hv⟩

end FourVolumes.AN05.Jets

namespace FourVolumes.AN05
open Jets Operations
open scoped Classical
attribute [local instance] Jets.stalkComm
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

theorem discreteJets_conditional (extend : Expected.quotientExtension) :
    Expected.discreteJets := by
  intro X A hA S hS hdisc k _ t
  let data (x : X) : Σ n, Jet A x n :=
    if h : x ∈ S then ⟨k ⟨x,h⟩,t ⟨x,h⟩⟩ else ⟨0,0⟩
  let d : X → ℕ := fun x => (data x).1
  have hd : isolated d := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨U,o,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc x h
      refine ⟨⟨U,o⟩,show x ∈ U from
        (show x ∈ U ∩ S by rw [e]; exact Set.mem_singleton _).1,?_⟩
      intro y hy ne
      have hn : y ∉ S := fun m => ne (show y ∈ ({x} : Set X) from e ▸
        (show y ∈ U ∩ S from ⟨hy,m⟩))
      simp [d,data,hn]
    · exact ⟨⟨Sᶜ,hS.isOpen_compl⟩,h,fun y hy _ => by simp [d,data,show y ∉ S from hy]⟩
  have c := Oka.okaSpace A
  have cm := coherentPresentation (M A d) c (presentation A d hA hd)
  let b (x : X) : Q A d x := (data x).2
  obtain ⟨s,hs⟩ := extend A hA (q A d) c cm (Jets.epi A d hd)
    (show (x : (⊤ : Opens X)) → Q A d x.val from fun x => b x.val)
  refine ⟨s,?_⟩
  rintro ⟨x,hx⟩
  have he : Ideal.Quotient.mk (power A x (d x)) (globalGerm A s x) = b x :=
    congrFun hs (⟨x,trivial⟩ : (⊤ : Opens X))
  let realized (v : Σ n, Jet A x n) : Prop :=
    Ideal.Quotient.mk (power A x v.1) (globalGerm A s x) = v.2
  change realized (data x) at he
  unfold data at he
  rw [dite_eq_left hx] at he
  exact he

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«discreteJets» : _root_.«FourVolumes».«AN05».«Expected».«discreteJets» :=
  @_root_.«FourVolumes».«AN05».«discreteJets_conditional» (@_root_.«FourVolumes».«AN05».«quotientExtension»)
