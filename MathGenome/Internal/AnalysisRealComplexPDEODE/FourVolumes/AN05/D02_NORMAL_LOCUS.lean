import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NORMAL_LOCUS
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Denominator
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Endomorphisms
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IntegralWeak
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoherentSupport
import Mathlib.RingTheory.Finiteness.Ideal

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Denominator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Endomorphisms
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.IntegralWeak
noncomputable section
open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open scoped nonZeroDivisors
universe u
namespace FourVolumes.AN05.NormalLocus
open Endo
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {R : Type u} [CommRing R]

private lemma descent (b : R) (hb : b ∈ R⁰) (fg : (rootIdeal b).FG)
    (den : ∀ q : FractionRing R, IsIntegral R q → ∃ a, q * embed b = embed a)
    (test : ∀ a, Numerator b a → b ∣ a) :
    ∀ q : FractionRing R, IsIntegral R q → ∃ a, q = embed a := by
  have inj : Function.Injective (embed (R := R)) := IsFractionRing.injective R _
  have unit : IsUnit (embed b) := IsLocalization.map_units (FractionRing R) (⟨b,hb⟩ : R⁰)
  have step (q : FractionRing R) (hq : IsIntegral R q)
      (mul : ∀ s ∈ rootIdeal b, ∃ a, q * embed s = embed a) : ∃ a, q = embed a := by
    obtain ⟨a,ha⟩ := den q hq
    suffices hn : Numerator b a by
      obtain ⟨c,rfl⟩ := test a hn
      refine ⟨c,unit.mul_right_cancel ?_⟩
      rw [ha,map_mul,mul_comm]
    intro s hs
    obtain ⟨t,ht⟩ := mul s hs
    refine ⟨t,?_,inj ?_⟩
    · obtain ⟨n,hn⟩ := hs
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hn
      obtain ⟨d,hd⟩ := den (q ^ (n+n)) (hq.pow _)
      refine ⟨n+n,Ideal.mem_span_singleton.mpr ⟨d * (c*c),inj ?_⟩⟩
      rw [map_pow,← ht,mul_pow,← map_pow, pow_add s,hc,map_mul,map_mul,map_mul,
        map_mul,map_mul,← hd]
      ac_rfl
    · rw [map_mul,map_mul,← ha,← ht]
      ac_rfl
  obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {b}) fg
  have descend : ∀ k : ℕ, (∀ s ∈ rootIdeal b ^ k, ∀ q : FractionRing R, IsIntegral R q →
      ∃ a, q * embed s = embed a) → ∀ q : FractionRing R, IsIntegral R q → ∃ a, q = embed a := by
    intro k
    induction k with
    | zero =>
      intro h q hq
      simpa using h 1 (by simp) q hq
    | succ k ih =>
      intro h
      apply ih
      intro s hs q hq
      apply step _ (hq.mul (isIntegral_algebraMap (x := s)))
      intro t ht
      rw [mul_assoc, ← map_mul]
      apply h _ _ q hq
      rw [pow_succ]
      exact Ideal.mul_mem_mul hs ht
  apply descend n
  intro s hs q hq
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (hn hs)
  obtain ⟨a,ha⟩ := den q hq
  exact ⟨a*c,by rw [map_mul,← mul_assoc,ha,map_mul]⟩

variable {X : TopCat.{u}} (A : ComplexSpace X) {U V : Opens X}

private lemma localTest (iw : Expected.integralWeak.{u}) (red : SpaceReduced A)
    (h : Scalars A.ring U) (y : U)
    (hb : atGerm A h y ∈ (LocalAnalyticRing A y.val)⁰)
    (fg : (rootIdeal (atGerm A h y)).FG)
    (desc : StalkDescription (atGerm A h y))
    (den : ∀ (V : Opens X), y.val ∈ V → ∀ f : weakSections A V,
          ∃ (W : Opens X) (_ : y.val ∈ W) (i : W ≤ U) (j : W ≤ V) (g : Scalars A.ring W),
            A.ring.obj.map (homOfLE (show regPart A W ≤ W from inf_le_left)).op g =
              A.ring.obj.map (homOfLE (show regPart A W ≤ U from inf_le_left.trans i)).op h *
                (weakRestriction A (homOfLE j) f).val) :
    NormalAt A y.val ↔ ∀ a, Numerator (atGerm A h y) a → atGerm A h y ∣ a := by
  let b := atGerm A h y
  obtain ⟨i,j,hi,_,hj,comp,integ,norm⟩ := iw A red y.val
  have ji (a) : j (i a) = embed a := DFunLike.congr_fun comp a
  rw [← norm]
  constructor
  · intro sur a ha
    have unit : IsUnit (embed b) := IsLocalization.map_units _ (⟨b,hb⟩ :
      (LocalAnalyticRing A y.val)⁰)
    obtain ⟨c,hc⟩ := unit.exists_left_inv
    have eq : embed a * c * embed b = embed a := by rw [mul_assoc,hc,mul_one]
    have hq := desc.2.2.2 _ ((desc.2.2.1 _).mpr ⟨a,ha,eq⟩)
    obtain ⟨w,hw⟩ := (integ _).mpr hq
    obtain ⟨d,rfl⟩ := sur w
    refine ⟨d,IsFractionRing.injective _ (meromorphicStalk A y.val) ?_⟩
    change embed a = embed (b*d)
    rw [map_mul,mul_comm,← ji d,hw,eq]
  intro test w
  suffices hd : ∀ q : meromorphicStalk A y.val, IsIntegral (LocalAnalyticRing A y.val) q →
      ∃ a, q * embed b = embed a by
    obtain ⟨a,ha⟩ := descent b hb fg hd test (j w) ((integ _).mp ⟨w,rfl⟩)
    exact ⟨a,hj ((ji a).trans ha.symm)⟩
  intro q hq
  obtain ⟨z,rfl⟩ := (integ _).mpr hq
  obtain ⟨V,hv,f,rfl⟩ := exists_germ_eq (weakSheaf A).obj z
  obtain ⟨W,hw,k,l,g,e⟩ := den V hv f
  obtain ⟨p,hp,ip⟩ := hi U y.property h
  obtain ⟨t,ht,it⟩ := hi W hw g
  refine ⟨atGerm A g ⟨y.val,hw⟩,?_⟩
  rw [mul_comm,← ji,← ji,← map_mul]
  apply congrArg j
  unfold atGerm b
  rw [ip,it,← germ_res_apply (weakSheaf A).obj (homOfLE k) y.val hw p,
    ← germ_res_apply (weakSheaf A).obj (homOfLE l) y.val hw f,← map_mul]
  apply congrArg (germ (weakSheaf A).obj W y.val hw)
  apply Subtype.ext
  change A.ring.obj.map (regIncl A (homOfLE k)).op p.val *
    (weakRestriction A (homOfLE l) f).val = t.val
  rw [ht,e,hp,← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

private lemma pairEval (s : Fin 2 → Scalars A.ring U) (k : V ≤ U)
    (a : Fin 2 → Scalars A.ring V) (y : V) :
    atGerm A (familyMap (SheafOfModules.unit A.ring) s k a) y =
    atGerm A (a 0) y * atGerm A (s 0) ⟨y.val,k y.property⟩ +
    atGerm A (a 1) y * atGerm A (s 1) ⟨y.val,k y.property⟩ := by
  change atGerm A (∑ i, a i * A.ring.obj.map (homOfLE k).op (s i)) y = _
  unfold atGerm
  rw [Fin.sum_univ_two,map_add,map_mul,map_mul,germ_res_apply,germ_res_apply]

private lemma pairTest (s : Fin 2 → Scalars A.ring U) (k : V ≤ U)
    (rel : finiteRelationsOn (SheafOfModules.unit A.ring) s k) :
    ∃ (m : ℕ) (t : Fin m → Scalars A.ring V), ∀ y : V,
      (¬ atGerm A (s 1) ⟨y.val,k y.property⟩ ∣ atGerm A (s 0) ⟨y.val,k y.property⟩) ↔
      ∀ j, VanishesAt A (t j) y := by
  obtain ⟨m,r,hr⟩ := rel
  refine ⟨m,fun j => (r j).val 0,fun y => ?_⟩
  constructor
  · intro hn j hu
    have e := pairEval A s k (r j).val y
    have z : familyMap (SheafOfModules.unit A.ring) s k (r j).val = 0 := (r j).property
    rw [z] at e
    have hz : atGerm A (0 : Scalars A.ring V) y = 0 := map_zero _
    change IsUnit (atGerm A ((r j).val 0) y) at hu
    apply hn
    apply hu.dvd_mul_left.mp
    refine ⟨-atGerm A ((r j).val 1) y,?_⟩
    rw [mul_neg,mul_comm (atGerm A (s 1) _)]
    exact eq_neg_of_add_eq_zero_left (e.symm.trans hz)
  intro van hd
  obtain ⟨c,hc⟩ := hd
  obtain ⟨W,l,hw,d,ed⟩ := exists_le_germ_eq A.ring.obj c y.property
  let a : Fin 2 → Scalars A.ring W := ![1,-d]
  let F := SheafOfModules.unit A.ring
  have eq : germ A.ring.obj W y.val hw (familyMap F s (l.trans k) a) =
      germ A.ring.obj W y.val hw 0 := by
    rw [map_zero]
    change atGerm A (familyMap F s (l.trans k) a) ⟨y.val,hw⟩ = 0
    rw [pairEval,hc]
    have e0 : atGerm A (a 0) ⟨y.val,hw⟩ = 1 := map_one (germ A.ring.obj W y.val hw).hom
    have e1 : atGerm A (a 1) ⟨y.val,hw⟩ = -c :=
      (map_neg (germ A.ring.obj W y.val hw).hom d).trans (congrArg Neg.neg ed)
    rw [e0,e1,one_mul,neg_mul,mul_comm c,add_neg_cancel]
  obtain ⟨T,ht,i,j,e⟩ := germ_eq A.ring.obj y.val hw hw _ _ eq
  rw [map_zero] at e
  have mem : restrictTuple A.ring i.le a ∈ relations F s ((i.le.trans l).trans k) := by
    change familyMap F s _ _ = 0
    rw [← familyMap_restrict F s (l.trans k) i.le a]
    exact e
  obtain ⟨D,p,hD,b,eb⟩ := hr T (i.le.trans l) ⟨_,mem⟩ y.val ht
  have es := congrArg (fun z => germ A.ring.obj D y.val hD (z 0)) eb
  dsimp only at es
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictTuple, map_sum, map_mul,
    germ_res_apply] at es
  let _ : CommRing (analyticStalk A.ring y.val) := inferInstanceAs (CommRing (LocalAnalyticRing A y.val))
  let _ := A.localRing y.val
  have un : IsUnit (∑ j, germ A.ring.obj D y.val hD (b j) *
      germ A.ring.obj V y.val y.property ((r j).val 0)) := by
    rw [es]
    change IsUnit (germ A.ring.obj W y.val hw 1)
    rw [map_one]
    exact isUnit_one
  obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum un
  exact van j (isUnit_of_mul_isUnit_right hj)

private def Equations (x : U) (P : U → Prop) : Prop :=
  ∃ (W : Opens X) (k : W ≤ U), x.val ∈ W ∧
    ∃ (m : ℕ) (s : Fin m → Scalars A.ring W), ∀ y : W,
      P ⟨y.val,k y.property⟩ ↔ ∀ j, VanishesAt A (s j) y

private lemma unionEq (x : U) (P Q : U → Prop) (p : Equations A x P)
    (q : Equations A x Q) : Equations A x (fun y => P y ∨ Q y) := by
  obtain ⟨W,k,hw,m,s,hs⟩ := p
  obtain ⟨T,l,ht,n,t,ht'⟩ := q
  let e := (Fintype.equivFin (Fin m × Fin n)).symm
  let i : W ⊓ T ≤ W := inf_le_left
  let j : W ⊓ T ≤ T := inf_le_right
  refine ⟨W ⊓ T,i.trans k,⟨hw,ht⟩,_,fun a =>
    A.ring.obj.map (homOfLE i).op (s (e a).1) *
    A.ring.obj.map (homOfLE j).op (t (e a).2),fun y => ?_⟩
  refine (or_congr (hs ⟨y.val,i y.property⟩) (ht' ⟨y.val,j y.property⟩)).trans ?_
  let _ : CommRing (analyticStalk A.ring y.val) := inferInstanceAs (CommRing (LocalAnalyticRing A y.val))
  simp only [VanishesAt,map_mul,germ_res_apply,IsUnit.mul_iff]
  constructor
  · rintro (h|h) a ha
    · exact h _ ha.1
    · exact h _ ha.2
  · intro h
    by_cases hp : ∀ a, VanishesAt A (s a) ⟨y.val,i y.property⟩
    · exact Or.inl hp
    obtain ⟨a,ha⟩ := not_forall.mp hp
    right
    intro b hb
    obtain ⟨c,hc⟩ := e.surjective (a,b)
    apply h c
    rw [hc]
    exact ⟨not_not.mp ha,hb⟩

private lemma finiteUnionEq {m : ℕ} (x : U) (P : Fin m → U → Prop)
    (p : ∀ i, Equations A x (P i)) :
    Equations A x (fun y => ∃ i, P i y) := by
  suffices h : ∀ S : Finset (Fin m), Equations A x (fun y => ∃ i ∈ S, P i y) by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨U,le_rfl,x.property,1,fun _ => 1,fun y => ?_⟩
    simp [VanishesAt]
  | @insert a S _ ih =>
    simpa only [Finset.exists_mem_insert] using unionEq A x _ _ (p a) ih

private lemma radicalFG (h : Scalars A.ring U)
    (coh : CoherentOn A (Vanishing A h))
    (eq : ∀ (x : U) a, Vanishing A h x a ↔ a ∈ rootIdeal (atGerm A h x))
    (x : U) : (rootIdeal (atGerm A h x)).FG := by
  obtain ⟨V,k,hx,m,s,hs⟩ := coh.1 x
  have e : rootIdeal (atGerm A h x) =
      Ideal.span (Set.range fun j => atGerm A (s j) ⟨x.val,hx⟩) := by
    ext a
    exact (eq x a).symm.trans (hs ⟨x.val,hx⟩ a)
  rw [e]
  exact Submodule.fg_span (Set.finite_range _)

end FourVolumes.AN05.NormalLocus
namespace FourVolumes.AN05
open Endo NormalLocus
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

theorem normalLocus_conditional (den : Expected.denominator.{u})
    (endo : Expected.endomorphisms.{u}) (iw : Expected.integralWeak.{u}) :
    Expected.normalLocus.{u} := by
  intro X A red
  suffices ha : SpaceAnalyticSubset A {x | ¬ NormalAt A x} from
    ⟨CoherentSupport.closedOfAnalytic A ha,ha⟩
  intro x
  obtain ⟨U,hx,h,hd⟩ := den A red x
  have reg (y : U) : atGerm A h y ∈ (LocalAnalyticRing A y.val)⁰ :=
    (hd y.val y.property).1.mem_nonZeroDivisors
  obtain ⟨coh,eq,num,desc⟩ := endo A red U h reg
  obtain ⟨V,k,hv,m,s,hs⟩ := num.1 ⟨x,hx⟩
  let b := A.ring.obj.map (homOfLE k).op h
  have eb (y : V) : atGerm A b y = atGerm A h ⟨y.val,k y.property⟩ :=
    germ_res_apply A.ring.obj (homOfLE k) y.val y.property h
  have gen (j : Fin m) (y : V) :
      Numerator (atGerm A h ⟨y.val,k y.property⟩) (atGerm A (s j) y) :=
    (hs y _).mpr (Ideal.subset_span ⟨j,rfl⟩)
  let P := fun (j : Fin m) (y : V) => ¬ atGerm A b y ∣ atGerm A (s j) y
  have equations (j : Fin m) : Equations A ⟨x,hv⟩ (P j) := by
    let t : Fin 2 → Scalars A.ring V := ![s j,b]
    have mem : ∀ i (y : V), Numerator (atGerm A h ⟨y.val,k y.property⟩) (atGerm A (t i) y) := by
      intro i y
      fin_cases i
      · exact gen j y
      · change Numerator _ (atGerm A b y)
        rw [eb]
        exact fun a ha => ⟨a,ha,rfl⟩
    obtain ⟨W,l,hw,rel⟩ := num.2 V k 2 t mem x hv
    exact ⟨W,l,hw,pairTest A t l rel⟩
  obtain ⟨W,l,hw,n,t,ht⟩ := finiteUnionEq A ⟨x,hv⟩ P equations
  refine ⟨W,hw,n,t,fun z => ?_⟩
  let y : V := ⟨z.val,l z.property⟩
  let w : U := ⟨y.val,k y.property⟩
  refine Iff.trans ?_ (ht z)
  change (¬ NormalAt A w.val) ↔ ∃ j, P j y
  rw [localTest A iw red h w (reg w) (radicalFG A h coh eq w) (desc w)
    (hd w.val w.property).2]
  constructor
  · intro hn
    by_contra none
    apply hn
    intro a ha
    apply Ideal.mem_span_singleton.mp
    have le : Ideal.span (Set.range fun j => atGerm A (s j) y) ≤
        Ideal.span {atGerm A h w} := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply Ideal.mem_span_singleton.mpr
      rw [← show atGerm A b y = atGerm A h w from eb y]
      exact not_not.mp (fun bad => none ⟨j,bad⟩)
    exact le ((hs y a).mp ha)
  · rintro ⟨j,hj⟩ hall
    apply hj
    rw [eb]
    exact hall _ (gen j y)

end FourVolumes.AN05

universe v8_closure_095964917f3cbe1a_u0
theorem _root_.«FourVolumes».«AN05».«normalLocus» : _root_.«FourVolumes».«AN05».«Expected».«normalLocus».{v8_closure_095964917f3cbe1a_u0} :=
  @_root_.«FourVolumes».«AN05».«normalLocus_conditional».{v8_closure_095964917f3cbe1a_u0} (@_root_.«FourVolumes».«AN05».«denominator».{v8_closure_095964917f3cbe1a_u0}) (@_root_.«FourVolumes».«AN05».«endomorphisms».{v8_closure_095964917f3cbe1a_u0}) (@_root_.«FourVolumes».«AN05».«integralWeak».{v8_closure_095964917f3cbe1a_u0})
