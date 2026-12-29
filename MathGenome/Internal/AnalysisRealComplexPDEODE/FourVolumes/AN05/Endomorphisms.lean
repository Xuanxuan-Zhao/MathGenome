import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_IDEAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Radical
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Endomorphisms
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_IDEAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Radical
noncomputable section
open CategoryTheory TopologicalSpace Filter Topology Polynomial
open scoped nonZeroDivisors
universe u
namespace FourVolumes.AN05.Endo
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

section
variable {R : Type u} [CommRing R] {I : Ideal R} {q : FractionRing R}

lemma action (hq : Preserves I q) : ∃! f : Module.End R I, Acts I q f := by
  choose t ht e using fun s : I => hq s.val s.property
  have inj := IsFractionRing.injective R (FractionRing R)
  let f : Module.End R I :=
    { toFun := fun s => ⟨t s,ht s⟩
      map_add' := by
        intro s r
        apply Subtype.ext
        apply inj
        change embed (t (s+r)) = embed (t s + t r)
        rw [← e,map_add,← e,← e,Submodule.coe_add,map_add,mul_add]
      map_smul' := by
        intro a s
        apply Subtype.ext
        apply inj
        change embed (t (a • s)) = embed (a * t s)
        rw [← e,map_mul,← e,Submodule.coe_smul_of_tower,smul_eq_mul,map_mul,mul_left_comm] }
  refine ⟨f,e,fun g hg => ?_⟩
  exact LinearMap.ext fun s => Subtype.ext (inj ((hg s).symm.trans (e s)))

lemma polynomial_action {f : Module.End R I} (hf : Acts I q f) (p : R[X]) (s : I) :
    aeval q p * embed s.val = embed ((aeval f p) s).val := by
  induction p using Polynomial.induction_on generalizing s with
  | C a =>
    rw [aeval_C,aeval_C]
    exact (map_mul embed a s.val).symm
  | add p r hp hr =>
    rw [map_add,map_add,add_mul,hp,hr]
    exact (map_add embed _ _).symm
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval f),aeval_X,aeval_X,mul_assoc,hf,ih]
    rfl

lemma describe (b : R) (hb : b ∈ R⁰) (fg : (rootIdeal b).FG) : StalkDescription b := by
  let B : rootIdeal b := ⟨b,Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))⟩
  have unit : IsUnit (embed b) := IsLocalization.map_units (FractionRing R) (⟨b,hb⟩ : R⁰)
  have inj := IsFractionRing.injective R (FractionRing R)
  refine ⟨?_,?_,?_,?_⟩
  · intro f
    obtain ⟨q,e⟩ := unit.dvd (a := embed (f B).val)
    have eq : q * embed b = embed (f B).val := (mul_comm _ _).trans e.symm
    refine ⟨q,fun s => unit.mul_right_cancel ?_,fun r hr =>
      unit.mul_right_cancel ((hr B).trans eq.symm)⟩
    have h : s.val * (f B).val = b * (f s).val := by
      have h' : s.val • B = b • s := Subtype.ext (mul_comm _ _)
      have H := congrArg f h'
      rw [map_smul,map_smul] at H
      exact congrArg Subtype.val H
    rw [mul_right_comm,eq,← map_mul,← map_mul,mul_comm _ s.val,h,mul_comm]
  · intro q
    exact ⟨action,fun ⟨f,hf,_⟩ s hs => ⟨_,(f ⟨s,hs⟩).property,hf ⟨s,hs⟩⟩⟩
  · intro q
    constructor
    · intro h
      obtain ⟨a,_,e⟩ := h b B.property
      refine ⟨a,fun s hs => ?_,e⟩
      obtain ⟨t,ht,d⟩ := h s hs
      refine ⟨t,ht,inj ?_⟩
      change embed (a*s) = embed (b*t)
      rw [map_mul,map_mul,← e,← d,mul_assoc,mul_left_comm]
    · rintro ⟨a,ha,e⟩ s hs
      obtain ⟨t,ht,d⟩ := ha s hs
      refine ⟨t,ht,unit.mul_right_cancel ?_⟩
      rw [mul_right_comm,e,← map_mul,d,map_mul,mul_comm]
  · intro q h
    obtain ⟨f,hf,_⟩ := action h
    let _ : Module.Finite R (rootIdeal b) := Module.Finite.iff_fg.mpr fg
    obtain ⟨p,hp,he⟩ := Algebra.IsIntegral.isIntegral (R := R) f
    refine ⟨p,hp,unit.mul_right_cancel ?_⟩
    change aeval f p = 0 at he
    change aeval q p * embed B.val = 0 * embed B.val
    rw [polynomial_action hf,he,zero_mul]
    exact map_zero embed
end

open Oka SpaceCharts TopCat.Presheaf Operations
variable {n k m : ℕ}

lemma radicalTest (ar : Expected.analyticRadical) (fz : Expected.finiteZeroGerm)
    (G : Fin k → Rn n) (F : Fin k → Cn n → ℂ) (z : Cn n)
    (hG : ∀ i, (G i).val = (fun w => F i (w+z) : Germ (𝓝 (0 : Cn n)) ℂ))
    (g : Rn n) (f : Cn n → ℂ)
    (hg : g.val = (fun w => f (w+z) : Germ (𝓝 (0 : Cn n)) ℂ)) :
    g ∈ (Ideal.span (Set.range G)).radical ↔ ∀ᶠ w in 𝓝 z, (∀ i, F i w = 0) → f w = 0 := by
  let J := Ideal.span (Set.range G)
  obtain ⟨S,hS,_⟩ := (fz J).1
  have E := ((fz J).2 S hS).1 G (fun i w => F i (w+z)) rfl hG
  rw [← ar J S hS]
  change Germ.LiftRel (fun p c => p → c = 0) S.val g.val ↔ _
  rw [← show _ = S.val from E,hg]
  change (∀ᶠ w in 𝓝 (0 : Cn n), (∀ i, F i (w+z) = 0) → f (w+z) = 0) ↔ _
  constructor
  · intro h
    have t : Tendsto (fun w => w-z) (𝓝 z) (𝓝 0) := by
      simpa using! (continuous_id.sub (continuous_const (y := z))).tendsto z
    simpa using t.eventually h
  · intro h
    exact (show Tendsto (fun w => w+z) (𝓝 0) (𝓝 z) by
      simpa using! (continuous_id.add (continuous_const (y := z))).tendsto (0 : Cn n)).eventually h

lemma familyRadical (rg : Expected.reducedGenerators) (ar : Expected.analyticRadical)
    (fz : Expected.finiteZeroGerm) (G : Fin k → Oka.A n) :
    ∃ m, ∃ B : Fin m → Oka.A n, ∀ᶠ z in 𝓝 (0 : Cn n),
      (Ideal.span (Set.range fun i => ev z (G i))).radical =
        Ideal.span (Set.range fun j => ev z (B j)) := by
  choose F hF using fun i => (G i).property
  let H := fun i => ev 0 (G i)
  obtain ⟨S,hS,_⟩ := (fz (Ideal.span (Set.range H))).1
  have hr := ((fz _).2 S hS).1 H F rfl (fun i => by simpa using! (hF i).self_of_nhds)
  obtain ⟨V,o,h,m,b,hb,gen⟩ := rg S _ hr
  let B := fun j => lift (ambientGerm (b j) o (hb j) 0 h)
  refine ⟨m,B,?_⟩
  have E (j) : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ hz : z ∈ V,
      ev z (B j) = translateGerm z 0 (ambientGerm (b j) o (hb j) z hz) := by
    filter_upwards [spread (B j) (b j) (by rw [ev_lift]; rfl)] with z e hz
    apply Subtype.ext
    change (ev z (B j)).val = (fun w => b j (w-0+z) : Germ (𝓝 (0 : Cn n)) ℂ)
    simpa using! e
  filter_upwards [eventually_all.mpr hF,eventually_all.mpr E,o.eventually_mem h] with z d e hz
  have eq : Ideal.span (Set.range fun j => ev z (B j)) =
      Ideal.comap (translateGerm 0 z) (Ideal.span (Set.range fun j => ambientGerm (b j) o (hb j) z hz)) := by
    rw [← Ideal.map_comap_of_surjective _ (translate_onto z 0) (Ideal.comap _ _)]
    have hcomp (J : Ideal (germRing z)) : Ideal.comap (translateGerm z 0) (Ideal.comap (translateGerm 0 z) J) = J := by
      ext t
      rw [Ideal.mem_comap,Ideal.mem_comap,translate_cancel]
    rw [hcomp,Ideal.map_span,← Set.range_comp]
    exact congrArg (fun f => Ideal.span (Set.range f)) (funext fun j => e j hz)
  rw [eq]
  ext g
  obtain ⟨f,_,hf⟩ := (translateGerm 0 z g).property
  have E' : g.val = (fun w => f (w+z) : Germ (𝓝 (0 : Cn n)) ℂ) := by
    rw [← translate_cancel 0 z g]
    change (translateGerm 0 z g).val.compTendsto (fun w => w-0+z)
      (by simpa using (show Continuous (fun w : Cn n => w-0+z) by fun_prop).tendsto 0) = _
    rw [← hf]
    change (fun w => f (w-0+z) : Germ (𝓝 (0 : Cn n)) ℂ) = _
    simp
  rw [radicalTest ar fz (fun i => ev z (G i)) F z d g f E',Ideal.mem_comap,← gen z hz,← hf]
  rfl

section
variable {R : Type*} [CommRing R]
lemma spanRep {ι : Type} [Fintype ι] (v : ι → R) (a : R) :
    a ∈ Ideal.span (Set.range v) ↔ ∃ c : ι → R, ∑ i, c i * v i = a := by
  exact Submodule.mem_span_range_iff_exists_fun R

lemma spanAppend (v : Fin m → R) (w : Fin k → R) :
    Ideal.span (Set.range (Fin.append v w)) =
      Ideal.span (Set.range v) ⊔ Ideal.span (Set.range w) := by
  rw [← Ideal.span_union]
  congr 1
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simp⟩
    | right i => exact Or.inr ⟨i,by simp⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Fin.castAdd k i,by simp⟩
    · exact ⟨Fin.natAdd m i,by simp⟩
end

/-- Intersect successive colon ideals, projecting the solution generators
for a single row at each stage. -/
lemma colonFamilies (B : Fin m → Oka.A n) (K : Fin k → Oka.A n) (s : Finset (Fin m)) :
    ∃ r, ∃ D : Fin r → Oka.A n, ∀ᶠ z in 𝓝 (0 : Cn n), ∀ a : Rn n,
      (∀ i ∈ s, a * ev z (B i) ∈ Ideal.span (Set.range fun l => ev z (K l))) ↔
        a ∈ Ideal.span (Set.range fun j => ev z (D j)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,fun _ => 1,Eventually.of_forall fun z a => ?_⟩
    simp [spanRep]
  | @insert i s _ ih =>
    obtain ⟨r,D,hD⟩ := ih
    obtain ⟨p,C,hC⟩ := rows n (r+k) (Fin.append (fun j => D j * B i) K)
    let E := fun l => ∑ j : Fin r, C l (Fin.castAdd k j) * D j
    refine ⟨p,E,?_⟩
    filter_upwards [hD,hC] with z d c a
    let J := Ideal.span (Set.range fun l => ev z (K l))
    rw [Finset.forall_mem_insert,d]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨v,hv⟩ := (spanRep _ _).mp h'
      obtain ⟨w,hw⟩ := (spanRep _ _).mp (J.neg_mem h)
      have eq : ∑ l, ev z (Fin.append (fun j => D j * B i) K l) * Fin.append v w l = 0 := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left,Fin.append_right,map_mul,mul_comm _ (v _),mul_comm _ (w _),
          ← mul_assoc,← Finset.sum_mul,hv,hw,add_neg_cancel]
      obtain ⟨u,hu⟩ := c.2 _ eq
      refine (spanRep _ _).mpr ⟨u,?_⟩
      simp only [E,map_sum,map_mul,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,← hu,Fin.append_left,hv]
    · intro h
      have both (l) : ev z (E l) * ev z (B i) ∈ J ∧
          ev z (E l) ∈ Ideal.span (Set.range fun j => ev z (D j)) := by
        have eq := c.1 l
        rw [Fin.sum_univ_add] at eq
        simp only [Fin.append_left,Fin.append_right,map_mul,mul_comm _ (ev z (C l _)),
          ← mul_assoc,← Finset.sum_mul] at eq
        simp only [E,map_sum,map_mul]
        refine ⟨?_,(spanRep _ _).mpr ⟨_,rfl⟩⟩
        rw [eq_neg_of_add_eq_zero_left eq]
        exact J.neg_mem ((spanRep _ _).mpr ⟨_,rfl⟩)
      obtain ⟨u,rfl⟩ := (spanRep _ _).mp h
      rw [Finset.sum_mul]
      exact ⟨J.sum_mem fun l _ => by rw [mul_assoc]; exact J.mul_mem_left _ (both l).1,
        Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (both l).2⟩

section
variable {R : Type} {S : Type u} [CommRing R] [CommRing S]
  (p : R →+* S) (hp : Function.Surjective p)

include hp in
lemma preRoot (b : R) :
    (rootIdeal (p b)).comap p = (Ideal.span {b} ⊔ RingHom.ker p).radical := by
  rw [rootIdeal,Ideal.comap_radical,← Ideal.comap_map_of_surjective' p hp,
    Ideal.map_span,Set.image_singleton]

include hp in
lemma pushSpan (B : Fin m → R) (I : Ideal S) (e : I.comap p = Ideal.span (Set.range B)) :
    I = Ideal.span (Set.range fun i => p (B i)) := by
  rw [← Ideal.map_comap_of_surjective p hp I,e,Ideal.map_span,← Set.range_comp]
  rfl

lemma timesSpan (B : Fin m → S) (b a : S) :
    a ∈ Ideal.span (Set.range fun i => b * B i) ↔
    ∃ t ∈ Ideal.span (Set.range B), a = b * t := by
  simp only [spanRep]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨_,⟨c,rfl⟩,?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    refine ⟨c,?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hp in
lemma preNumerator (B : Fin m → R) (b : R)
    (e : rootIdeal (p b) = Ideal.span (Set.range fun i => p (B i))) (a : R) :
    Numerator (p b) (p a) ↔ ∀ i, a * B i ∈
      Ideal.span (Set.range fun j => b * B j) ⊔ RingHom.ker p := by
  let J := Ideal.span (Set.range fun j => p b * p (B j))
  have E : Ideal.span (Set.range fun j => b * B j) ⊔ RingHom.ker p = J.comap p := by
    rw [← Ideal.comap_map_of_surjective' p hp,Ideal.map_span,← Set.range_comp]
    simp only [Function.comp_def,map_mul,J]
  unfold Numerator
  rw [e,E]
  simp only [Ideal.mem_comap,map_mul,← timesSpan]
  constructor
  · exact fun h i => h _ (Ideal.mem_span_range_self)
  · intro h s hs
    obtain ⟨c,rfl⟩ := (spanRep _ _).mp hs
    rw [Finset.mul_sum]
    exact J.sum_mem fun i _ => by rw [mul_left_comm]; exact J.mul_mem_left _ (h i)

end

lemma quotientFamilies (rg : Expected.reducedGenerators) (ar : Expected.analyticRadical)
    (fz : Expected.finiteZeroGerm) (b : Oka.A n) (G : Fin k → Oka.A n) :
    ∃ m r, ∃ B : Fin m → Oka.A n, ∃ D : Fin r → Oka.A n, ∀ᶠ z in 𝓝 (0 : Cn n),
      ∀ {S : Type u} [CommRing S] (p : Rn n →+* S), Function.Surjective p →
      RingHom.ker p = Ideal.span (Set.range fun i => ev z (G i)) →
      rootIdeal (p (ev z b)) = Ideal.span (Set.range fun i => p (ev z (B i))) ∧
      ∀ a, Numerator (p (ev z b)) a ↔ a ∈ Ideal.span (Set.range fun i => p (ev z (D i))) := by
  obtain ⟨m,B,hB⟩ := familyRadical rg ar fz (Fin.cons b G)
  obtain ⟨r,D,hD⟩ := colonFamilies B (Fin.append (fun i => b * B i) G) Finset.univ
  refine ⟨m,r,B,D,?_⟩
  filter_upwards [hB,hD] with z h d S _ p hp ker
  have c : (fun i => ev z ((Fin.cons b G : Fin (k+1) → Oka.A n) i)) = Fin.cons (ev z b) (fun i => ev z (G i)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [c,Fin.range_cons,Ideal.span_insert,← ker,← preRoot p hp] at h
  have e := pushSpan p hp _ _ h
  refine ⟨e,fun a => ?_⟩
  have L : (fun l => ev z (Fin.append (fun i => b * B i) G l)) =
      Fin.append (fun i => ev z b * ev z (B i)) (fun l => ev z (G l)) := by
    funext l
    induction l using Fin.addCases <;> simp
  simp only [L,spanAppend,← ker,Finset.mem_univ,true_implies] at d
  rw [← show Ideal.map p (Ideal.span (Set.range fun i => ev z (D i))) =
      Ideal.span (Set.range fun i => p (ev z (D i))) by rw [Ideal.map_span,← Set.range_comp]; rfl,
      Ideal.mem_map_iff_of_surjective p hp]
  constructor
  · intro ha
    obtain ⟨t,rfl⟩ := hp a
    exact ⟨t,(d t).mp ((preNumerator p hp _ _ e t).mp ha),rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact (preNumerator p hp _ _ e t).mpr ((d t).mpr ht)

variable {X : TopCat.{u}} {A : ComplexSpace X} {U V : Opens X}
  (e : AnalyticChart A.toLocalComplexSheaf n)

abbrev projAt (x : e.domain) : Rn n →+* LocalAnalyticRing A x.val :=
  (e.proj x).comp (translateGerm 0 (e.coord x))

lemma ontoAt (x : e.domain) : Function.Surjective (projAt e x) :=
  (e.onto x).comp (translate_onto 0 _)

def equations (x : e.domain) (i : Fin e.count) : Rn n :=
  translateGerm (e.coord x) 0
    (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) (e.coord x) (e.inside x))

lemma kernelAt (x : e.domain) :
    RingHom.ker (projAt e x) = Ideal.span (Set.range (equations e x)) := by
  obtain ⟨E,hE⟩ := (chartAlgebra e x).1
  ext g
  rw [RingHom.mem_ker]
  change (e.proj x).comp (translateGerm 0 (e.coord x)) g = 0 ↔ _
  rw [← hE g,map_eq_zero_iff E E.injective,Ideal.Quotient.eq_zero_iff_mem]
  rfl

lemma translateRep (a : Cn n) (g : germRing a) (f : Cn n → ℂ)
    (hg : g.val = (f : Germ (𝓝 a) ℂ)) :
    (translateGerm a 0 g).val = (fun w => f (w+a) : Germ (𝓝 (0 : Cn n)) ℂ) := by
  change g.val.compTendsto (fun w => w-0+a)
    (by simpa using (show Continuous (fun w : Cn n => w-0+a) by fun_prop).tendsto 0) = _
  rw [hg]
  change (fun w => f (w-0+a) : Germ (𝓝 (0 : Cn n)) ℂ) = _
  simp

lemma sectionData (x : e.domain) (s : Scalars A.ring U) (hx : x.val ∈ U) :
    ∃ (g : Rn n) (f : Cn n → ℂ),
      g.val = (fun w => f (w+e.coord x) : Germ (𝓝 (0 : Cn n)) ℂ) ∧
      projAt e x g = atGerm A s ⟨x.val,hx⟩ ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y.val ∈ U, VanishesAt A s ⟨y.val,hy⟩ ↔ f (e.coord y) = 0 := by
  obtain ⟨V,f,hf,W,j,i,hW,H⟩ := sectionExtension e x U hx s
  obtain ⟨a,b⟩ := H ⟨x.val,hW⟩
  refine ⟨_,f,translateRep (e.coord x) (ambientGerm f V.isOpen hf _ a) f rfl,?_,?_⟩
  · exact (congrArg (e.proj x) (translate_cancel (e.coord x) 0 (ambientGerm f V.isOpen hf _ a))).trans b.symm
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (W.isOpen.eventually_mem hW)]
    with y hy h
  obtain ⟨l,d⟩ := H ⟨y.val,hy⟩
  obtain ⟨v,_,hv,_,hu,_⟩ := (chartAlgebra e y).2
  unfold VanishesAt
  rw [← hu,d]
  exact (congrArg (· = 0) (hv (ambientGerm f V.isOpen hf _ l))).to_iff

lemma sectionRoot (ar : Expected.analyticRadical) (fz : Expected.finiteZeroGerm)
    (x : e.domain) (h : Scalars A.ring U) (s : Scalars A.ring V)
    (hx : x.val ∈ U) (hv : x.val ∈ V) :
    atGerm A s ⟨x.val,hv⟩ ∈ rootIdeal (atGerm A h ⟨x.val,hx⟩) ↔
    ∀ᶠ y in 𝓝 x, ∀ hy : y.val ∈ U, ∀ hy' : y.val ∈ V,
      VanishesAt A h ⟨y.val,hy⟩ → VanishesAt A s ⟨y.val,hy'⟩ := by
  obtain ⟨b,f,hb,eb,zb⟩ := sectionData e x h hx
  obtain ⟨g,t,hg,eg,zg⟩ := sectionData e x s hv
  let G : Fin (e.count+1) → Rn n := Fin.cons b (equations e x)
  let F : Fin (e.count+1) → Cn n → ℂ := Fin.cons f e.eqn
  have hG (i) : (G i).val = (fun w => F i (w+e.coord x) : Germ (𝓝 (0 : Cn n)) ℂ) := by
    cases i using Fin.cases with
    | zero => exact hb
    | succ i => exact translateRep _ _ _ rfl
  rw [← eg,← eb,← Ideal.mem_comap,preRoot _ (ontoAt e x),kernelAt,
    ← Ideal.span_insert,← Fin.range_cons,radicalTest ar fz G F _ hG g t hg]
  have eq (w) : (∀ i, F i w = 0) ↔ f w = 0 ∧ ∀ i, e.eqn i w = 0 := by
    simp [F,Fin.forall_fin_succ]
  simp only [eq]
  constructor
  · intro ht
    filter_upwards [e.embedding.continuous.continuousAt.eventually ht,zb,zg] with y H d l u v a
    have hy := Set.mem_range_self (f := e.coord) y
    rw [e.image] at hy
    exact (l v).mpr (H ⟨(d u).mp a,hy.2⟩)
  · intro H
    have T : ∀ᶠ y in 𝓝 x, f (e.coord y) = 0 → t (e.coord y) = 0 := by
      filter_upwards [H,zb,zg,(continuous_subtype_val.tendsto x).eventually (U.isOpen.eventually_mem hx),
        (continuous_subtype_val.tendsto x).eventually (V.isOpen.eventually_mem hv)]
        with y l d k u v a
      exact (k v).mp (l u v ((d u).mpr a))
    rw [e.embedding.isInducing.nhds_eq_comap,eventually_comap] at T
    filter_upwards [T,e.ambient.isOpen.eventually_mem (e.inside x)] with w H' hw a
    obtain ⟨y,rfl⟩ := (show w ∈ Set.range e.coord by rw [e.image]; exact ⟨hw,a.2⟩)
    exact H' y rfl a.1

lemma shrinkChart (x : e.domain) (hx : x.val ∈ U) (P : e.domain → Prop)
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ W : Opens X, ∃ _k : W ≤ U, ∃ j : W ≤ e.domain, x.val ∈ W ∧
      ∀ y : W, P ⟨y.val,j y.property⟩ := by
  obtain ⟨L,hL,o,ha⟩ := mem_nhds_iff.mp
    (h.and ((continuous_subtype_val.tendsto x).eventually (U.isOpen.eventually_mem hx)))
  let W : Opens X := ⟨Subtype.val '' L,(e.domain.isOpen.isOpenMap_subtype_val) _ o⟩
  have l : W ≤ U := by rintro _ ⟨y,hy,rfl⟩; exact (hL hy).2
  have j : W ≤ e.domain := by rintro _ ⟨y,_,rfl⟩; exact y.property
  refine ⟨W,l,j,⟨x,ha,rfl⟩,?_⟩
  rintro ⟨_,y,hy,rfl⟩
  exact (hL hy).1

lemma vanishRoot (ar : Expected.analyticRadical) (fz : Expected.finiteZeroGerm)
    (h : Scalars A.ring U) (x : U) (a : LocalAnalyticRing A x.val) :
    Vanishing A h x a ↔ a ∈ rootIdeal (atGerm A h x) := by
  obtain ⟨n,d,hd⟩ := A.cover x.val
  let z : d.domain := ⟨x.val,hd⟩
  constructor
  · rintro ⟨V,i,hv,s,rfl,H⟩
    exact (sectionRoot d ar fz z h s x.property hv).mpr
      (Eventually.of_forall fun y _ v => H ⟨y.val,v⟩)
  · intro ha
    obtain ⟨V,i,hv,s,hs⟩ := exists_le_germ_eq A.ring.obj (x := x.val) a x.property
    have H := (sectionRoot d ar fz z h s x.property hv).mp
      (show atGerm A s ⟨x.val,hv⟩ ∈ rootIdeal (atGerm A h x) from by rw [show atGerm A s ⟨x.val,hv⟩ = a from hs]; exact ha)
    obtain ⟨W,k,j,hw,H'⟩ := shrinkChart d z hv _ H
    refine ⟨W,k.trans i,hw,rs A.ring k s,(stRes A.ring k hw s).trans hs,?_⟩
    intro y hy
    unfold VanishesAt
    rw [germ_res_apply A.ring.obj (homOfLE k) y.val y.property s]
    exact H' y (i (k y.property)) (k y.property) hy

lemma matchFamily (x : e.domain) (b : Oka.A n) (s : Scalars A.ring U)
    (hx : x.val ∈ U) (he : atGerm A s ⟨x.val,hx⟩ = projAt e x (ev 0 b)) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y.val ∈ U, atGerm A s ⟨y.val,hy⟩ =
      projAt e y (ev (e.coord y - e.coord x) b) := by
  obtain ⟨f,⟨V,o,h,F⟩,hf⟩ := (translateGerm 0 (e.coord x) (ev 0 b)).property
  obtain ⟨W,i,t,hw,ht⟩ := e.sections ⟨V,o⟩ f F x h
  obtain ⟨l,eq⟩ := ht ⟨x.val,hw⟩
  have a : germ A.ring.obj U x.val hx s = germ A.ring.obj W x.val hw t :=
    he.trans ((congrArg (e.proj x) (Subtype.ext hf.symm :
      translateGerm 0 (e.coord x) (ev 0 b) = ambientGerm f o F _ l)).trans eq.symm)
  obtain ⟨T,hm,j,k,d⟩ := germ_eq A.ring.obj _ hx hw s t a
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (T.isOpen.eventually_mem hm),
    (e.embedding.continuous.tendsto x).eventually (recenter _ b f hf.symm)] with y hy h' u
  obtain ⟨_,eq'⟩ := ht ⟨y.val,k.le hy⟩
  exact (germ_ext A.ring.obj T hy j k d).trans
    (eq'.trans (congrArg (e.proj y) (Subtype.ext h'.symm)))

lemma realize (x : e.domain) (hx : x.val ∈ U)
    (P : ∀ y : U, LocalAnalyticRing A y.val → Prop)
    (B : Fin m → Oka.A n)
    (gen : ∀ᶠ y in 𝓝 x, ∀ hy : y.val ∈ U, ∀ a, P ⟨y.val,hy⟩ a ↔
      a ∈ Ideal.span (Set.range fun i => projAt e y (ev (e.coord y - e.coord x) (B i)))) :
    ∃ (V : Opens X) (i : V ≤ U), x.val ∈ V ∧
      ∃ (r : ℕ) (s : Fin r → Scalars A.ring V), ∀ y : V, ∀ a,
        P ⟨y.val,i y.property⟩ a ↔ a ∈ Ideal.span (Set.range fun j => atGerm A (s j) y) := by
  obtain ⟨V,i,hv,s,hs⟩ := common hx (fun V => Scalars A.ring V)
    (fun i V _ s => ∀ h : x.val ∈ V, atGerm A s ⟨x.val,h⟩ = projAt e x (ev 0 (B i)))
    (fun _ _ _ s h _ k => ⟨rs A.ring k s,fun m => (stRes A.ring k m s).trans (h (k m))⟩)
    (fun i => by
      obtain ⟨W,k,hw,t,ht⟩ := exists_le_germ_eq A.ring.obj (projAt e x (ev 0 (B i))) hx
      exact ⟨W,k,hw,t,fun _ => ht⟩)
  have H := eventually_all.mpr fun j => matchFamily e x (B j) (s j) hv (hs j hv)
  obtain ⟨W,k,j,hw,hW⟩ := shrinkChart e x hv _ (gen.and H)
  refine ⟨W,k.trans i,hw,m,fun l => rs A.ring k (s l),fun y a => ?_⟩
  have E (l) : atGerm A (rs A.ring k (s l)) y = _ :=
    (stRes A.ring k y.property (s l)).trans ((hW y).2 l (k y.property))
  simp only [E]
  exact (hW y).1 (i (k y.property)) a

lemma chartEquations (x : e.domain) :
    ∀ᶠ y in 𝓝 x, RingHom.ker (projAt e y) =
      Ideal.span (Set.range fun i => ev (e.coord y - e.coord x) (Oka.lift (equations e x i))) := by
  have E (i) : ∀ᶠ y in 𝓝 x, ev (e.coord y - e.coord x) (Oka.lift (equations e x i)) =
      equations e y i := by
    have h : (translateGerm 0 (e.coord x) (ev 0 (Oka.lift (equations e x i)))).val =
        (e.eqn i : Germ (𝓝 (e.coord x)) ℂ) := by
      rw [ev_lift,equations,translate_cancel]
      rfl
    filter_upwards [(e.embedding.continuous.tendsto x).eventually (recenter _ _ _ h)] with y hy
    exact (translate_cancel _ _ _).symm.trans (congrArg (translateGerm (e.coord y) 0)
      (show translateGerm 0 (e.coord y) _ =
        ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) (e.coord y) (e.inside y) from Subtype.ext hy))
  filter_upwards [eventually_all.mpr E] with y hy
  simp only [hy,kernelAt]

def GeneratedAt (A : ComplexSpace X) (P : ∀ y : U, LocalAnalyticRing A y.val → Prop) (x : U) :=
  ∃ (V : Opens X) (i : V ≤ U), x.val ∈ V ∧
    ∃ (r : ℕ) (s : Fin r → Scalars A.ring V), ∀ y : V, ∀ a,
      P ⟨y.val,i y.property⟩ a ↔ a ∈ Ideal.span (Set.range fun j => atGerm A (s j) y)

lemma localGenerators (rg : Expected.reducedGenerators) (ar : Expected.analyticRadical)
    (fz : Expected.finiteZeroGerm) (h : Scalars A.ring U) (x : U) :
    GeneratedAt A (Vanishing A h) x ∧
    GeneratedAt A (fun y : U => Numerator (atGerm A h y)) x := by
  obtain ⟨n,d,hd⟩ := A.cover x.val
  let z : d.domain := ⟨x.val,hd⟩
  obtain ⟨b,hb⟩ := ontoAt d z (atGerm A h x)
  have H := matchFamily d z (Oka.lift b) h x.property (by rw [ev_lift]; exact hb.symm)
  obtain ⟨m,r,B,D,Q⟩ := quotientFamilies.{u} rg ar fz (Oka.lift b)
    (fun i => Oka.lift (equations d z i))
  have T : Tendsto (fun y => d.coord y - d.coord z) (𝓝 z) (𝓝 0) := by
    simpa using! (d.embedding.continuous.tendsto z).sub (tendsto_const_nhds (x := d.coord z))
  constructor
  · apply realize d z x.property (Vanishing A h) B
    filter_upwards [H,chartEquations d z,T.eventually Q] with y hy k q u a
    rw [vanishRoot ar fz,hy u,(q (projAt d y) (ontoAt d y) k).1]
  · apply realize d z x.property (fun y : U => Numerator (atGerm A h y)) D
    filter_upwards [H,chartEquations d z,T.eventually Q] with y hy k q u a
    rw [hy u]
    exact (q (projAt d y) (ontoAt d y) k).2 a

lemma coherentOfGenerated (P : ∀ x : U, LocalAnalyticRing A x.val → Prop)
    (H : ∀ x, GeneratedAt A P x) : CoherentOn A P :=
  ⟨H,fun V _ m s _ => (okaSpace A).2 V m s⟩

end FourVolumes.AN05.Endo

namespace FourVolumes.AN05
open Endo

theorem endomorphisms_conditional (rg : Expected.reducedGenerators)
    (ar : Expected.analyticRadical) (fz : Expected.finiteZeroGerm) :
    Expected.endomorphisms.{u} := by
  intro X A _ U h reg
  have gen := localGenerators rg ar fz h
  refine ⟨coherentOfGenerated _ (fun x => (gen x).1),vanishRoot ar fz h,
    coherentOfGenerated _ (fun x => (gen x).2),fun x => describe _ (reg x) ?_⟩
  obtain ⟨V,i,hv,m,s,H⟩ := (gen x).1
  let y : V := ⟨x.val,hv⟩
  have E : rootIdeal (atGerm A h x) = Ideal.span (Set.range fun j => atGerm A (s j) y) :=
    Ideal.ext fun a => (vanishRoot ar fz h x a).symm.trans (H y a)
  rw [E]
  exact Submodule.fg_span (Set.finite_range _)

end FourVolumes.AN05

universe v8_closure_0b277572d81cb47a_u0
theorem _root_.«FourVolumes».«AN05».«endomorphisms» : _root_.«FourVolumes».«AN05».«Expected».«endomorphisms».{v8_closure_0b277572d81cb47a_u0} :=
  @_root_.«FourVolumes».«AN05».«endomorphisms_conditional».{v8_closure_0b277572d81cb47a_u0} (@_root_.«FourVolumes».«AN05».«reducedGenerators») (@_root_.«FourVolumes».«AN05».«analyticRadical») (@_root_.«FourVolumes».«AN05».«finiteZeroGerm»)
