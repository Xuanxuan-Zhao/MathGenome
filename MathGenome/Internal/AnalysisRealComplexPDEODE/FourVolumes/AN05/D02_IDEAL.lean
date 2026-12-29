import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_IDEAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import Mathlib.RingTheory.Nilpotent.Lemmas

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.IrreducibleIdeal
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open TopCat.Presheaf
universe u
namespace FourVolumes.AN05
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

theorem reducedQuotientIff_conditional (h : Expected.localNullstellensatz) :
    Expected.reducedQuotientIff := by
  intro n I S hs
  obtain ⟨T,ht,e⟩ := h I
  rw [hs.unique ht,e,← RingHom.ker_isRadical_iff_reduced_of_surjective
    (Ideal.Quotient.mk_surjective (I := I)),Ideal.mk_ker,← Ideal.radical_eq_iff,eq_comm]

namespace Reduction
open Oka SpaceCharts
variable {n r k : ℕ}
open scoped Classical

def V (Z : Set (Cn n)) (x : Cn n) (g : germRing x) :=
  Germ.LiftRel (fun p c => p → c = 0) ((fun y => y ∈ Z) : Germ (𝓝 x) Prop) g.val

def FG (Z : Set (Cn n)) :=
  ∃ (m : ℕ) (f : Fin m → A n), ∀ᶠ x in 𝓝 (0 : Cn n), ∀ g : germRing x,
    V Z x g ↔ translateGerm x 0 g ∈ Ideal.span (Set.range fun i => ev x (f i))

lemma spanMap {R S : Type*} [CommRing R] [CommRing S] (p : R →+* S)
    (hp : Function.Bijective p) (a : R) (f : Fin r → R) :
    p a ∈ Ideal.span (Set.range fun i => p (f i)) ↔ a ∈ Ideal.span (Set.range f) := by
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨d,hd⟩
    choose c hc using fun i => hp.2 (d i)
    exact ⟨c,hp.1 (by rw [map_sum]; simp only [map_mul,hc,hd])⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i => p (c i),by simp only [map_sum,map_mul]⟩

lemma bij (x y : Cn n) : Function.Bijective (translateGerm x y) :=
  ⟨(show Function.LeftInverse (translateGerm y x) (translateGerm x y)
    from translate_cancel x y).injective,translate_onto x y⟩

lemma evalRep (b : A n) (f : Cn n → ℂ)
    (h : (ev 0 b).val = (f : Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∀ᶠ x in 𝓝 (0 : Cn n), ∀ g : germRing x,
      g.val = (f : Germ (𝓝 x) ℂ) → ev x b = translateGerm x 0 g := by
  filter_upwards [spread b f h] with x hx g hg
  apply Subtype.ext
  change (b.val x).val = g.val.compTendsto (fun z => z-0+x)
    (by simpa using (show Continuous (fun z : Cn n => z-0+x) by fun_prop).tendsto 0)
  rw [hg,hx]
  change _ = (fun z => f (z-0+x) : Germ (𝓝 (0 : Cn n)) ℂ)
  simp

lemma inter (f : Fin r → A n) (g : Fin k → A n) :
    ∃ (m : ℕ) (t : Fin m → A n), ∀ᶠ x in 𝓝 (0 : Cn n), ∀ a : Rn n,
      (a ∈ Ideal.span (Set.range fun i => ev x (f i)) ∧
       a ∈ Ideal.span (Set.range fun i => ev x (g i))) ↔
      a ∈ Ideal.span (Set.range fun i => ev x (t i)) := by
  obtain ⟨m,B,hB⟩ := rows n (r+k) (Fin.append f (fun i => -g i))
  let t := fun j => ∑ i, f i * B j (Fin.castAdd k i)
  refine ⟨m,t,?_⟩
  filter_upwards [hB] with x h a
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Rn n)).mp ha
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun (Rn n)).mp hb
    simp only [smul_eq_mul] at hc hd
    obtain ⟨u,hu⟩ := h.2 (Fin.append c d) (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right,map_neg,neg_mul,
        mul_comm (ev x (f _)),mul_comm (ev x (g _)),Finset.sum_neg_distrib,hc,hd,add_neg_cancel])
    refine (Submodule.mem_span_range_iff_exists_fun (Rn n)).mpr ⟨u,?_⟩
    have E (i) : c i = ∑ j, u j * ev x (B j (Fin.castAdd k i)) := by
      simpa only [Fin.append_left] using hu (Fin.castAdd k i)
    rw [← hc]
    simp only [t,smul_eq_mul,map_sum,map_mul,Finset.mul_sum,E,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · suffices H : Ideal.span (Set.range fun i => ev x (t i)) ≤
        Ideal.span (Set.range fun i => ev x (f i)) ⊓ Ideal.span (Set.range fun i => ev x (g i))
        from fun ha => H ha
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have E := h.1 j
    rw [Fin.sum_univ_add] at E
    simp only [Fin.append_left,Fin.append_right,map_neg,neg_mul,Finset.sum_neg_distrib,
      ← sub_eq_add_neg,sub_eq_zero] at E
    simp only [t,map_sum,map_mul]
    constructor
    · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
    · rw [E]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))

lemma zeroSelf (S : OriginGerm n) : IsZeroGermOf (germVanishingIdeal S) S := by
  refine ⟨show germVanishingIdeal S ≤ germVanishingIdeal S from le_rfl,?_⟩
  intro T hT
  obtain ⟨U,Z,hU,hZ,e⟩ := S.property
  obtain ⟨_,W,_,_,d⟩ := T.property
  obtain ⟨D,o,h,_,r,f,hf,E⟩ := hZ.2.2 _ hU
  have H (i) : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ W → f i y = 0 := by
    have k : ambientGerm (f i) o (hf i) 0 h ∈ germVanishingIdeal T := by
      apply (show germVanishingIdeal S ≤ germVanishingIdeal T from hT)
      change Germ.LiftRel (fun p c => p → c = 0) S.val (f i : Germ (𝓝 (0 : Cn n)) ℂ)
      rw [← e]
      exact (o.eventually_mem h).mono fun y hy hz => (E y hy).mp hz i
    change Germ.LiftRel (fun p c => p → c = 0) T.val (f i : Germ (𝓝 (0 : Cn n)) ℂ) at k
    rw [← d] at k
    exact k
  change T.val ≤ S.val
  rw [← d,← e,Germ.coe_le]
  filter_upwards [o.eventually_mem h,eventually_all.mpr H] with y hy he hw
  exact (E y hy).mpr fun i => he i hw

lemma fg (dcc : Expected.germDCC) (proj : Expected.connectedRegularRepresentatives)
    (irr : Expected.irreducibleIdeal) (S : OriginGerm n) :
    ∀ Z, RepresentsGerm S Z → FG Z := by
  induction S using (dcc n).induction with
  | h S ih =>
    intro Z hz
    by_cases h : S.val = Germ.const False
    · refine ⟨1,fun _ => 1,?_⟩
      have E : (fun y => y ∈ Z) =ᶠ[𝓝 (0 : Cn n)] (fun _ => False) := by
        apply Germ.coe_eq.mp
        exact Eq.trans hz h
      have H : ∀ᶠ y in 𝓝 (0 : Cn n), y ∉ Z := E.mono fun _ he => (eq_iff_iff.mp he).mp
      filter_upwards [eventually_eventually_nhds.mpr H] with x hx g
      refine iff_of_true ?_ ?_
      · obtain ⟨f,_,hf⟩ := g.property
        unfold V
        rw [← hf]
        exact hx.mono fun _ hy m => (hy m).elim
      · simp
    by_cases a : IrreducibleGerm S
    · obtain ⟨d,⟨b,⟨p⟩⟩,_⟩ := proj S a
      obtain ⟨U,o,hU,m,f,hf,H⟩ := irr p (zeroSelf S) Z hz
      let t := fun i => Oka.lift (ambientGerm (f i) o (hf i) 0 hU)
      refine ⟨m,t,?_⟩
      filter_upwards [o.eventually_mem hU,eventually_all.mpr fun i =>
        evalRep (t i) (f i) (by rw [show ev 0 (t i) = _ from ev_lift _];rfl)] with x hx he g
      simp only [show ∀ i, ev x (t i) = translateGerm x 0 (ambientGerm (f i) o (hf i) x hx)
        from fun i => he i _ rfl,spanMap _ (bij x 0)]
      exact H x hx g
    unfold IrreducibleGerm at a
    push Not at a
    obtain ⟨T,U,lt,lu,e⟩ := a h
    obtain ⟨_,Y,_,_,hy⟩ := T.property
    obtain ⟨_,W,_,_,hw⟩ := U.property
    obtain ⟨r,f,hf⟩ := ih T lt Y hy
    obtain ⟨k,g,hg⟩ := ih U lu W hw
    obtain ⟨m,t,ht⟩ := inter f g
    have E : ∀ᶠ y in 𝓝 (0 : Cn n), (y ∈ Z ↔ y ∈ Y ∨ y ∈ W) := by
      rw [← hy,← hw,Germ.map₂_coe] at e
      exact (Germ.coe_eq.mp (hz.trans e.symm)).mono fun _ he => eq_iff_iff.mp he
    refine ⟨m,t,?_⟩
    filter_upwards [hf,hg,ht,eventually_eventually_nhds.mpr E] with x F G H he v
    rw [← H,← F,← G]
    obtain ⟨a,_,ha⟩ := v.property
    unfold V
    rw [← ha]
    constructor
    · intro b
      exact ⟨(he.and b).mono fun _ h' l => h'.2 (h'.1.mpr (.inl l)),
        (he.and b).mono fun _ h' l => h'.2 (h'.1.mpr (.inr l))⟩
    · rintro ⟨c,d⟩
      exact (he.and (c.and d)).mono fun _ h' l => (h'.1.mp l).elim h'.2.1 h'.2.2

end Reduction
open Reduction Oka SpaceCharts

theorem reducedGenerators_conditional (dcc : Expected.germDCC)
    (proj : Expected.connectedRegularRepresentatives) (irr : Expected.irreducibleIdeal) :
    Expected.reducedGenerators := by
  intro n S Z hz
  obtain ⟨m,t,H⟩ := fg dcc proj irr S Z hz
  choose f hf he using fun i => (ev 0 (t i)).property
  choose U o hU F using hf
  obtain ⟨W,hw,ow,h⟩ := mem_nhds_iff.mp (H.and (eventually_all.mpr fun i =>
    (o i |>.eventually_mem (hU i)).and (evalRep (t i) (f i) (he i).symm)))
  have hwf (i) : HolomorphicOn (f i) W :=
    (holomorphicIff ow).mpr ((powerDifferentiable (F i)).mono fun _ hy => ((hw hy).2 i).1)
  refine ⟨W,ow,h,m,f,hwf,fun x hx g => ?_⟩
  have E (i) := ((hw hx).2 i).2 (ambientGerm (f i) ow (hwf i) x hx) rfl
  have L := (hw hx).1 g
  simp only [E,spanMap _ (bij x 0)] at L
  exact L

namespace Reduction
open Operations
variable {X : TopCat.{u}} {M : ComplexAtlas X} (O : HolomorphicRingSheaf M) (Z : Set X)

abbrev cut (U : Opens X) := (Opens.map (inclusion Z)).obj U

lemma liftOpen (V : Opens (TopCat.of Z)) : ∃ U : Opens X, cut Z U = V := by
  obtain ⟨U,o,h⟩ := (show IsOpen (V : Set Z) from V.isOpen)
  exact ⟨⟨U,o⟩,Opens.ext h⟩

lemma closed (hZ : ManifoldAnalyticSubset M Z) : IsClosed Z := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n,e,he,h⟩ := M.cover x
  obtain ⟨D,o,hd,l,k,f,hf,H⟩ := (hZ n e he).2.2 _ (e.map_source h)
  have N : ¬∀ i, f i (e x) = 0 := fun a =>
    hx (by simpa [e.left_inv h] using ((H _ hd).mpr a).2)
  obtain ⟨i,hi⟩ := not_forall.mp N
  have c := ((powerDifferentiable (hf i)).differentiableAt (o.mem_nhds hd)).continuousAt
  filter_upwards [e.eventually_left_inverse h,(e.continuousAt h).eventually (o.eventually_mem hd),
    (c.comp (e.continuousAt h)).eventually (isOpen_ne.eventually_mem hi)] with y ey hy a m
  exact a ((H _ hy).mp ⟨l hy,by simpa [ey] using m⟩ i)

def extPred : TopCat.LocalPredicate (fun _ : TopCat.of Z => ℂ) where
  pred {U} f := ∀ x : U, ∃ (W : Opens X) (s : Scalars O.ring W), x.val.val ∈ W ∧
    ∀ (y : U) (h : y.val.val ∈ W), f y = O.eval W s ⟨y.val.val,h⟩
  res i f h x := by
    obtain ⟨W,s,m,H⟩ := h ⟨x.val,i.le x.property⟩
    exact ⟨W,s,m,fun y hy => H ⟨y.val,i.le y.property⟩ hy⟩
  locality f h x := by
    obtain ⟨L,m,i,H⟩ := h x
    obtain ⟨W,s,p,E⟩ := H ⟨x.val,m⟩
    obtain ⟨B,rfl⟩ := liftOpen Z L
    refine ⟨W ⊓ B,rs O.ring inf_le_left s,⟨p,m⟩,fun y hy => ?_⟩
    exact (E ⟨y.val,hy.2⟩ hy.1).trans (O.res (homOfLE (show W ⊓ B ≤ W from inf_le_left)) s ⟨y.val.val,hy⟩).symm

def extRing (U : Opens (TopCat.of Z)) : Subring (U → ℂ) where
  carrier := {s | (extPred O Z).pred (U := U) s}
  zero_mem' := fun _ => ⟨⊤,0,trivial,fun _ _ => by simp⟩
  one_mem' := fun _ => ⟨⊤,1,trivial,fun _ _ => by simp⟩
  neg_mem' := by
    intro s hs x
    obtain ⟨W,a,m,h⟩ := hs x
    exact ⟨W,-a,m,fun y hy => by simp [h y hy]⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨W,a,m,h⟩ := hs x
    obtain ⟨D,b,p,d⟩ := ht x
    refine ⟨W ⊓ D,rs O.ring inf_le_left a + rs O.ring inf_le_right b,⟨m,p⟩,fun y hy => ?_⟩
    simp only [Pi.add_apply,map_add,rs,O.res,h y hy.1,d y hy.2]
    rfl
  mul_mem' := by
    intro s t hs ht x
    obtain ⟨W,a,m,h⟩ := hs x
    obtain ⟨D,b,p,d⟩ := ht x
    refine ⟨W ⊓ D,rs O.ring inf_le_left a * rs O.ring inf_le_right b,⟨m,p⟩,fun y hy => ?_⟩
    simp only [Pi.mul_apply,map_mul,rs,O.res,h y hy.1,d y hy.2]
    rfl

def extPresheaf : (TopCat.of Z).Presheaf RingCat where
  obj U := RingCat.of (extRing O Z U.unop)
  map {U V} i := RingCat.ofHom ({
    toFun := fun s => ⟨fun x => s.val ⟨x.val,i.unop.le x.property⟩,(extPred O Z).res i.unop s.val s.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl } : extRing O Z U.unop →+* extRing O Z V.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def reducedRing : Rings (TopCat.of Z) :=
  ⟨extPresheaf O Z,by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (extPred O Z)⟩

def projection : O.ring ⟶ directImage (inclusion Z) (reducedRing O Z) where
  hom.app U := RingCat.ofHom ({
    toFun := fun s => ⟨fun x => O.eval U.unop s ⟨x.val.val,x.property⟩,
      fun x => ⟨U.unop,s,x.property,fun _ _ => rfl⟩⟩
    map_zero' := Subtype.ext (funext fun _ => by simp)
    map_one' := Subtype.ext (funext fun _ => by simp)
    map_add' _ _ := Subtype.ext (funext fun _ => by simp)
    map_mul' _ _ := Subtype.ext (funext fun _ => by simp) } :
      Scalars O.ring U.unop →+* extRing O Z (cut Z U.unop))
  hom.naturality {U V} i := by
    ext s
    exact Subtype.ext (funext fun x : cut Z V.unop => O.res i.unop s ⟨x.val.val,x.property⟩)

lemma surj (hZ : ManifoldAnalyticSubset M Z) : IsLocallySurjective (projection O Z).hom := by
  apply (isLocallySurjective_iff _).mpr
  intro U t x hx
  by_cases h : x ∈ Z
  · obtain ⟨W,s,m,H⟩ := (show extRing O Z (cut Z U) from t).property ⟨⟨x,h⟩,hx⟩
    refine ⟨U ⊓ W,inf_le_left,⟨rs O.ring inf_le_right s,?_⟩,⟨hx,m⟩⟩
    apply Subtype.ext
    funext y
    exact (O.res (homOfLE (show U ⊓ W ≤ W from inf_le_right)) s
      ⟨y.val.val,y.property.1,y.property.2⟩).trans (H ⟨y.val,y.property.1⟩ y.property.2).symm
  · let D : Opens X := ⟨Zᶜ,(closed Z hZ).isOpen_compl⟩
    refine ⟨U ⊓ D,inf_le_left,⟨0,?_⟩,⟨hx,h⟩⟩
    exact Subtype.ext (funext fun y : cut Z (U ⊓ D) => (y.property.2 y.val.property).elim)

variable {R Q : Rings X}
def linearProjection (q : R ⟶ Q) : reg R ⟶ (SheafOfModules.restrictScalars q).obj (reg Q) where
  val.app U := ModuleCat.homMk ((forget₂ RingCat AddCommGrpCat).map (q.hom.app U)) (fun r => by
    ext m
    exact ((q.hom.app U).hom.map_mul _ _).symm)
  val.naturality i := by
    ext
    congrm $(q.hom.naturality i) _

lemma model (hZ : ManifoldAnalyticSubset M Z) :
    ∃ (J : Modules O.ring) (i : J ⟶ reg O.ring) (Q : Rings (TopCat.of Z))
      (q : O.ring ⟶ directImage (inclusion Z) Q),
      ManifoldVanishingIdeal O Z J i ∧ ringQuotient J i q := by
  let q := projection O Z
  let p := linearProjection q
  let i := kernel.ι p
  have E (U : Opens X) (s : Scalars O.ring U) :
      q.hom.app (op U) s = 0 ↔ ∃ a : Sections (kernel p) U, i.val.app (op U) a = s :=
    ⟨fun h => pre (R := O.ring) (U := U) (ShortComplex.kernelSequence p) (ShortComplex.kernelSequence_exact p) s h,
      by rintro ⟨a,rfl⟩; exact vanish (R := O.ring) (U := U) (ShortComplex.kernelSequence p) a⟩
  have I : idealInclusion (kernel p) i := by
    intro U
    refine ⟨inj i U,fun a b => (E U _).mp ?_⟩
    rw [map_mul,(E U _).mpr ⟨a,rfl⟩,zero_mul]
  refine ⟨_,i,_,q,⟨I,fun U s => ?_⟩,I,surj O Z hZ,E⟩
  rw [← E]
  constructor
  · intro e x h
    exact congrFun (congrArg (fun t : extRing O Z (cut Z U) => t.val) e) ⟨⟨x.val,h⟩,x.property⟩
  · intro h
    exact Subtype.ext (funext fun y => h ⟨y.val.val,y.property⟩ y.val.property)

lemma fromDirect (A : Rings (TopCat.of Z)) (H : coherent (reg (directImage (inclusion Z) A))) :
    coherent (reg A) := by
  refine ⟨unitGen A,?_⟩
  intro U n s x hx
  obtain ⟨D,rfl⟩ := liftOpen Z U
  obtain ⟨B,h,hb,m,r,hr⟩ := H.2 D n s x.val hx
  refine ⟨cut Z B,(Opens.map (inclusion Z)).monotone h,hb,m,fun i =>
    ⟨(r i).val,(r i).property⟩,?_⟩
  intro W k a y hy
  obtain ⟨L,rfl⟩ := liftOpen Z W
  have E : cut Z (L ⊓ B) = cut Z L := inf_eq_left.mpr k
  -- Work inside B so that every ambient restriction is defined.
  revert k a hy
  rw [← E]
  intro k a hy
  obtain ⟨T,l,ht,b,hb⟩ := hr (L ⊓ B) inf_le_right ⟨a.val,a.property⟩ y.val hy
  exact ⟨cut Z T,(Opens.map (inclusion Z)).monotone l,ht,b,hb⟩

variable {n : ℕ}
lemma localCoordinates (G : Expected.reducedGenerators) {D Y : Set (Cn n)}
    (H : IsAnalyticSubset D Y) (a : Cn n) (ha : a ∈ D) :
    ∃ (U : Set (Cn n)) (o : IsOpen U) (_ : a ∈ U) (k : ℕ)
      (f : Fin k → Cn n → ℂ) (hf : ∀ i, HolomorphicOn (f i) U),
      ∀ x, ∀ hx : x ∈ U, ∀ g : germRing x, V Y x g ↔
        g ∈ Ideal.span (Set.range fun i => ambientGerm (f i) o (hf i) x hx) := by
  obtain ⟨B,o,h,_,k,f,hf,E⟩ := H.2.2 a ha
  let p := fun z => z + a
  let L := p ⁻¹' B
  let Z' := L ∩ p ⁻¹' Y
  have ol : IsOpen L := o.preimage (by unfold p; fun_prop)
  have hl : (0 : Cn n) ∈ L := by simpa [L,p] using h
  have A : IsAnalyticSubset L Z' := by
    refine ⟨ol,Set.inter_subset_left,fun _ m => ⟨L,ol,m,Set.Subset.rfl,k,
      fun i => f i ∘ p,fun i => (holomorphicIff ol).mpr
        ((powerDifferentiable (hf i)).comp (by unfold p; fun_prop) (fun _ hx => hx)),
        fun z hz => ?_⟩⟩
    exact ⟨fun b => (E _ hz).mp b.2,fun b => ⟨hz,(E _ hz).mpr b⟩⟩
  let S : OriginGerm n := ⟨_,L,Z',hl,A,rfl⟩
  obtain ⟨W,ow,hw,m,t,ht,F⟩ := G S (p ⁻¹' Y) (by
    apply Germ.coe_eq.mpr
    filter_upwards [ol.eventually_mem hl] with z hz
    exact propext ⟨fun u => ⟨hz,u⟩,fun u => u.2⟩)
  let q := fun z => z - a
  let U := q ⁻¹' W
  have ou : IsOpen U := ow.preimage (by unfold q; fun_prop)
  have hu (i) : HolomorphicOn (t i ∘ q) U := (holomorphicIff ou).mpr
    ((powerDifferentiable (ht i)).comp (by unfold q; fun_prop) (fun _ hx => hx))
  refine ⟨U,ou,by simpa [U,q] using hw,m,_,hu,fun x hx g => ?_⟩
  have e (i) : translateGerm x (q x) (ambientGerm (t i ∘ q) ou (hu i) x hx) =
      ambientGerm (t i) ow (ht i) (q x) hx := by
    apply Subtype.ext
    change (fun z => t i (q (z - q x + x)) : Germ (𝓝 (q x)) ℂ) = _
    simp [q,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
    rfl
  rw [← spanMap _ (bij x (q x)) g,funext e,← F _ hx]
  obtain ⟨b,_,hb⟩ := g.property
  unfold V
  change Germ.LiftRel _ _ g.val ↔ Germ.LiftRel _ _
    (g.val.compTendsto (fun z => z - q x + x)
      (by simpa using (show Continuous (fun z : Cn n => z - q x + x) by fun_prop).tendsto (q x)))
  rw [← hb]
  change (∀ᶠ y in 𝓝 x, y ∈ Y → b y = 0) ↔
    ∀ᶠ y in 𝓝 (x-a), y+a ∈ Y → b (y-(x-a)+x) = 0
  constructor
  · intro c
    have l : Tendsto p (𝓝 (x-a)) (𝓝 x) := by
      simpa [p] using (show Continuous p by unfold p; fun_prop).tendsto (x-a)
    filter_upwards [l.eventually c] with y hy m'
    rw [show y-(x-a)+x = p y by unfold p; abel]
    exact hy m'
  · intro c
    filter_upwards [(show Continuous q by unfold q; fun_prop).continuousAt.eventually c] with y hy m'
    have b1 := hy (by simpa [q] using m')
    rwa [show q y - (x-a) + x = y by unfold q; abel] at b1

lemma chartSection (e : OpenPartialHomeomorph X (Cn n)) (he : e ∈ M.charts n)
    {D : Set (Cn n)} (o : IsOpen D) (f : Cn n → ℂ) (hf : HolomorphicOn f D) :
    let U : Opens X := ⟨e.source ∩ e ⁻¹' D,e.isOpen_inter_preimage o⟩
    ∃ s : Scalars O.ring U, ∀ y : U, O.eval U s y = f (e y.val) := by
  intro U
  suffices H : (holomorphicPredicate M).pred (U := U) (fun y => f (e y.val)) by
    obtain ⟨s,hs⟩ := (O.image U _).mpr H
    exact ⟨s,congrFun hs⟩
  intro y m d hd hy
  let p := e ∘ d.symm
  have B := M.change d e hd he
  have L := (holomorphicMapIff B.1).mp B
  have ho := L.continuousOn.isOpen_inter_preimage B.1 o
  have hm : d y.val ∈ (d.target ∩ d.symm ⁻¹' e.source) ∩ p ⁻¹' D :=
    ⟨⟨d.map_source hy,by simpa [d.left_inv hy] using y.property.1⟩,
      by simpa [p,d.left_inv hy] using y.property.2⟩
  obtain ⟨r,_,c,hc⟩ := (holomorphicIff ho).mpr
    ((powerDifferentiable hf).comp (L.mono Set.inter_subset_left) (fun _ hz => hz.2)) _ hm
  exact ⟨f ∘ p,⟨r,c,hc⟩,⟨d.source,d.open_source⟩,hy,fun z hz => by simp [p,d.left_inv hz]⟩

lemma coherentIdeal (G : Expected.reducedGenerators) (hZ : ManifoldAnalyticSubset M Z)
    (J : Modules O.ring) (i : J ⟶ reg O.ring) (I : ManifoldVanishingIdeal O Z J i) :
    coherent J := by
  constructor
  · intro x
    obtain ⟨n,e,he,hx⟩ := M.cover x
    obtain ⟨D,o,h,k,f,hf,F⟩ := localCoordinates G (hZ n e he) (e x) (e.map_source hx)
    let U : Opens X := ⟨e.source ∩ e ⁻¹' D,e.isOpen_inter_preimage o⟩
    choose s hs using fun j => chartSection O e he o (f j) (hf j)
    have van (j) (y : U) (hy : y.val ∈ Z) : O.eval U (s j) y = 0 := by
      rw [hs]
      have v := (F (e y.val) y.property.2
        (ambientGerm (f j) o (hf j) (e y.val) y.property.2)).mpr
          (Ideal.subset_span (Set.mem_range_self j))
      exact (show ∀ᶠ z in 𝓝 (e y.val), z ∈ e.target ∩ e.symm ⁻¹' Z → f j z = 0 from v).self_of_nhds
        ⟨e.map_source y.property.1,by simpa [e.left_inv y.property.1] using hy⟩
    choose t ht using fun j => (I.2 U (s j)).mpr (van j)
    refine ⟨U,⟨hx,h⟩,k,t,?_⟩
    intro W l a y hy
    let b : Scalars O.ring W := act i W a
    have hb := (I.2 W b).mp ⟨a,rfl⟩
    have m : y ∈ e.source := (l hy).1
    obtain ⟨E,H⟩ := manifoldStalk O e he y m
    obtain ⟨g,_,B,hm,eq⟩ := (O.image W _).mp ⟨b,rfl⟩ ⟨y,hy⟩ n e he m
    have hg := H W hy b g ((B.isOpen.eventually_mem hm).mono fun z hz hw => eq ⟨z,hw⟩ hz)
    have vg : V (e.target ∩ e.symm ⁻¹' Z) (e y) (E (st O.ring W y hy b)) := by
      unfold V
      rw [show (E (st O.ring W y hy b)).val = _ from hg]
      have te : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
        simpa only [e.left_inv m] using (e.symm.continuousAt (e.map_source m)).tendsto
      change ∀ᶠ z in 𝓝 (e y), z ∈ e.target ∩ e.symm ⁻¹' Z → g z = 0
      filter_upwards [te (W.isOpen.mem_nhds hy),te (B.isOpen.mem_nhds hm)] with z hw hz p
      simpa [e.right_inv p.1] using (eq ⟨e.symm z,hw⟩ hz).symm.trans (hb _ p.2)
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun (germRing (e y))).mp
      ((F _ (l hy).2 _).mp vg)
    have es (j) : E (st O.ring U y (l hy) (s j)) =
        ambientGerm (f j) o (hf j) (e y) (l hy).2 :=
      Subtype.ext (H U (l hy) (s j) (f j) (Eventually.of_forall fun z hz => hs j ⟨z,hz⟩))
    obtain ⟨L,p,hl,c,hc⟩ := common hy (fun L => Scalars O.ring L)
      (fun j L _ z => ∀ h : y ∈ L, st O.ring L y h z = E.symm (d j))
      (fun j L _ z hz N p => ⟨rs O.ring p z,fun hn => (stRes O.ring p hn z).trans (hz _)⟩)
      (fun j => by
        obtain ⟨N,u,hn,z,hz⟩ := exists_le_germ_eq O.ring.obj (E.symm (d j)) hy
        exact ⟨N,u,hn,z,fun _ => hz⟩)
    have heq : st O.ring L y hl (familyMap (reg O.ring) s (p.trans l) c) =
        st O.ring L y hl (rs O.ring p b) := by
      rw [stComb,stRes]
      apply E.injective
      simp only [map_sum,map_mul,hc,RingEquiv.apply_symm_apply]
      exact (Finset.sum_congr rfl fun j _ => congrArg (d j * ·) (es j)).trans hd
    obtain ⟨T,hT,u,v,ev⟩ := germ_eq O.ring.obj y hl hl _ _ heq
    rw [Subsingleton.elim v u] at ev
    refine ⟨T,u.le.trans p,hT,restrictTuple O.ring u.le c,(I.1 T).1 ?_⟩
    change act i T _ = act i T _
    rw [amap,nat,show (fun j => act i U (t j)) = s from funext ht,
      ← familyMap_restrict (reg O.ring) s (p.trans l) u.le c]
    exact ev.trans (rr (F := reg O.ring) p u.le b)
  · intro U n s x hx
    obtain ⟨W,h,hw,m,r,hr⟩ := (okaManifold O).2 U n (fun j => act i U (s j)) x hx
    have eq (L : Opens X) (p : L ≤ U) a :
        familyMap (reg O.ring) (fun j => act i U (s j)) p a = 0 ↔ familyMap J s p a = 0 := by
      rw [← amap,← map_zero (act i L), (show Function.Injective (act i L) from (I.1 L).1).eq_iff]
    exact ⟨W,h,hw,m,fun j => ⟨(r j).val,(eq _ _ _).mp (r j).property⟩,
      fun L p a => hr L p ⟨a.val,(eq _ _ _).mpr a.property⟩⟩

end Reduction

theorem reducedIdeal_conditional (dcc : Expected.germDCC)
    (proj : Expected.connectedRegularRepresentatives) (irr : Expected.irreducibleIdeal) :
    Expected.reducedIdeal.{u} := by
  intro X M O Z hZ
  refine ⟨model O Z hZ,fun J i hi => ?_⟩
  have h := coherentIdeal O Z (reducedGenerators_conditional dcc proj irr) hZ J i hi
  exact ⟨h,fun Q q hq => fromDirect Z Q (coherentQuotient i q (okaManifold O) h.1 hq)⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«reducedGenerators» : _root_.«FourVolumes».«AN05».«Expected».«reducedGenerators» :=
  @_root_.«FourVolumes».«AN05».«reducedGenerators_conditional» (@_root_.«FourVolumes».«AN05».«germDCC») (@_root_.«FourVolumes».«AN05».«connectedRegularRepresentatives») (@_root_.«FourVolumes».«AN05».«IrreducibleIdeal».«irreducibleIdeal»)
theorem _root_.«FourVolumes».«AN05».«reducedIdeal» : _root_.«FourVolumes».«AN05».«Expected».«reducedIdeal» :=
  @_root_.«FourVolumes».«AN05».«reducedIdeal_conditional» (@_root_.«FourVolumes».«AN05».«germDCC») (@_root_.«FourVolumes».«AN05».«connectedRegularRepresentatives») (@_root_.«FourVolumes».«AN05».«IrreducibleIdeal».«irreducibleIdeal»)
theorem _root_.«FourVolumes».«AN05».«reducedQuotientIff» : _root_.«FourVolumes».«AN05».«Expected».«reducedQuotientIff» :=
  @_root_.«FourVolumes».«AN05».«reducedQuotientIff_conditional» (@_root_.«FourVolumes».«AN05».«localNullstellensatz»)
