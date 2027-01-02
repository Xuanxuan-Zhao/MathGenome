import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace IndexGeometry.TOP05.RealProjectiveK
open P202Specs.RealProjectiveHomology P202Specs.RealProjectiveRing
open JointTopology JointTopology.Bundles BundleKSpec Products P202.Cellular
open PlaneBundle Assembly BundleGroup Bundle
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

lemma cyclicFour {A : Type*} [AddCommGroup A] (u : A) (h : Nat.card A = 4)
    (hu : u + u ≠ 0) : ∃ e : ZMod 4 ≃+ A, e 1 = u := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have hd := addOrderOf_dvd_natCard u
  rw [h] at hd
  have hn : ¬ addOrderOf u ∣ 2 := by
    rwa [addOrderOf_dvd_iff_nsmul_eq_zero, two_smul]
  have ho : addOrderOf u = 4 := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hd
    interval_cases k <;> simp_all
  have ht : AddSubgroup.zmultiples u = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (by rw [Nat.card_zmultiples,ho,h])
  have hg : ∀ x, x ∈ AddSubgroup.zmultiples u := fun x => by rw [ht]; trivial
  exact ⟨zmodAddEquivOfGenerator hg h,zmodAddEquivOfGenerator_apply_one hg h⟩

abbrev VB := JointTopology.VBundle ℂ

def composeIso {X : Type} [TopologicalSpace X] {U V W : VB X}
    (i : U.Iso V) (j : V.Iso W) : U.Iso W :=
  ⟨fun x => (i.equiv x).trans (j.equiv x), j.continuous.comp i.continuous,
    i.continuous_inv.comp j.continuous_inv⟩

def idIso {X : Type} [TopologicalSpace X] (V : VB X) : V.Iso V :=
  ⟨fun _ => LinearEquiv.refl _ _, continuous_id, continuous_id⟩

def scalarPull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    ((JointTopology.VBundle.scalar ℂ Y).pullback f).Iso (JointTopology.VBundle.scalar ℂ X) := by
  let V := JointTopology.VBundle.scalar ℂ Y
  let e := Trivial.homeomorphProd X ℂ
  let g := Trivial.homeomorphProd Y ℂ
  refine ⟨fun _ => LinearEquiv.refl ℂ _,?_,?_⟩
  · have h := Pullback.continuous_lift V.F V.E f
    exact e.symm.continuous.comp ((FiberBundle.continuous_proj (V.pullback f).F (V.pullback f).E).prodMk (g.continuous.comp h).snd)
  · exact (ProjectiveK.vPull V f _ e.continuous.fst (fun p => p.2)).mpr
      (g.symm.continuous.comp ((f.continuous.comp e.continuous.fst).prodMk e.continuous.snd))

def tensorPull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (V : VB Y) (f : C(X,Y)) :
    ((V.tensor V).pullback f).Iso ((V.pullback f).tensor (V.pullback f)) :=
  composeIso (LineClass.homPull V.dual V f)
    (LineClass.homIso (composeIso (LineClass.homPull V (JointTopology.VBundle.scalar ℂ Y) f)
      (LineClass.homIso (idIso _) (scalarPull f))) (idIso _))

lemma squareLine (V : VB RP) (h : V.rank = 1) :
    Nonempty ((V.tensor V).Iso (JointTopology.VBundle.scalar ℂ RP)) := by
  obtain ⟨C,_⟩ := RealProjective.cellular 4
  letI := C
  letI : Nonempty RP := ⟨coordinatePoint 4⟩
  obtain ⟨_,_,a,c,hc,laws,_⟩ := LineClasses.classification
  obtain ⟨t,ht⟩ := (laws V h).1 V h
  exact ((hc.2.2 _ t).1 _ LineClass.scalarRank).mp
    (ht.trans ((RealFour.killH 1 (by decide) _).trans (LineClass.scalarZero hc).symm))

lemma squarePlane (T : ProjectiveK.UniversalLine) (h : T.rank = 1)
    (f : C(RP,LineSpaces.Infinite ℂ)) :
    ofBundle ((L T h f).tensor (L T h f)) = line RP := by
  let E := L T h f
  let r := E.rank.prodMk E.rank
  let D := fun i => (jointLeft E E i).tensor (jointRight E E i)
  let j : C(RP,Level r (1,1)) := ⟨fun x => ⟨x,rfl⟩,continuous_id.subtype_mk _⟩
  let A := jointLeft E E (1,1)
  have ha : (A.pullback j).rank = 1 := h
  obtain ⟨i⟩ := squareLine (A.pullback j) ha
  let b : (JointTopology.VBundle.scalar ℂ RP).Iso ((D (1,1)).pullback j) :=
    LineClass.reverseIso (composeIso (tensorPull A j) i)
  let l := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  symm
  apply BundleK.ofBundle_iso
  refine isoOf (fun x => l.trans ((b.equiv x).trans (fiberEquiv r D x).toLinearEquiv)) ?_
  intro Z _ p hp v
  let w := fun z => b.equiv (p z) (l (v z))
  let a := Trivial.homeomorphProd RP ℂ
  have eq : Continuous (show Z → Fin 1 → ℂ from v) ↔ Continuous (fun z => (⟨p z,l (v z)⟩ :
      (JointTopology.VBundle.scalar ℂ RP).Total)) := by
    exact ⟨fun hv => a.symm.continuous.comp (hp.prodMk (l.toContinuousLinearEquiv.continuous.comp hv)),
      fun hv => by
        have hv' : Continuous (fun z => l.symm (l (v z))) :=
          l.symm.toContinuousLinearEquiv.continuous.comp (a.continuous.comp hv).snd
        simpa only [LinearEquiv.symm_apply_apply] using hv'⟩
  refine (trivialGood 1 p hp v).trans (eq.trans ?_)
  have hb := ProjectiveK.isoGoodV b p w
  simp only [w,LinearEquiv.symm_apply_apply] at hb
  refine hb.symm.trans ?_
  refine (ProjectiveK.vPull (D (1,1)) j p hp w).trans ?_
  refine (assemblyCont r D (1,1) (fun z => j (p z)) (j.continuous.comp hp) w).trans ?_
  exact (Transport.level_cont (E.tensor E) (D (1,1)).rank (fun z => ⟨p z,rfl⟩)
    (fun z => fiberEquiv r D (p z) (w z))).symm

def generator (T : ProjectiveK.UniversalLine) (h : T.rank = 1)
    (f : C(RP,LineSpaces.Infinite ℂ)) : Red :=
  ⟨ofBundle (L T h f) - line RP, by
    change evaluation ℂ (coordinatePoint 4) (_ - _) = 0
    rw [map_sub,sub_eq_zero]
    rfl⟩

lemma square (T : ProjectiveK.UniversalLine) (h : T.rank = 1)
    (f : C(RP,LineSpaces.Infinite ℂ)) :
    let u := (generator T h f).val
    times RP u u = (-2 : ℤ) • u := by
  change times RP (ofBundle (L T h f) - line RP) (ofBundle (L T h f) - line RP) = _
  change _ = (-2 : ℤ) • (ofBundle (L T h f) - line RP)
  rw [map_sub, map_sub (times RP), AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
    tensorRing.tensor, squarePlane, tensorRing.comm _ (line RP), tensorRing.unit, tensorRing.unit]
  abel

lemma twoTorsion (e : ZMod 4 ≃+ Red) (y : K0 RP) (hy : y ≠ 0) (hd : y+y = 0) :
    y = (-2 : ℤ) • (e 1).val := by
  have hr : evaluation ℂ (coordinatePoint 4) y = 0 := by
    rw [BundleK.evaluation_zero_iff]
    change rankAt ℂ (coordinatePoint 4) y = 0
    have h := congrArg (rankAt ℂ (coordinatePoint 4)) hd
    rw [map_add,map_zero] at h
    omega
  let v : Red := ⟨y,hr⟩
  have hv : v ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have hh : v + v = 0 := Subtype.ext hd
  have k : e.symm v = (-2 : ℤ) • (1 : ZMod 4) := by
    apply (show ∀ z : ZMod 4, z ≠ 0 → z+z = 0 → z = (-2 : ℤ) • (1 : ZMod 4) by decide)
    · exact (map_ne_zero_iff _ e.symm.injective).mpr hv
    · rw [← map_add,hh,map_zero]
  have q := congrArg e k
  rw [AddEquiv.apply_symm_apply,map_zsmul] at q
  exact congrArg Subtype.val q

lemma assemble (T : ProjectiveK.UniversalLine) (ht : LineClass.Taut T) (h : T.rank = 1)
    (odd : Subsingleton (reducedKU 1 (RelativeSequence.pointed RP)))
    (size : Nat.card Red = 4) (top : Nonempty ((pb inc).ker ≃+ ZMod 2))
    (det : let u := generator T h RealFour.classify4
           u + u ≠ 0) : result := by
  let u := generator T h RealFour.classify4
  obtain ⟨e,he⟩ := cyclicFour u size det
  obtain ⟨d⟩ := top
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,odd,times,pb inc,T,h,
    RealFour.classify4,tensorRing,pb_of inc,ht,RealFour.span4,e,congrArg Subtype.val he,
    square T h _,?_,?_⟩
  · change times RP u.val u.val ≠ 0
    rw [square T h RealFour.classify4,neg_smul,two_smul,neg_ne_zero]
    exact fun h0 => det (Subtype.ext h0)
  · intro y
    change pb inc y = 0 ↔ y = 0 ∨ y = times RP u.val u.val
    rw [square T h RealFour.classify4]
    have key (w : (pb inc).ker) (hw : w ≠ 0) : w.val = (-2 : ℤ) • u.val := by
      rw [← he]
      apply twoTorsion e _ (fun hh => hw (Subtype.ext hh))
      have hd : w + w = 0 := by
        apply d.injective
        rw [map_add,map_zero]
        exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
      exact congrArg Subtype.val hd
    constructor
    · intro hy
      by_cases hz : y = 0
      · exact .inl hz
      exact .inr (key ⟨y,hy⟩ fun hh => hz (congrArg Subtype.val hh))
    · rintro (rfl|rfl)
      · exact map_zero _
      · have hn : d.symm 1 ≠ 0 := (map_ne_zero_iff _ d.symm.injective).mpr one_ne_zero
        rw [← key _ hn]
        exact (d.symm 1).property

section Collapse
open Couples
variable {C : Couple.{0}} (S : Sequence C) (A : Target C)

lemma vanishingPages (p n : ℤ) (h : Subsingleton (S.page 1 p n).G) (t : ℕ) :
    Subsingleton (S.page (t+1) p n).G := by
  induction t with
  | zero => exact h
  | succ t ih =>
    suffices ∀ m : ℤ, Subsingleton (S.page (t+1) p (m+1)).G →
        Subsingleton (S.page (t+2) p (m+1)).G by
      specialize this (n-1)
      rw [sub_add_cancel] at this
      exact this ih
    intro m hm
    letI := hm
    obtain ⟨projMap,hprojMap,_⟩ := S.homology (t+1) (p-1-(t+1 : ℕ)) p (p+1+(t+1 : ℕ)) m (by omega) rfl
    exact hprojMap.subsingleton

/-- Page index one denotes E₂. Odd total degrees eliminate both adjacent differentials. -/
lemma evenPages (par : ∀ p n : ℤ, n % 2 = 1 → Subsingleton (S.page 1 p n).G)
    (p n : ℤ) (hn : n % 2 = 0) (t : ℕ) :
    Nonempty ((S.page (t+1) p n).G ≃+ (S.page 1 p n).G) := by
  induction t with
  | zero => exact ⟨AddEquiv.refl _⟩
  | succ t ih =>
    suffices ∀ m : ℤ, (m+1) % 2 = 0 →
        Nonempty ((S.page (t+2) p (m+1)).G ≃+ (S.page (t+1) p (m+1)).G) by
      specialize this (n-1)
      rw [sub_add_cancel] at this
      exact ⟨(this hn).some.trans ih.some⟩
    intro m hm
    let a := p-1-(t+1 : ℕ)
    let q := p+1+(t+1 : ℕ)
    have ha : p = a+1+(t+1 : ℕ) := by unfold a; omega
    let d := S.d (t+1) p q (m+1) rfl
    haveI := vanishingPages S a m (par _ _ (by omega)) t
    haveI := vanishingPages S q (m+1+1) (par _ _ (by omega)) t
    obtain ⟨projMap,hprojMap,hker,_⟩ := S.homology (t+1) a p q m ha rfl
    have hi : Function.Injective projMap := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      obtain ⟨x,hx⟩ := (hker v).mp hv
      apply Subtype.ext
      exact hx.symm.trans ((congrArg _ (Subsingleton.elim x 0)).trans (map_zero _))
    have hs : Function.Surjective d.ker.subtype := fun x =>
      ⟨⟨x,show d x = 0 from Subsingleton.elim _ _⟩,rfl⟩
    exact ⟨(AddEquiv.ofBijective projMap ⟨hi,hprojMap⟩).symm.trans
      (AddEquiv.ofBijective d.ker.subtype ⟨Subtype.val_injective,hs⟩)⟩

lemma zeroColumn (p n : ℤ) (h : Subsingleton (S.page 1 p n).G) :
    (A.f p n).range = (A.f (p+1) n).range := by
  obtain ⟨hl,N,hs⟩ := prove_convergence C S A p n
  obtain ⟨_,projMap,_,hk,_⟩ := hs (N+1) (by omega)
  letI := vanishingPages S p n h N
  exact le_antisymm (fun x hx => (hk ⟨x,hx⟩).mp (Subsingleton.elim _ _)) hl

lemma upperVanish (n b : ℤ) (h : ∀ p ≥ b, Subsingleton (S.page 1 p n).G) :
    (A.f b n).range = ⊥ := by
  obtain ⟨m,hm⟩ := A.bounded n
  have aux (k : ℕ) : (A.f b n).range = (A.f (b+k) n).range := by
    induction k with
    | zero => rw [Nat.cast_zero,add_zero]
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ih.trans (zeroColumn S A _ _ (h _ (by omega)))
  rw [aux (m-b).toNat]
  apply eq_bot_iff.mpr
  rintro _ ⟨x,rfl⟩
  rw [hm _ (by omega) x,map_zero]
  exact AddSubgroup.zero_mem _

lemma oddAbutment (n : ℤ) (h : ∀ p, Subsingleton (S.page 1 p n).G) :
    Subsingleton (A.A n) := by
  obtain ⟨l,hl⟩ := A.exhaustive n
  have hz (x : A.A n) : x = 0 := by
    have hx : x ∈ (A.f l n).range := (hl l le_rfl).2 x
    rw [upperVanish S A n l (fun p _ => h p)] at hx
    exact hx
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
end Collapse

section Sizes
open Couples
variable {C : Couple.{0}} (S : Sequence C) (A : Target C)

lemma gradedMap (par : ∀ p n : ℤ, n % 2 = 1 → Subsingleton (S.page 1 p n).G)
    (p : ℤ) :
    ∃ projMap : (A.f p 0).range →+ (S.page 1 p 0).G, Function.Surjective projMap ∧
      ∀ x, projMap x = 0 ↔ x.val ∈ (A.f (p+1) 0).range := by
  obtain ⟨_,N,hN⟩ := prove_convergence C S A p 0
  obtain ⟨_,projMap,hs,hk,_⟩ := hN (N+1) (by omega)
  obtain ⟨e⟩ := evenPages S par p 0 (by decide) N
  refine ⟨e.toAddMonoidHom.comp projMap,e.surjective.comp hs,fun x => ?_⟩
  exact (map_eq_zero_iff e e.injective).trans (hk x)

lemma sizes (par : ∀ p n : ℤ, n % 2 = 1 → Subsingleton (S.page 1 p n).G)
    (off : ∀ p ≥ 1, p ≠ 2 → p ≠ 4 → Subsingleton (S.page 1 p 0).G)
    (two : Nonempty ((S.page 1 2 0).G ≃+ ZMod 2))
    (four : Nonempty ((S.page 1 4 0).G ≃+ ZMod 2)) :
    Nat.card (A.f 1 0).range = 4 ∧ Nonempty ((A.f 4 0).range ≃+ ZMod 2) := by
  have hz := upperVanish S A 0 5 (fun p hp => off p (by omega) (by omega) (by omega))
  obtain ⟨projMap,hs,hk⟩ := gradedMap S A par 4
  have hi : Function.Injective projMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := (hk x).mp hx
    change x.val ∈ (A.f 5 0).range at h
    rw [hz] at h
    exact Subtype.ext h
  let e := (AddEquiv.ofBijective projMap ⟨hi,hs⟩).trans four.some
  refine ⟨?_,⟨e⟩⟩
  have h1 : (A.f 1 0).range = (A.f 2 0).range := zeroColumn S A 1 0 (off 1 le_rfl (by decide) (by decide))
  have h3 : (A.f 3 0).range = (A.f 4 0).range := zeroColumn S A 3 0 (off 3 (by decide) (by decide) (by decide))
  obtain ⟨ρ,hr,hrk⟩ := gradedMap S A par 2
  have hl : (A.f 3 0).range ≤ (A.f 2 0).range := (prove_convergence C S A 2 0).1
  let k : ρ.ker ≃ (A.f 3 0).range := {
    toFun := fun x => ⟨x.val.val,(hrk x.val).mp x.property⟩
    invFun := fun x => ⟨⟨x.val,hl x.property⟩,(hrk _).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [h1,← AddSubgroup.card_ker_mul_card_of_surjective hr,Nat.card_congr k,h3,
    Nat.card_congr e.toEquiv,Nat.card_congr two.some.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
end Sizes

section Comparison
open CategoryTheory Couples IncidenceSpec HomologicalComplex
variable {B : FinCW.{0}} {G : Geometry B} {P : Cohomology.CW.{0}} {T : Cohomology.Theory.{0}}

lemma secondPage (D : CoPage P T G) (S : Sequence D.C) (p n t : ℤ) (h : n = p+t) :
    Nonempty ((S.page 1 p n).G ≃+ (CC P T B t).homology p) := by
  let K := CC P T B t
  let Q := S.page 1 p n
  let e := D.e p n t h
  have second := AHSS.coSecond D p n t h
  have cyc (a : K.cycles p) : Z D.C 1 p n (e.symm (K.iCycles p a)) := by
    apply (second _).1.mpr
    change K.d p (p+1) (e (e.symm _)) = 0
    rw [AddEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (K.iCycles_d p (p+1)) a
  have bd (a : K.cycles p) :
      Q.cls _ (cyc a) = 0 ↔ K.homologyπ p a = 0 := by
    rw [Q.zero,(second _).2]
    have z : K.homologyπ p a = 0 ↔ ∃ u, K.d ((ComplexShape.up ℤ).prev p) p u = K.iCycles p a :=
      P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (K.sc p) a
    rw [z, (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (p-1) p by simp)]
    simp only [e,AddEquiv.apply_symm_apply]
    rfl
  let R := fun (x : K.homology p) (y : Q.G) =>
    ∃ a : K.cycles p, K.homologyπ p a = x ∧ Q.cls _ (cyc a) = y
  have tot : ∀ x, ∃ y, R x y := by
    intro x
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ p)).mp inferInstance x
    exact ⟨_,a,rfl,rfl⟩
  have sub : ∀ x y z w, R x z → R y w → R (x-y) (z-w) := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    refine ⟨a-b,map_sub _ _ _,?_⟩
    rw [← Q.minus _ _ (cyc a) (cyc b),Q.eq,map_sub,map_sub,sub_self]
    exact Bzero
  obtain ⟨g,hg⟩ := descend R tot sub (by rintro _ ⟨a,ha,rfl⟩; exact (bd a).mpr ha)
  have val (a : K.cycles p) : g (K.homologyπ p a) = Q.cls _ (cyc a) := hg _ _ ⟨a,rfl,rfl⟩
  refine ⟨(AddEquiv.ofBijective g ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩).symm⟩
  · intro x
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ p)).mp inferInstance x
    rw [val,bd]
    exact id
  · intro y
    obtain ⟨x,hx,rfl⟩ := Q.onto y
    have hz : K.d p ((ComplexShape.up ℤ).next p) (e x) = 0 := by
      rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel p (p+1) by simp)]
      exact (second x).1.mp hx
    let u : LinearMap.ker (K.sc p).g.hom := ⟨e x,hz⟩
    let a := (K.sc p).moduleCatCyclesIso.inv u
    have ha : K.iCycles p a = e x :=
      ConcreteCategory.congr_hom (K.sc p).moduleCatCyclesIso_inv_iCycles u
    refine ⟨_,(val a).trans ?_⟩
    rw [Q.eq,ha,AddEquiv.symm_apply_apply,sub_self]
    exact Bzero

lemma singularComparison (X : Type) [TopologicalSpace X] [CWStructure X]
    (M : Type) [AddCommGroup M] (p : ℤ) :
    Nonempty ((Chains.cellularCochains X M).homology p ≃+
      (Chains.singularCochains (TopCat.of X) M).homology p) := by
  let b := Ordinary.CW.bot X
  have h := (Ordinary.CW.comparison b M).2.2.2.1.2
  let f := (OrdinarySpec.contra M).map (Ordinary.CW.e b).τ₂.op
  haveI : QuasiIso f := h
  exact ⟨(asIso (homologyMap f p)).symm.toLinearEquiv.toAddEquiv⟩

def coefficientIso (X : Type) [TopologicalSpace X] {M : Type} [AddCommGroup M] (e : M ≃+ ℤ) :
    Chains.singularCochains (TopCat.of X) M ≅ Chains.singularCochains (TopCat.of X) ℤ :=
  Hom.isoOfComponents (fun i =>
    (LinearEquiv.arrowCongr (LinearEquiv.refl ℤ
      ((OrdinarySpec.sing.obj (TopCat.of X)).X i)) e.toIntLinearEquiv).toModuleIso)
    (fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

lemma integralPage (D : CoPage P T G) (S : Sequence D.C) (p n : ℤ)
    (e : T.H (n-p) P ≃+ ℤ) :
    Nonempty ((S.page 1 p n).G ≃+ Geo0702.Cohomology.Spec.Absolute ℤ (TopCat.of B.X) p) := by
  obtain ⟨a⟩ := secondPage D S p n (n-p) (by omega)
  obtain ⟨b⟩ := singularComparison B.X (T.H (n-p) P) p
  let c := (homologyFunctor _ (ComplexShape.up ℤ) p).mapIso (coefficientIso B.X e)
  exact ⟨(a.trans b).trans c.toLinearEquiv.toAddEquiv⟩

lemma oddCoefficients (D : CoPage P T G) (S : Sequence D.C) (p n : ℤ)
    (h : Subsingleton (T.H (n-p) P)) : Subsingleton (S.page 1 p n).G := by
  haveI : Subsingleton ((CC P T B (n-p)).X p) := by
    change Subsingleton ((Chains.cellularIntegral B.X).X p →ₗ[ℤ] T.H (n-p) P)
    exact ⟨fun _ _ => LinearMap.ext fun _ => h.elim _ _⟩
  haveI := (D.e p n (n-p) (by omega)).injective.subsingleton
  constructor
  intro x y
  obtain ⟨a,ha,rfl⟩ := (S.page 1 p n).onto x
  obtain ⟨b,hb,rfl⟩ := (S.page 1 p n).onto y
  obtain rfl := Subsingleton.elim a b
  rfl

lemma vanishIntegral (p : ℤ) (h : p ≠ 0) (h2 : p ≠ 2) (h4 : p ≠ 4) :
    Subsingleton (Geo0702.Cohomology.Spec.Absolute ℤ RealFourSpec.X p) := by
  by_cases hp : p < 0
  · exact RealFour.integral.2.2.2.2 p hp
  lift p to ℕ using le_of_not_gt hp
  exact RealFour.vanishH p (by omega) (by omega) (by omega)

lemma projectiveGroups (D : CoPage P T G) (S : Sequence D.C) (A : Target D.C)
    (eq : TopCat.of B.X = RealFourSpec.X)
    (even : ∀ t : ℤ, t % 2 = 0 → Nonempty (T.H t P ≃+ ℤ))
    (odd : ∀ t : ℤ, t % 2 = 1 → Subsingleton (T.H t P)) :
    Subsingleton (A.A 1) ∧ Nat.card (A.f 1 0).range = 4 ∧
      Nonempty ((A.f 4 0).range ≃+ ZMod 2) := by
  have iso (p n : ℤ) (he : (n-p)%2 = 0) :
      Nonempty ((S.page 1 p n).G ≃+ Geo0702.Cohomology.Spec.Absolute ℤ RealFourSpec.X p) := by
    rw [← eq]
    exact integralPage D S p n (even _ he).some
  have empty (p n : ℤ) (he : (n-p)%2 = 1 ∨ (p ≠ 0 ∧ p ≠ 2 ∧ p ≠ 4)) :
      Subsingleton (S.page 1 p n).G := by
    by_cases ho : (n-p)%2 = 1
    · exact oddCoefficients D S p n (odd _ ho)
    letI := vanishIntegral p (by omega) (by omega) (by omega)
    exact (iso p n (by omega)).some.injective.subsingleton
  refine ⟨oddAbutment S A 1 (fun p => empty p 1 (by omega)),
    sizes S A (fun p n hn => empty p n (by omega))
      (fun p hp h2 h4 => empty p 0 (by omega)) ?_ ?_⟩
  · exact ⟨(iso 2 0 (by decide)).some.trans RealFour.integral.2.1.some⟩
  · exact ⟨(iso 4 0 (by decide)).some.trans RealFour.integral.2.2.1.some⟩
end Comparison

section Representation
open JointGeometry.Spectra.Specs CategoryTheory Cohomology PeriodicTheory PeriodicSpec
open JointGeometry.StableModels TriangleSpec
open private cohomologySuspensionAddEquiv cohomologySuspensionAddEquiv_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
set_option maxHeartbeats 3000000

def Comparison (T : Theory.{0}) : Prop :=
  ∃ e : ∀ (X : CW.{0}), FiniteBased X.val → ∀ n, T.H n X ≃+ H n X.val,
    ∀ {X Y : CW.{0}} hx hy n (f : BasedMap X.val Y.val) a,
      e X hx n (T.pull n f a) = maps n (niceF hx) (niceF hy) f (e Y hy n a)

/-- Realize the finite-space KU comparison in the same additive stable category as the AHSS. -/
lemma represented : ∃ T, Comparison T := by
  obtain ⟨p,add⟩ := Triangles.additive.{0}
  let := p
  let : stableShiftEquivalence.{0}.functor.Additive := add _
  obtain ⟨K,cl,P,y,f,g,U,_,F,_,w,_,can,bot,sgn,laur,_,comp,_⟩ := CentralLocalization.result.2
  obtain ⟨W⟩ := PeriodicK.bridge laur.2.1
  obtain ⟨_,_,b,v,_,_,_,_,_,act,_⟩ := comp
  obtain ⟨z,hz⟩ := PeriodicK.zeroSlice Triangles.adjunction Triangles.freeCofiber W
  choose D a using fun j X => Exactness.smallModel (Sequential.levelShift j U.Z) X
  let e := fun j X => (a j X).some
  let T := Exactness.theory U.Z D e (fun j X => cohomologySuspensionAddEquiv (Exactness.free X) U.Z j)
    (fun j _ _ l x => cohomologySuspensionAddEquiv_natural (Exactness.fm l) U.Z j x)
  let r := fun (X : CW.{0}) (hx : FiniteBased X.val) (n : ℤ) =>
    GradedComparison.iso P b z n X.val hx X.property.1
  refine ⟨T,fun X hx n => (e n X).trans (r X hx n).symm,?_⟩
  intro X Y hx hy n l x
  apply (r X hx n).injective
  rw [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  refine (Exactness.evalRes U.Z D e n (X := X) (Y := Y) l x).trans ?_
  symm
  refine (GradedComparison.iso_nat P b z n hx hy X.property.1 Y.property.1 _ _ l _).trans ?_
  change _ ≫ r Y hy n ((r Y hy n).symm (e n Y x)) = _
  rw [AddEquiv.apply_symm_apply]

open IncidenceSpec Incidence
open Couples AHSS
open RelativeSequence (pointed)
open P202.Homology.RealProjectiveHomology

def base : FinCW.{0} where
  X := RP
  cw := standardCW 4
  fin := standardCellStructure_finite 4

lemma skeletal (T : Theory.{0}) (c : Comparison T) :
    let G := geometry base
    Subsingleton (T.H 1 (whole G)) ∧
    Nat.card (T.pull 0 (X := ⟨_,G.sub 1⟩) (Y := whole G) (incl base 1)).ker = 4 ∧
    Nonempty ((T.pull 0 (X := ⟨_,G.sub 4⟩) (Y := whole G) (incl base 4)).ker ≃+ ZMod 2) := by
  obtain ⟨e,_⟩ := c
  have hf : FiniteBased Incidence.star.val := ⟨niceZero.1,Incidence.star.property.2⟩
  have even (t : ℤ) (h : t%2 = 0) : Nonempty (T.H t Incidence.star ≃+ ℤ) :=
    ⟨(e Incidence.star hf t).trans ((chart S0 niceZero t 0 (by unfold Valid; omega)).symm.trans
      rankIso.choose.symm)⟩
  have odd (t : ℤ) (h : t%2 = 1) : Subsingleton (T.H t Incidence.star) := by
    letI := oddBase
    haveI : Subsingleton (H t S0) :=
      (chart S0 niceZero t 1 (by unfold Valid; omega)).surjective.subsingleton
    exact (e Incidence.star hf t).injective.subsingleton
  obtain ⟨ε,hε⟩ := coherentSigns.{0}
  let G := geometry base
  let D := coPage G ε T (hε G)
  obtain ⟨S⟩ := (prove_construction D.C).2.2
  obtain ⟨F,_,hk,⟨A,f,h1,h2,h3⟩,he,ha⟩ := coLimit G ε T (hε G)
  dsimp only at ha he
  subst A
  cases eq_of_heq he
  have hg := projectiveGroups D S ⟨_,_,h1,h2,h3⟩ rfl even odd
  change Subsingleton (T.H 1 (whole G)) ∧ Nat.card (F 1 0).range = 4 ∧
    Nonempty ((F 4 0).range ≃+ ZMod 2) at hg
  rw [hk,hk] at hg
  exact hg

lemma oddK : Subsingleton (reducedKU 1 (pointed RP)) := by
  obtain ⟨T,hT⟩ := represented
  haveI := (skeletal T hT).1
  obtain ⟨e,_⟩ := hT
  exact (e (whole (geometry base)) ⟨(ProjectiveK.nicePlus RP).1,(geometry base).whole.2⟩ 1).surjective.subsingleton

lemma plus (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ e : H 0 (pointed X) ≃+ K0 X, ∀ z, e z =
      letI := (ProjectiveK.nicePlus X).1
      letI := (ProjectiveK.nicePlus X).2
      pb (⟨Sum.inl,continuous_inl⟩ : C(X,pointed X)) z.val := by
  letI := (ProjectiveK.nicePlus X).1
  letI := (ProjectiveK.nicePlus X).2
  obtain ⟨e,p,hp,he⟩ := RelativeSequence.plusIso X
  let i : C(X,pointed X) := ⟨Sum.inl,continuous_inl⟩
  have eq := (BundleGroup.pull i).unique hp (pb_of i)
  subst p
  exact ⟨e,he⟩

def compareKernel {U V W Z : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup Z] (f : U →+ W) (g : V →+ Z) (e : U ≃+ V)
    (h : ∀ x, f x = 0 ↔ g (e x) = 0) : f.ker ≃+ g.ker where
  toFun x := ⟨e x.val,(h _).mp x.property⟩
  invFun y := ⟨e.symm y.val,(h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add e _ _)

abbrev restriction (T : Theory.{0}) (p : ℤ) :=
  T.pull 0 (X := ⟨_,(geometry base).sub p⟩) (Y := whole (geometry base)) (incl base p)

lemma compareSk (T : Theory.{0}) (c : Comparison T) (p : ℤ)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (i : C(Y,RP)) (hi : Topology.IsEmbedding i) (hr : Set.range i = sk base (p-1)) :
    Nonempty ((restriction T p).ker ≃+ (pb i).ker) := by
  let D := sk base (p-1)
  let a : Y ≃ₜ D := hi.toHomeomorph.trans (.setCongr hr)
  haveI : CompactSpace D := a.surjective.compactSpace a.continuous
  letI : T2Space D := inferInstanceAs (T2Space (↥(show Set RP from D)))
  let G := geometry base
  let X := whole G
  let A : CW := ⟨_,G.sub p⟩
  have hx : FiniteBased X.val := ⟨(ProjectiveK.nicePlus RP).1,G.whole.2⟩
  have ha : FiniteBased A.val := ⟨(ProjectiveK.nicePlus D).1,(G.sub p).2⟩
  letI := (niceF hx).1
  letI := (niceF hx).2
  letI := (niceF ha).1
  letI := (niceF ha).2
  obtain ⟨e,he⟩ := c
  obtain ⟨u,hu⟩ := plus RP
  obtain ⟨v,hv⟩ := plus D
  let m := ProjectiveK.pullEquiv a
  let g := incl base p
  refine ⟨compareKernel _ _ ((e X hx 0).trans u) ?_⟩
  intro x
  rw [← map_eq_zero_iff (e A ha 0) (e A ha 0).injective,
    ← map_eq_zero_iff v v.injective, ← map_eq_zero_iff m m.injective]
  erw [show restriction T p = T.pull 0 (X := A) (Y := X) g from rfl,he ha hx,hv,AddEquiv.trans_apply,hu]
  let j : C(D,A.val) := ⟨Sum.inl,continuous_inl⟩
  let k : C(RP,X.val) := ⟨Sum.inl,continuous_inl⟩
  change pb (ProjectiveK.asMap a) (pb j (pb g.hom (e X hx 0 x).val)) = 0 ↔
    pb i (pb k (e X hx 0 x).val) = 0
  rw [pb_comp,pb_comp,pb_comp]
  rfl

lemma topSize : Nonempty ((pb inc).ker ≃+ ZMod 2) := by
  obtain ⟨T,c⟩ := represented
  obtain ⟨e⟩ := compareSk T c 4 inc
    (projectiveInclusion_closedEmbedding 3 4 (by decide)).isEmbedding
    (projectiveInclusion_range_skeleton 3 4 (by decide))
  exact ⟨e.symm.trans (skeletal T c).2.2.some⟩

def origin : C(Unit,RP) := ContinuousMap.const _ (coordinatePoint 4)
lemma originRange : Set.range origin = sk base (1-1) := by
  have h : Set.range (projectiveInclusion 0 4 (by decide)) = sk base (1-1) :=
    projectiveInclusion_range_skeleton 0 4 (by decide)
  rw [← h]
  have h0 : Subsingleton (Space 0) := pointCase.1.some.injective.subsingleton
  have e : projectiveInclusion 0 4 (by decide) (coordinatePoint 0) = coordinatePoint 4 := by
    apply congrArg (quotientMap 4)
    apply Subtype.ext
    change coordinateInclusion 0 4 _ (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1
    ext i
    by_cases hi : i = 0
    · subst i
      exact coordinateInclusion_apply 0 4 (by decide) _ 0
    rw [coordinateInclusion_apply_high _ _ _ _ _ (by exact Nat.pos_of_ne_zero (fun e => hi (Fin.ext e)))]
    simp [hi]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,e⟩
  · rintro ⟨y,rfl⟩
    rw [h0.elim y (coordinatePoint 0),e]
    exact ⟨(),rfl⟩

lemma reducedSize : Nat.card Red = 4 := by
  obtain ⟨T,c⟩ := represented
  obtain ⟨e⟩ := compareSk T c 1 origin
    (origin.continuous.isClosedEmbedding (Function.injective_of_subsingleton _)).isEmbedding originRange
  let i : (pb origin).ker ≃+ Red := compareKernel (pb origin) (evaluation ℂ (coordinatePoint 4))
    (AddEquiv.refl _) (by
      intro x
      change pb origin x = 0 ↔ evaluation ℂ (coordinatePoint 4) x = 0
      rw [BundleK.evaluation_zero_iff, ← (pointRank.injective.eq_iff), map_zero]
      obtain ⟨E,n,rfl⟩ := BundleGroup.normal x
      rw [map_sub,pb_of,pb_of,map_sub,map_sub,Gluing.rankBundle,Gluing.rankBundle,
        Gluing.rankBundle,Gluing.rankBundle]
      rfl)
  exact (Nat.card_congr (e.trans i).toEquiv).symm.trans (skeletal T c).2.1
end Representation

section Geometry
open P202.Homology.RealProjectiveHomology P202Specs.SpheresDisks
open Set
local notation "CP" => P202.ComplexProjective.Space 2
local notation "V" => EuclideanSpace ℝ (Fin 5)

def boundary : Set RP := range inc
lemma closed : IsClosed boundary := isCompact_range inc.continuous |>.isClosed
def pair := ProjectiveK.closedPair _ closed
instance : CompactSpace pair.sub := isCompact_iff_compactSpace.mp closed.isCompact

lemma boundary_iff (x : sphere 4) : quotientMap 4 x ∈ boundary ↔ x.val 4 = 0 := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective y
    have hz : (coordinateInclusion 3 4 (by decide) v.val) 4 = 0 :=
      coordinateInclusion_apply_high _ _ _ _ _ (by decide)
    change quotientMap 4 (sphereInclusion 3 4 (by decide) v) = quotientMap 4 x at hy
    rcases Quotient.exact hy with h|h
    · rw [← h]; exact hz
    · change (sphereInclusion 3 4 (by decide) v).val 4 = 0 at hz
      simpa [h] using hz
  · intro h
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => x.val i.castSucc)
    have he : coordinateInclusion 3 4 (by decide) y = x.val := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (coordinateInclusion_apply_high _ _ _ _ _ (by decide)).trans h.symm
      · exact coordinateInclusion_apply 3 4 (by decide) y j
    have hy : ‖y‖ = 1 := by
      rw [← (coordinateInclusion 3 4 (by decide)).norm_map,he]
      simpa using x.property
    exact ⟨quotientMap 3 ⟨y,by simpa using hy⟩,congrArg (quotientMap 4)
      (show sphereInclusion 3 4 (by decide) _ = x from Subtype.ext he)⟩

/-- Group consecutive real coordinates, keeping the final homogeneous coordinate real. -/
def pack (x : V) : Fin 3 → ℂ := ![⟨x 0,x 1⟩,⟨x 2,x 3⟩,⟨x 4,0⟩]

lemma pack_cont : Continuous pack := by
  apply continuous_pi
  intro i
  have hc (j k : Fin 5) : Continuous (fun x : V => (⟨x j,x k⟩ : ℂ)) := by
    have he : (fun x : V => (⟨x j,x k⟩ : ℂ)) = fun x : V => (x j : ℂ) + (x k : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [he]
    fun_prop
  fin_cases i
  · exact hc 0 1
  · exact hc 2 3
  · exact Complex.continuous_ofReal.comp (PiLp.continuous_apply _ _ 4)

lemma pack_inj : Function.Injective pack := by
  intro x y h
  have a := congrArg Complex.re (congrFun h 0)
  have b := congrArg Complex.im (congrFun h 0)
  have c := congrArg Complex.re (congrFun h 1)
  have d := congrArg Complex.im (congrFun h 1)
  have e := congrArg Complex.re (congrFun h 2)
  ext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

lemma pack_smul (r : ℝ) (x : V) : pack (r • x) = (r : ℂ) • pack x := by
  funext i; apply Complex.ext <;> fin_cases i <;> simp [pack,Complex.mul_re,Complex.mul_im]

lemma pack_ne (x : sphere 4) : pack x.val ≠ 0 := by
  have zero : pack 0 = 0 := by ext i <;> fin_cases i <;> rfl
  intro h
  have eq := pack_inj (h.trans zero.symm)
  have hn : ‖x.val‖ = 1 := by simpa using x.property
  simp [eq] at hn

def send (x : sphere 4) : CP := P202.ComplexProjective.mk (pack x.val) (pack_ne x)

def compress : C(RP,CP) where
  toFun := Quotient.lift send (by
    intro x y h
    rcases h with h | h
    · exact congrArg send (Subtype.ext h)
    apply (P202.ComplexProjective.mk_eq_mk' _ _ _ _).mpr
    refine ⟨-1,?_⟩
    rw [h,← neg_one_smul ℝ y.val,pack_smul]
    simp)
  continuous_toFun := by
    apply continuous_quot_lift
    exact (P202.ComplexProjective.quotientMap_continuous 2).comp
      (show Continuous (fun x : sphere 4 => (⟨pack x.val,pack_ne x⟩ : {v : Fin 3 → ℂ // v ≠ 0})) from
        (pack_cont.comp (show Continuous (fun x : sphere 4 => x.val) from continuous_subtype_val)).subtype_mk _)

lemma onBoundary (x : RP) :
    compress x ∈ P202.ComplexProjective.lowerSpace 2 2 ↔ x ∈ boundary := by
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective x
  change send v ∈ _ ↔ quotientMap 4 v ∈ boundary
  rw [send,P202.ComplexProjective.lowerSpace_mk,boundary_iff]
  constructor
  · intro h
    exact congrArg Complex.re (h 2 le_rfl)
  · intro h i hi
    have e : i = 2 := Fin.ext (show i.val = 2 by omega)
    subst i
    exact Complex.ext h rfl

lemma openInj : InjOn compress boundaryᶜ := by
  intro x hx y hy he
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective y
  have ny : y.val 4 ≠ 0 := fun h => hy ((boundary_iff y).mpr h)
  change send x = send y at he
  obtain ⟨a,ha⟩ := (P202.ComplexProjective.mk_eq_mk' _ _ _ _).mp he
  have ai : a.im = 0 := by
    have h := congrArg Complex.im (congrFun ha 2)
    simp [pack,Complex.mul_im] at h
    exact h.resolve_right ny
  have rel : a.re • y.val = x.val := by
    apply pack_inj
    rw [pack_smul, show (a.re : ℂ) = a from Complex.ext rfl ai.symm,ha]
  have hx1 : ‖x.val‖ = 1 := by simpa using x.property
  have hy1 : ‖y.val‖ = 1 := by simpa using y.property
  rw [← rel,norm_smul,hy1,mul_one,Real.norm_eq_abs] at hx1
  apply Quotient.sound
  have ha1 : a.re = 1 ∨ a.re = -1 := by
    rcases le_total 0 a.re with h|h
    · exact .inl ((abs_of_nonneg h).symm.trans hx1)
    · rw [abs_of_nonpos h] at hx1
      exact .inr (by linarith)
  rcases ha1 with h|h
  · left; simpa [h] using rel.symm
  · right; simpa [h] using rel.symm

lemma openSurj : SurjOn compress boundaryᶜ (P202.ComplexProjective.lowerSpace 2 2)ᶜ := by
  intro x hx
  have h : x ∈ range (P202.ComplexProjective.affineChart 2 2 le_rfl) := by
    rw [P202.ComplexProjective.affineChart_range]
    exact ⟨by rw [P202.ComplexProjective.lowerSpace_top]; trivial,hx⟩
  obtain ⟨z,rfl⟩ := h
  let y : V := WithLp.toLp 2 ![(z 0).re,(z 0).im,(z 1).re,(z 1).im,1]
  have hn : y ≠ 0 := fun e => one_ne_zero (α := ℝ) (congrArg (fun v : V => v 4) e)
  let v : sphere 4 := ⟨‖y‖⁻¹ • y,by simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]⟩
  have e : compress (quotientMap 4 v) = P202.ComplexProjective.affineChart 2 2 le_rfl z := by
    apply (P202.ComplexProjective.mk_eq_mk' (pack v.val) _ (pack_ne v) _).mpr
    refine ⟨(‖y‖⁻¹ : ℝ),?_⟩
    change _ = pack (‖y‖⁻¹ • y)
    rw [pack_smul]
    congr 1
    ext i <;> fin_cases i <;> rfl
  exact ⟨_,fun h => hx (e ▸ (onBoundary _).mpr h),e⟩


open ProjectiveK Projective ComplexProjectiveSpec

/-- Lift a nonzero kernel element across the relative isomorphism on top cells.
The CP² calculation makes its absolute antecedent a multiple of the square. -/
lemma detects (T : UniversalLine) (ht : LineClass.Taut T) (h : T.rank = 1)
    (d : T.dual.rank = 1) : pb compress (valK T d 2 2) ≠ 0 := by
  obtain ⟨e⟩ := topSize
  let w := e.symm 1
  have hw : w.val ≠ 0 := fun h0 => ((map_ne_zero_iff _ e.symm.injective).mpr one_ne_zero)
    (Subtype.ext h0)
  let a : Space 3 ≃ₜ boundary := (P202.Homology.RealProjectiveHomology.projectiveInclusion_closedEmbedding
    3 4 (by decide)).isEmbedding.toHomeomorph
  have zero : pb (RelativeKSpec.inc pair.sub) w.val = 0 := by
    haveI : CompactSpace boundary := isCompact_iff_compactSpace.mp closed.isCompact
    apply (pullEquiv a).injective
    rw [map_zero]
    change pb (asMap a) (pb _ _) = 0
    rw [pb_comp]
    exact w.property
  obtain ⟨x,hx⟩ := kernelLift pair w.val zero
  have sub : MapsTo compress pair.sub (topPair 1).sub := fun y => (onBoundary y).mpr
  have bij : BijOn compress pair.subᶜ (topPair 1).subᶜ :=
    ⟨fun y hy hz => hy ((onBoundary y).mp hz),openInj,openSurj⟩
  obtain ⟨y,rfl⟩ := (resBij pair (topPair 1) compress sub bij).2 x
  erw [forget_res] at hx
  haveI : CompactSpace (bigPair 2).sub := regionCompact 2
  obtain ⟨b,hb⟩ := kernelLift (bigPair 2) _ (vanishBig 1 y)
  obtain ⟨g,hg,gen⟩ := bigGenerator T ht h d 1
  obtain ⟨n,hn⟩ := gen b
  change n • g = b at hn
  intro hz
  apply hw
  erw [← hx,← hb,← hn,map_zsmul,hg,map_zsmul,hz,smul_zero]

def toLines : C(RP,CPn 2) := (asMap (complexEquiv 2)).comp compress
def toUniversal := (stage 2).comp toLines

lemma detectLine (T : UniversalLine) (ht : LineClass.Taut T) (h : T.rank = 1)
    (d : T.dual.rank = 1) :
    let z := ofBundle (L T.dual d toUniversal) - line RP
    times RP z z ≠ 0 := by
  have hn := detects T ht h d
  rw [valMul T d 2 1,(tensorRing.natural compress _ (pb_of _)).2,valOne,pb_comp] at hn
  change times RP (pb toLines (u T d 2)) (pb toLines (u T d 2)) ≠ 0 at hn
  have eq : pb toLines (u T d 2) = ofBundle (L T.dual d toUniversal) - line RP := by
    rw [u,map_sub,pb_of,(tensorRing.natural toLines _ (pb_of _)).1]
    apply congrArg (· - line RP)
    apply BundleK.ofBundle_iso
    refine isoOf (fun _ => LinearEquiv.refl _ _) ?_
    intro Z _ x hx a
    erw [pulled _ toLines x hx,pulled (plane T.dual d) _ _ (toLines.continuous.comp hx),
      pulled (plane T.dual d) toUniversal x hx]
    rfl
  rw [eq] at hn
  exact hn
end Geometry

open ProjectiveK

lemma lineGood (T : UniversalLine) (h : T.rank = 1) (f : C(RP,LineSpaces.Infinite ℂ))
    {Z : Type} [TopologicalSpace Z] (p : Z → RP) (hp : Continuous p)
    (v : ∀ z, T.E (f (p z))) :
    Good (L T h f) p v ↔ Continuous (fun z => (⟨p z,v z⟩ : (T.pullback f).Total)) :=
  (pulled (plane T h) f p hp v).trans
    ((planeGood T h _ (f.continuous.comp hp) v).trans (vPull T f p hp v).symm)

lemma lineIso (T U : UniversalLine) (h : T.rank = 1) (k : U.rank = 1)
    (f g : C(RP,LineSpaces.Infinite ℂ)) (i : (T.pullback f).Iso (U.pullback g)) :
    ofBundle (L T h f) = ofBundle (L U k g) := by
  apply BundleK.ofBundle_iso
  refine isoOf i.equiv ?_
  intro Z _ p hp v
  have a := isoGoodV i p (fun z => i.equiv (p z) (v z))
  simp only [LinearEquiv.symm_apply_apply] at a
  exact (lineGood T h f p hp v).trans (a.symm.trans (lineGood U k g p hp _).symm)

lemma lineScalar (T : UniversalLine) (h : T.rank = 1) (f : C(RP,LineSpaces.Infinite ℂ))
    (i : (T.pullback f).Iso (JointTopology.VBundle.scalar ℂ RP)) :
    ofBundle (L T h f) = line RP := by
  let l := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  symm
  apply BundleK.ofBundle_iso
  refine isoOf (fun x => l.trans (i.equiv x).symm) ?_
  intro Z _ p hp v
  refine (trivialGood 1 p hp v).trans ?_
  refine Iff.trans ?_ ((isoGoodV i p (fun z => l (v z))).trans (lineGood T h f p hp _).symm)
  let a := Trivial.homeomorphProd RP ℂ
  refine ⟨fun hv => a.symm.continuous.comp (hp.prodMk (l.toContinuousLinearEquiv.continuous.comp hv)),?_⟩
  intro hv
  have hv' : Continuous (fun z => l.symm (l (v z))) :=
    l.symm.toContinuousLinearEquiv.continuous.comp (a.continuous.comp hv).snd
  simpa only [LinearEquiv.symm_apply_apply] using hv'

theorem calculation : result := by
  letI := P202.Homology.RealProjectiveHomology.standardCW 4
  letI : Nonempty RP := ⟨coordinatePoint 4⟩
  obtain ⟨_,_,a,c,hc,laws,_⟩ := LineClasses.classification
  obtain ⟨T,ht,h⟩ := hc.1
  obtain ⟨d,_⟩ := (laws (T.pullback RealFour.classify4) h).2
  have hd : T.dual.rank = 1 := d
  have hn := detectLine T ht h hd
  have nz : c (T.dual.pullback toUniversal) hd ≠ 0 := by
    intro eq
    obtain ⟨i⟩ := ((hc.2.2 (T.dual.pullback toUniversal) hd).1 _ LineClass.scalarRank).mp
      (eq.trans (LineClass.scalarZero hc).symm)
    apply hn
    rw [lineScalar T.dual hd toUniversal i, sub_self,map_zero]
  have eq := RealFour.uniqueTwo _ _ nz (RealFour.chernNe hc T ht h)
  obtain ⟨i⟩ := ((hc.2.2 (T.dual.pullback toUniversal) hd).1 (T.pullback RealFour.classify4) h).mp eq
  dsimp only at hn
  rw [lineIso _ _ hd h _ _ i] at hn
  apply assemble T ht h oddK reducedSize topSize
  let v := generator T h RealFour.classify4
  change v + v ≠ 0
  intro he
  have hh : v.val + v.val = 0 := congrArg Subtype.val he
  apply hn
  change times RP v.val v.val = 0
  rw [square T h RealFour.classify4,neg_smul,two_smul,hh,neg_zero]

end IndexGeometry.TOP05.RealProjectiveK
