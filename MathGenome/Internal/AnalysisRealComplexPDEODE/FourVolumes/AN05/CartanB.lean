import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CartanB
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DenseInverse
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ExhaustionSequence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PolyExhaustion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClosedPush
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYDISK_B
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_CLOSED_GERMS
import Mathlib.RingTheory.Filtration
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_DENSITY
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
open scoped Uniformity
namespace FourVolumes.AN05.CartanB
open Exhaustion Godement SectionTopology PolyhedronLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}

abbrev liftOpen (B : AbSheaf X) (U : Opens X) := toS B (U : Set X) U Set.Subset.rfl

lemma liftSurj (B : AbSheaf X) (U : Opens X) : Function.Surjective (liftOpen B U) := by
  intro s
  obtain ⟨V,h,t,e⟩ := openRep B U.isOpen ⊤ s
  let i : U ⟶ V := homOfLE (fun x hx => h ⟨x,hx⟩ trivial)
  refine ⟨B.obj.map i.op t,extS fun x hx => ?_⟩
  unfold liftOpen
  rw [val_toS,germ_res_apply]
  exact (inv_hom (inverseImageStalk _ B ⟨x,hx⟩) _).symm.trans
    (congrArg (fun z => (inverseImageStalk _ B ⟨x,hx⟩).inv z) (e ⟨x,hx⟩ trivial))

variable (B : AbSheaf X) (U : ℕ → Opens X) (i : ∀ j, U j ≤ U (j+1))
  (w : (⋃ j, (U j : Set X)) = Set.univ)

include i w in
lemma glueOpen (s : ∀ j, Sec B (U j))
    (hs : ∀ j, s j = B.obj.map (homOfLE (i j)).op (s (j+1))) :
    ∃ t : G B, ∀ j, B.obj.map (homOfLE (le_top : U j ≤ ⊤)).op t = s j := by
  let c := openCover (E := fun j => (U j : Set X)) (fun j => (U j).isOpen)
    (monotone_nat_of_le_succ i) w
  let a : P B (fun j => (U j : Set X)) := fun j => liftOpen B (U j) (s j)
  have ha : c.Δ B a = 0 := by
    funext j
    apply sub_eq_zero.mpr
    apply extS
    intro x hx
    rw [c.val_res j _ x hx (i j hx)]
    unfold a liftOpen
    rw [val_toS,val_toS,hs j,germ_res_apply]
  obtain ⟨t,ht⟩ := (c.glue B a).mp ha
  refine ⟨t,fun j => ?_⟩
  apply section_ext B
  intro x hx
  have e := congrArg (Exhaustion.value B (U j) x hx) (congrFun ht j)
  unfold a liftOpen at e
  rw [val_glob (E := fun j => (U j : Set X)) (A := B) t j x hx,val_toS] at e
  rw [germ_res_apply]
  exact e

include i w in
lemma acyclicOpen (ac : ∀ j, Acyclic (inverseImage (U j : Set X) B))
    (sur : Function.Surjective (fun b : ∀ j, Sec B (U j) =>
      fun j => b j - B.obj.map (homOfLE (i j)).op (b (j+1)))) : Acyclic B := by
  obtain ⟨⟨r,hr,d,hd,ex,_⟩,high⟩ := exhaustion B (fun j => (U j : Set X))
    (.inl ⟨fun j => (U j).isOpen,monotone_nat_of_le_succ i,w⟩) ac
  rintro (_|n)
  · rw [IsZero.iff_id_eq_zero]
    apply AddCommGrpCat.ext
    intro u
    obtain ⟨a,rfl⟩ := hd u
    choose s hs using fun j => liftSurj B (U j) (a j)
    obtain ⟨b,hb⟩ := sur s
    refine (ex a).mpr ⟨fun j => liftOpen B (U j) (b j),funext fun j => ?_⟩
    have e : r j (liftOpen B (U (j+1)) (b (j+1))) =
        liftOpen B (U j) (B.obj.map (homOfLE (i j)).op (b (j+1))) := by
      apply extS
      intro x hx
      rw [hr j _ x hx (i j hx)]
      unfold liftOpen
      rw [val_toS,val_toS,germ_res_apply]
    change liftOpen B (U j) (b j) - r j (liftOpen B (U (j+1)) (b (j+1))) = a j
    rw [e,← map_sub]
    exact (congrArg (liftOpen B (U j)) (congrFun hb j)).trans (hs j)
  · exact high _ (by omega)


section OpenRestriction
open Topology
variable {Z : TopCat.{0}} {e : Z ⟶ X} (he : IsOpenEmbedding e) {R : Rings X}

abbrev openRing (R : Rings X) : Rings Z :=
  haveI := he.functor_isContinuous
  (he.isOpenMap.functor.sheafPushforwardContinuous RingCat _ _).obj R

abbrev openModule (M : Modules R) : Modules (openRing he R) :=
  haveI := he.functor_isContinuous
  (SheafOfModules.pushforward (F := he.isOpenMap.functor) (R := R)
    (𝟙 (openRing he R))).obj M

lemma openCoherent (M : Modules R) (h : coherent M) : coherent (openModule he M) := by
  constructor
  · intro x
    obtain ⟨U,hx,n,s,g⟩ := h.1 (e x)
    let V := (Opens.map e).obj U
    let a : he.functor.obj V ≤ U := Set.image_preimage_subset e _
    refine ⟨V,hx,n,fun j => restrict M a (s j),?_⟩
    intro T k t y hy
    obtain ⟨W,l,m,b,eq⟩ := g (he.functor.obj T) ((he.functor.monotone k).trans a) t
      (e y) ⟨y,hy,rfl⟩
    obtain ⟨L,u,rfl⟩ := PolydiskB.Transport.shrink he l
    have hyL : y ∈ L := by
      obtain ⟨z,hz,ez⟩ := m
      exact he.injective ez ▸ hz
    refine ⟨L,u,hyL,b,?_⟩
    change familyMap M (fun j => restrict M a (s j)) (he.functor.monotone (u.trans k)) b = _
    unfold familyMap at eq ⊢
    have er (j : Fin n) :
        restrict M (he.functor.monotone (u.trans k)) (restrict M a (s j)) =
        restrict M (l.trans ((he.functor.monotone k).trans a)) (s j) :=
      (M.val.map_comp_apply (homOfLE a).op (homOfLE (he.functor.monotone (u.trans k))).op _).symm
    simp_rw [er]
    exact eq
  · intro U n s x hx
    obtain ⟨V,l,m,p,r,g⟩ := h.2 (he.functor.obj U) n s (e x) ⟨x,hx,rfl⟩
    obtain ⟨W,u,rfl⟩ := PolydiskB.Transport.shrink he l
    have hxW : x ∈ W := by
      obtain ⟨y,hy,ey⟩ := m
      exact he.injective ey ▸ hy
    refine ⟨W,u,hxW,p,r,?_⟩
    intro T a b z hz
    obtain ⟨D,d,hd,t,ht⟩ := g (he.functor.obj T) (he.functor.monotone a) b (e z) ⟨z,hz,rfl⟩
    obtain ⟨L,v,rfl⟩ := PolydiskB.Transport.shrink he d
    obtain ⟨y,hy,ey⟩ := hd
    exact ⟨L,v,he.injective ey ▸ hy,t,ht⟩
end OpenRestriction

section Compare
open private liftSection lift_apply from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
variable {K : Set X} (o : IsOpen K) {R : Rings X} (M : Modules R)

abbrev incOpen : Topology.IsOpenEmbedding (inclusion K) := o.isOpenEmbedding_subtypeVal
abbrev imageOpen (V : Opens (TopCat.of K)) := (incOpen o).functor.obj V

def compareApp (V : Opens (TopCat.of K)) :
    (underlying M).obj.obj (op (imageOpen o V)) ⟶
      (inverseImage K (underlying M)).obj.obj (op V) :=
  liftSection K (underlying M) (imageOpen o V) ≫
    (inverseImage K (underlying M)).obj.map
      (homOfLE (show V ≤ (Opens.map (inclusion K)).obj (imageOpen o V) from
        fun x hx => ⟨x,hx,rfl⟩)).op

lemma compareGerm (V : Opens (TopCat.of K)) (t : Sec (underlying M) (imageOpen o V))
    (x : TopCat.of K) (hx : x ∈ V) :
    (inverseImage K (underlying M)).presheaf.germ V x hx (compareApp o M V t) =
    (inverseImageStalk K (underlying M) x).hom
      ((underlying M).presheaf.germ (imageOpen o V) x.val ⟨x,hx,rfl⟩ t) := by
  unfold compareApp
  rw [ConcreteCategory.comp_apply,germ_res_apply, lift_apply]

lemma compareBij (V : Opens (TopCat.of K)) : Function.Bijective (compareApp o M V) := by
  constructor
  · intro s t eq
    apply section_ext (underlying M)
    rintro _ ⟨x,hx,rfl⟩
    apply (ConcreteCategory.bijective_of_isIso (inverseImageStalk K (underlying M) x).hom).1
    erw [← compareGerm o M V s x hx,← compareGerm o M V t x hx,eq]
  · intro s
    obtain ⟨U,h,t,e⟩ := openRep (underlying M) o V s
    have i : imageOpen o V ≤ U := by rintro _ ⟨x,hx,rfl⟩; exact h x hx
    refine ⟨(underlying M).obj.map (homOfLE i).op t,?_⟩
    apply section_ext (inverseImage K (underlying M))
    intro x hx
    rw [compareGerm,germ_res_apply]
    exact e x hx

def compareIso : underlying (openModule (incOpen o) M) ≅ inverseImage K (underlying M) := by
  let f : underlying (openModule (incOpen o) M) ⟶ inverseImage K (underlying M) :=
    ⟨{ app := fun V => compareApp o M V.unop
       naturality := by
         intro U V i
         apply AddCommGrpCat.ext
         intro t
         apply section_ext (inverseImage K (underlying M))
         intro x hx
         change (inverseImage K (underlying M)).presheaf.germ V.unop x hx (compareApp o M V.unop ((underlying M).obj.map
           ((incOpen o).functor.map i.unop).op t)) =
           (inverseImage K (underlying M)).presheaf.germ V.unop x hx ((inverseImage K (underlying M)).obj.map i (compareApp o M U.unop t))
         rw [compareGerm,germ_res_apply]
         erw [germ_res_apply,compareGerm] }⟩
  have : ∀ V, IsIso (f.hom.app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (compareBij o M V.unop)
  have : IsIso ((TopCat.Sheaf.forget _ (TopCat.of K)).map f) := NatIso.isIso_of_isIso_app f.hom
  have : IsIso f := isIso_of_reflects_iso f (TopCat.Sheaf.forget _ (TopCat.of K))
  exact asIso f
end Compare

abbrev Disk (n : ℕ) := TopCat.of {z : Cn n // ∀ j, ‖z j‖ < 1}

def radius (n : ℕ) : Polyradius n := ⟨fun _ => 1, fun _ => zero_lt_one⟩

lemma diskRange (n : ℕ) :
    Set.range (fun x : Disk n => x.val) = polydisc 0 (radius n) := by
  ext z
  simp [Disk,polydisc,radius]

lemma diskOpen (n : ℕ) : Topology.IsOpenEmbedding (fun x : Disk n => x.val) :=
  IsOpen.isOpenEmbedding_subtypeVal (by
    change IsOpen {z : Cn n | ∀ j, ‖z j‖ < 1}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const)

def stageMap (s : PolyhedralStage A) : TopCat.of s.W ⟶ Disk s.n :=
  TopCat.ofHom ⟨s.embedding.choose,s.embedding.choose_spec.2.1.continuous⟩

/-- The analytic bridge required from the local equations of the stage. -/
def StageQuotient (s : PolyhedralStage A) : Prop :=
  ∃ (P : TopCat.LocalPredicate (fun _ : Disk s.n => ℂ)) (O : FunctionRingSheaf P),
    (∀ (U : Opens (Disk s.n)) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn s.n → ℂ, HolomorphicOn g (Subtype.val '' (U : Set (Disk s.n))) ∧
        ∀ x : U, g x.val.val = f x) ∧
    ∃ (J : Modules O.ring) (j : J ⟶ SheafOfModules.unit O.ring)
      (q : O.ring ⟶ directImage (stageMap s) (openRing (incOpen s.openW) A.ring)),
      ringQuotient J j q ∧ locallyFG J

section LocalQuotient
open Operations ProperImmersion
variable {Y : TopCat.{0}} {R : Rings Y} {Q : Rings X} {f : X ⟶ Y}

open Oka in
lemma kernelFamilyOfGerms {T : Rings Y} (q : R ⟶ T) {y : Y}
    (V : Opens Y) (hy : y ∈ V) {n : ℕ} (s : Vec R V n)
    (eq : ∀ i, reduce q V (s i) = 0)
    (span : ∀ z (hz : z ∈ V) (a : analyticStalk R z),
      (stalkFunctor RingCat z).map q.hom a = 0 →
        ∃ c : Fin n → analyticStalk R z, a = ∑ i, c i * st R V z hz (s i)) :
    KernelFamily q y := by
  refine ⟨V,hy,n,s,eq,?_⟩
  intro W k a ha z hz
  have H : (stalkFunctor RingCat z).map q.hom (germ R.obj W z hz a) = 0 := by
    rw [stalkFunctor_map_germ_apply]
    change st T W z hz (reduce q W a) = 0
    rw [ha,map_zero]
  obtain ⟨c,hc⟩ := span z (k hz) _ H
  obtain ⟨L,l,hl,d,hd⟩ := common hz (fun L => Scalars R L)
    (fun j L _ b => ∀ m : z ∈ L, st R L z m b = c j)
    (fun j L _ b hb N p => ⟨rs R p b,fun hn => (stRes R p hn b).trans (hb _)⟩)
    (fun j => by
      obtain ⟨N,i,hn,b,hb⟩ := exists_le_germ_eq R.obj (c j) hz
      exact ⟨N,i,hn,b,fun _ => hb⟩)
  have e : st R L z hl (familyMap (reg R) s (l.trans k) d) = st R W z hz a := by
    rw [stComb]
    simp only [hd]
    exact hc.symm
  obtain ⟨N,m,i,j,h⟩ := germ_eq R.obj z hl hz _ _ e
  refine ⟨N,j.le,m,restrictTuple R i.le d,?_⟩
  exact (familyMap_restrict (reg R) s (l.trans k) i.le d).symm.trans h

/-- It suffices to verify the lift and equation conditions at image points. -/
lemma quotientOnImage (hf : Topology.IsClosedEmbedding f) (q : R ⟶ directImage f Q)
    (g : coherent (reg R))
    (ker : ∀ x : X, KernelFamily q (f x))
    (onto : ∀ x : X, Function.Surjective
      ((stalkFunctor RingCat (f x)).map q.hom ≫ stalkPushforward RingCat f Q.obj x)) :
    ∃ (J : Modules R) (i : J ⟶ reg R), ringQuotient J i q ∧ locallyFG J := by
  have awayEq (W : Opens Y) (e : ∀ x : X, x ∉ ClosedPush.pre f W)
      (a b : Scalars (directImage f Q) W) : a = b := by
    apply section_ext Q (ClosedPush.pre f W)
    exact fun x hx => (e x hx).elim
  have sur : TopCat.Presheaf.IsLocallySurjective q.hom := by
    apply (locally_surjective_iff_surjective_on_stalks _).mpr
    intro y t
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      have : IsIso (stalkPushforward RingCat f Q.obj x) :=
        stalkPushforward.stalkPushforward_iso_of_isInducing RingCat hf.isInducing Q.obj x
      obtain ⟨a,ha⟩ := onto x (stalkPushforward RingCat f Q.obj x t)
      exact ⟨a,(ConcreteCategory.bijective_of_isIso (stalkPushforward RingCat f Q.obj x)).1 ha⟩
    · obtain ⟨W,hy,b,rfl⟩ := exists_germ_eq (directImage f Q).obj t
      obtain ⟨D,l,m,e⟩ := ClosedPush.away hf h hy
      refine ⟨germ R.obj D y m 0,?_⟩
      rw [stalkFunctor_map_germ_apply]
      exact (congrArg (germ (directImage f Q).obj D y m)
        (awayEq D e _ ((directImage f Q).obj.map (homOfLE l).op b))).trans
          (germ_res_apply _ _ _ _ _)
  have gen : ∀ y, KernelFamily q y := by
    intro y
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      exact ker x
    · obtain ⟨V,hv,n,s,p⟩ := g.1 y
      obtain ⟨D,l,m,e⟩ := ClosedPush.away hf h hv
      exact ⟨D,m,n,_,fun _ => awayEq D e _ _,fun W j a _ => smaller p l W j a⟩
  obtain ⟨J,j,c,h⟩ := ProperImmersion.quotient q g sur gen
  exact ⟨J,j,h,c.1⟩
end LocalQuotient


section Uniqueness
open Filter Topology
variable {n : ℕ}

/-- Coordinate agreement propagates to every order. Krull intersection in the
quotient by the first projection's kernel then gives actual agreement. -/
lemma localHomUnique {R S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Ring S] (p q : R →+* S) (hp : Function.Surjective p)
    (z : Fin n → R) (hz : IsLocalRing.maximalIdeal R = Ideal.span (Set.range z))
    (e : ∀ i, p (z i) = q (z i))
    (res : ∀ u : R, ∃ a, p a = q a ∧ u - a ∈ IsLocalRing.maximalIdeal R) :
    p = q := by
  let I := IsLocalRing.maximalIdeal R
  have step (k : ℕ) (u : R) : ∃ b ∈ I ^ k, p b = p u - q u := by
    induction k generalizing u with
    | zero =>
      obtain ⟨b,hb⟩ := hp (p u - q u)
      exact ⟨b,by simp,hb⟩
    | succ k ih =>
      obtain ⟨a,ha,h⟩ := res u
      rw [hz] at h
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
      choose b hb he using fun i => ih (c i)
      refine ⟨∑ i, b i * z i,?_,?_⟩
      · rw [pow_succ]
        apply Ideal.sum_mem
        intro i _
        apply Ideal.mul_mem_mul (hb i)
        change z i ∈ IsLocalRing.maximalIdeal R
        rw [hz]
        exact Ideal.subset_span (Set.mem_range_self _)
      · calc
          _ = p (∑ i, c i * z i) - q (∑ i, c i * z i) := by
            simp only [map_sum,map_mul,he,sub_mul,e,Finset.sum_sub_distrib]
          _ = _ := by rw [hc,map_sub,map_sub,ha]; abel
  apply RingHom.ext
  intro u
  obtain ⟨a,ha⟩ := hp (p u - q u)
  let M := RingHom.ker p
  have zero : M.mkQ a = 0 := by
    rw [← Submodule.mem_bot (R := R), ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
      I (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
    apply (Submodule.mem_iInf _).mpr
    intro k
    obtain ⟨b,hb,he⟩ := step k u
    have h : M.mkQ (a - b) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (show p (a-b) = 0 by rw [map_sub,he,ha,sub_self])
    rw [map_sub, sub_eq_zero] at h
    rw [h,← mul_one b,← smul_eq_mul, map_smul]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  exact sub_eq_zero.mp (ha.symm.trans ((Submodule.Quotient.mk_eq_zero M).mp zero))

def constAt (z : Cn n) (c : ℂ) : germRing z :=
  ambientGerm (fun _ => c) isOpen_univ
    ((holomorphicIff isOpen_univ).2 (differentiableOn_const _)) z (Set.mem_univ _)

def coordAt (z : Cn n) (j : Fin n) : germRing z :=
  ambientGerm (fun w => w j) isOpen_univ
    ((holomorphicIff isOpen_univ).2 (by fun_prop)) z (Set.mem_univ _)

lemma analyticUnique {S : Type} [Ring S] {z : Cn n}
    (p q : germRing z →+* S) (hp : Function.Surjective p)
    (hc : ∀ c, p (constAt z c) = q (constAt z c))
    (hi : ∀ j, p (coordAt z j) = q (coordAt z j)) : p = q := by
  let := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  let t := translateGerm 0 z
  have h : p.comp t = q.comp t := by
    apply localHomUnique (p.comp t) (q.comp t) (hp.comp (SpaceCharts.translate_onto 0 z)) coordinateGerm
      ((germMaximal n).trans (germCoordinates n))
    · intro j
      have e : t (coordinateGerm j) = coordAt z j - constAt z (z j) := by
        apply Subtype.ext
        change (fun w : Cn n => (w-z+0) j : Germ (𝓝 z) ℂ) =
          (fun w : Cn n => w j - z j : Germ (𝓝 z) ℂ)
        simp
      rw [RingHom.comp_apply,RingHom.comp_apply,e,map_sub,map_sub,hi,hc]
    · intro u
      refine ⟨constAt 0 (germValue 0 u),hc _,?_⟩
      rw [germMaximal,RingHom.mem_ker,map_sub]
      exact sub_self _
  exact RingHom.ext fun g => by
    obtain ⟨v,rfl⟩ := SpaceCharts.translate_onto 0 z g
    exact DFunLike.congr_fun h v

def moveProj {S : Type} [Ring S] {z w : Cn n} (p : germRing z →+* S) (e : z = w) :
    germRing w →+* S := e ▸ p

lemma moveOnto {S : Type} [Ring S] {z w : Cn n} (p : germRing z →+* S) (e : z = w)
    (h : Function.Surjective p) : Function.Surjective (moveProj p e) := by subst w; exact h

lemma moveApply {S : Type} [Ring S] {z w : Cn n} (p : germRing z →+* S) (e : z = w)
    (f : Cn n → ℂ) (a : germRing z) (b : germRing w)
    (ha : a.val = (f : Germ (𝓝 z) ℂ)) (hb : b.val = (f : Germ (𝓝 w) ℂ)) :
    moveProj p e b = p a := by
  subst w
  exact congrArg p (Subtype.ext (hb.trans ha.symm))
end Uniqueness

section Stage
open Filter Topology SpaceCharts
variable (s : PolyhedralStage A)
abbrev Source := TopCat.of s.W
abbrev point (x : Source s) : Cn s.n := (stageMap s x).val
abbrev traceOpen (U : Opens (Disk s.n)) :=
  imageOpen s.openW ((Opens.map (stageMap s)).obj U)

structure Presentation where
  e : AnalyticChart A.toLocalComplexSheaf s.n
  domain : (e.domain : Set X) = s.W ∩ tupleValue A s.F ⁻¹' (e.ambient : Set _)
  coord : ∀ y, e.coord y = tupleValue A s.F y.val
  actual : ∀ (y : e.domain) (j : Fin s.n), ∃ g : germRing (e.coord y),
    g.val = ((fun z : Cn s.n => z j) : Germ (𝓝 (e.coord y)) ℂ) ∧
    e.proj y g = globalGerm A (s.F j) y.val

lemma hasPresentation (x : Source s) : ∃ d : Presentation s, x.val ∈ d.e.domain := by
  obtain ⟨e,hx,_,hd,hc,ha⟩ := s.embedding.choose_spec.2.2.2 x.val x.property
  exact ⟨⟨e,hd,hc,ha⟩,hx⟩

variable {s}
lemma Presentation.atPoint (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain) :
    d.e.coord ⟨x.val,h⟩ = point s x :=
  (d.coord _).trans (s.embedding.choose_spec.1 x).symm

def Presentation.projection (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain) :
    germRing (point s x) →+* analyticStalk A.ring x.val :=
  moveProj (d.e.proj ⟨x.val,h⟩) (d.atPoint x h)

lemma Presentation.surj (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain) :
    Function.Surjective (d.projection x h) :=
  moveOnto _ _ (d.e.onto _)

lemma Presentation.constant (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain) (c : ℂ) :
    d.projection x h (constAt _ c) = globalGerm A (A.scalar ⊤ c) x.val := by
  let y : d.e.domain := ⟨x.val,h⟩
  refine (moveApply (d.e.proj y) (d.atPoint x h) (fun _ => c) (constAt _ c) _ rfl rfl).trans ?_
  exact (d.e.constants y c _ rfl).trans (PolyExhaustion.scalarGerm A _ _ _ c)

lemma Presentation.coordinate (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain)
    (i : Fin s.n) : d.projection x h (coordAt _ i) = globalGerm A (s.F i) x.val := by
  obtain ⟨g,hg,e⟩ := d.actual ⟨x.val,h⟩ i
  exact (moveApply _ (d.atPoint x h) (fun z => z i) g _ hg rfl).trans e

variable (s)
/-- The germ map is independent of the chart by Presentation.agree. -/
def project (x : Source s) : germRing (point s x) →+* analyticStalk A.ring x.val :=
  (hasPresentation s x).choose.projection x (hasPresentation s x).choose_spec

lemma projectOnto (x : Source s) : Function.Surjective (project s x) :=
  (hasPresentation s x).choose.surj x (hasPresentation s x).choose_spec

variable {s}
lemma Presentation.agree (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain) :
    project s x = d.projection x h := by
  apply analyticUnique _ _ (projectOnto s x)
  · intro c
    unfold project
    rw [Presentation.constant,Presentation.constant]
  · intro i
    unfold project
    rw [Presentation.coordinate,Presentation.coordinate]

lemma Presentation.applyGerm (d : Presentation s) (x : Source s) (h : x.val ∈ d.e.domain)
    (f : Cn s.n → ℂ) (a : germRing (d.e.coord ⟨x.val,h⟩)) (b : germRing (point s x))
    (ha : a.val = (f : Germ (𝓝 (d.e.coord ⟨x.val,h⟩)) ℂ))
    (hb : b.val = (f : Germ (𝓝 (point s x)) ℂ)) :
    project s x b = d.e.proj ⟨x.val,h⟩ a := by
  rw [d.agree x h]
  exact moveApply _ _ f a b ha hb

variable (s)
structure Model where
  P : TopCat.LocalPredicate (fun _ : Disk s.n => ℂ)
  O : FunctionRingSheaf P
  chart : ∀ (U : Opens (Disk s.n)) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn s.n → ℂ, HolomorphicOn g (Subtype.val '' (U : Set (Disk s.n))) ∧
        ∀ x : U, g x.val.val = f x
  E : ∀ y : Disk s.n, analyticStalk O.ring y ≃+* germRing y.val
  rep : ∀ (U : Opens (Disk s.n)) (a : Scalars O.ring U) (g : Cn s.n → ℂ),
    (∀ x : U, g x.val.val = O.eval U a x) →
    ∀ y (hy : y ∈ U), (E y (germ O.ring.obj U y hy a)).val = (g : Germ (𝓝 y.val) ℂ)

variable {s} (B : Model s)

def germMap (x : Source s) : analyticStalk B.O.ring (stageMap s x) →+* analyticStalk A.ring x.val :=
  (project s x).comp (B.E (stageMap s x)).toRingHom

lemma traceMem {U : Opens (Disk s.n)} (x : Source s) (h : stageMap s x ∈ U) :
    x.val ∈ traceOpen s U := ⟨x,h,rfl⟩

/-- Glue local quotient images of one ambient function on the whole trace. -/
lemma pullExists (U : Opens (Disk s.n)) (a : Scalars B.O.ring U) :
    ∃ b : Scalars A.ring (traceOpen s U), ∀ (x : Source s) (h : stageMap s x ∈ U),
      germ A.ring.obj (traceOpen s U) x.val (traceMem x h) b =
        germMap B x (germ B.O.ring.obj U (stageMap s x) h a) := by
  obtain ⟨g,hg,eg⟩ := (B.chart U _).mp ((B.O.image U _).mp ⟨a,rfl⟩)
  let V : Opens (Cn s.n) := ⟨_,(diskOpen s.n).isOpenMap _ U.isOpen⟩
  let I := {x : Source s // stageMap s x ∈ U}
  have loc (i : I) : ∃ W : Opens X, ∃ k : W ≤ traceOpen s U, i.val.val ∈ W ∧
      ∃ b : Scalars A.ring W, ∀ (y : Source s) (hy : y.val ∈ W) (m : stageMap s y ∈ U),
        germ A.ring.obj W y.val hy b =
          germMap B y (germ B.O.ring.obj U (stageMap s y) m a) := by
    obtain ⟨d,h⟩ := hasPresentation s i.val
    have hv : d.e.coord ⟨i.val.val,h⟩ ∈ V := by
      rw [d.atPoint]
      exact ⟨stageMap s i.val,i.property,rfl⟩
    obtain ⟨W,k,b,hw,hb⟩ := d.e.sections V g hg ⟨i.val.val,h⟩ hv
    refine ⟨W ⊓ traceOpen s U,inf_le_right,⟨hw,traceMem _ i.property⟩,
      A.ring.obj.map (Opens.infLELeft W _).op b,?_⟩
    intro y hy m
    obtain ⟨l,e⟩ := hb ⟨y.val,hy.1⟩
    rw [germ_res_apply]
    exact e.trans (d.applyGerm y (k hy.1) g _ _ rfl (B.rep U a g eg _ m)).symm
  choose W k mem b hb using loc
  have cover : traceOpen s U ≤ iSup W := by
    rintro _ ⟨x,hx,rfl⟩
    exact Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩
  have compat : IsCompatible A.ring.obj W b := by
    intro i j
    apply section_ext A.ring
    intro x hx
    obtain ⟨y,m,rfl⟩ := k i hx.1
    rw [germ_res_apply,germ_res_apply]
    exact (hb i y hx.1 m).trans (hb j y hx.2 m).symm
  obtain ⟨b',he,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring W _ (fun i => homOfLE (k i)) cover b compat
  refine ⟨b',fun x h => ?_⟩
  let i : I := ⟨x,h⟩
  have e := hb i x (mem i) h
  rw [← he i,germ_res_apply] at e
  exact e

abbrev target (s : PolyhedralStage A) := directImage (stageMap s) (openRing (incOpen s.openW) A.ring)

def Induces (q : B.O.ring ⟶ target s) : Prop :=
  ∀ (U : Opens (Disk s.n)) (a : Scalars B.O.ring U) (x : Source s) (h : stageMap s x ∈ U),
    germ A.ring.obj (traceOpen s U) x.val (traceMem x h) (q.hom.app (op U) a) =
      germMap B x (germ B.O.ring.obj U (stageMap s x) h a)

lemma pullMorphism : ∃ q : B.O.ring ⟶ target s, Induces B q := by
  choose b hb using pullExists B
  have ext (U : Opens (Disk s.n)) (a c : Scalars A.ring (traceOpen s U))
      (h : ∀ (x : Source s) (m : stageMap s x ∈ U),
        germ A.ring.obj (traceOpen s U) x.val (traceMem x m) a =
        germ A.ring.obj (traceOpen s U) x.val (traceMem x m) c) : a = c := by
    apply section_ext A.ring
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  let p (U : Opens (Disk s.n)) : Scalars B.O.ring U →+* Scalars A.ring (traceOpen s U) :=
    { toFun := b U
      map_zero' := ext U _ _ fun x h => by rw [hb,map_zero,map_zero,map_zero]; exact h
      map_one' := ext U _ _ fun x h => by rw [hb,map_one,map_one,map_one]; exact h
      map_add' := fun a c => ext U _ _ fun x h => by rw [hb,map_add,map_add,map_add,hb,hb]; exact h
      map_mul' := fun a c => ext U _ _ fun x h => by rw [hb,map_mul,map_mul,map_mul,hb,hb]; exact h }
  refine ⟨⟨{app := fun U => RingCat.ofHom (p U.unop), naturality := ?_}⟩,hb⟩
  intro U V i
  apply RingCat.hom_ext
  apply RingHom.ext
  intro a
  let j : traceOpen s V.unop ⟶ traceOpen s U.unop :=
    (incOpen s.openW).functor.map ((Opens.map (stageMap s)).map i.unop)
  change b V.unop (B.O.ring.obj.map i a) = A.ring.obj.map j.op (b U.unop a)
  apply ext
  intro x h
  rw [hb V.unop _ x h,germ_res_apply]
  erw [germ_res_apply]
  exact (hb U.unop a x (i.unop.le h)).symm

abbrev sourceRing (s : PolyhedralStage A) := openRing (incOpen s.openW) A.ring

lemma sourceGermEq (x : Source s) {U V : Opens (Source s)} (u : x ∈ U) (v : x ∈ V)
    (a : Scalars (sourceRing s) U) (b : Scalars (sourceRing s) V)
    (eq : germ A.ring.obj (imageOpen s.openW U) x.val ⟨x,u,rfl⟩ a =
      germ A.ring.obj (imageOpen s.openW V) x.val ⟨x,v,rfl⟩ b) :
    germ (sourceRing s).obj U x u a = germ (sourceRing s).obj V x v b := by
  obtain ⟨W,m,i,j,h⟩ := germ_eq A.ring.obj _ _ _ _ _ eq
  let L := (Opens.map (inclusion s.W)).obj W
  have l : L ≤ U := by
    intro y hy
    obtain ⟨z,hz,e⟩ := i.le hy
    exact (show z = y from Subtype.ext e) ▸ hz
  have r : L ≤ V := by
    intro y hy
    obtain ⟨z,hz,e⟩ := j.le hy
    exact (show z = y from Subtype.ext e) ▸ hz
  let k : imageOpen s.openW L ⟶ W := homOfLE (Set.image_preimage_subset (inclusion s.W) _)
  apply germ_ext _ L m (homOfLE l) (homOfLE r)
  have e := congrArg (A.ring.obj.map k.op) h
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← A.ring.obj.map_comp,
    ← A.ring.obj.map_comp] at e
  exact e

variable {B} {q : B.O.ring ⟶ target s}

lemma ontoPull (hq : Induces B q) (x : Source s) : Function.Surjective
    ((stalkFunctor RingCat (stageMap s x)).map q.hom ≫
      stalkPushforward RingCat (stageMap s) (sourceRing s).obj x) := by
  intro t
  obtain ⟨V,m,b,rfl⟩ := exists_germ_eq (sourceRing s).obj t
  have sur : Function.Surjective (germMap B x) :=
    (projectOnto s x).comp (B.E (stageMap s x)).surjective
  obtain ⟨a,ha⟩ := sur (germ A.ring.obj (imageOpen s.openW V) x.val ⟨x,m,rfl⟩ b)
  obtain ⟨U,u,c,rfl⟩ := exists_germ_eq B.O.ring.obj a
  refine ⟨germ B.O.ring.obj U (stageMap s x) u c,?_⟩
  rw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply]
  erw [← ConcreteCategory.comp_apply,stalkPushforward_germ]
  exact sourceGermEq x u m _ _ ((hq U c x u).trans ha)

lemma kerPull (hq : Induces B q) (x : Source s) (a : analyticStalk B.O.ring (stageMap s x))
    (h : (stalkFunctor RingCat (stageMap s x)).map q.hom a = 0) : germMap B x a = 0 := by
  obtain ⟨U,u,c,rfl⟩ := exists_germ_eq B.O.ring.obj a
  rw [stalkFunctor_map_germ_apply] at h
  have e : germ (target s).obj U (stageMap s x) u (q.hom.app (op U) c) =
      germ (target s).obj U (stageMap s x) u 0 := h.trans (map_zero _).symm
  obtain ⟨W,m,i,j,e'⟩ := germ_eq (target s).obj _ _ _ _ _ e
  rw [← hq U c x u]
  let k := (incOpen s.openW).functor.map ((Opens.map (stageMap s)).map i)
  rw [map_zero] at e'
  rw [← germ_res_apply A.ring.obj k x.val (traceMem x m)]
  change A.ring.obj.map k.op (q.hom.app (op U) c) = 0 at e'
  rw [e',map_zero]

lemma spanMove {n r : ℕ} {S : Type} [Ring S] {z w : Cn n}
    (p : germRing z →+* S) (e : z = w) (f : Fin r → Cn n → ℂ)
    (a : Fin r → germRing z) (b : Fin r → germRing w)
    (ha : ∀ i, (a i).val = (f i : Germ (𝓝 z) ℂ))
    (hb : ∀ i, (b i).val = (f i : Germ (𝓝 w) ℂ))
    (k : ∀ g, p g = 0 ↔ g ∈ Ideal.span (Set.range a))
    (g : germRing w) (h : moveProj p e g = 0) :
    g ∈ Ideal.span (Set.range b) := by
  subst w
  rw [show b = a from funext fun i => Subtype.ext ((hb i).trans (ha i).symm)]
  exact (k g).mp h

lemma spanOutside {n r : ℕ} {z : Cn n} (f : Fin r → Cn n → ℂ)
    (b : Fin r → germRing z) (hb : ∀ i, (b i).val = (f i : Germ (𝓝 z) ℂ))
    (i : Fin r) (hi : f i z ≠ 0) (g : germRing z) :
    g ∈ Ideal.span (Set.range b) := by
  have hv : germValue z (b i) = f i z :=
    congrArg Germ.value (hb i)
  have u : IsUnit (translateGerm z 0 (b i)) :=
    germUnit _ |>.mpr (by rw [value_translate,hv]; exact hi)
  have v := u.map (translateGerm 0 z)
  rw [translate_cancel] at v
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) v]
  trivial

lemma hasModel (s : PolyhedralStage A) : Nonempty (Model s) := by
  have : Nonempty (Disk s.n) := ⟨⟨0,fun j => by simp⟩⟩
  let e := fun x : Disk s.n => x.val
  have he := diskOpen s.n
  obtain ⟨O⟩ := Manifold.holoRingExists (BlockGenerators.atlas e he)
  have chart := BlockGenerators.atlasChart e he
  let d := he.toOpenPartialHomeomorph e
  choose E hE using fun y : Disk s.n =>
    manifoldStalk O d BlockGenerators.Single.self y trivial
  refine ⟨⟨_,O,chart,E,?_⟩⟩
  intro U a g h y hy
  exact hE y U hy a g (Eventually.of_forall fun w hw => (h ⟨w,hw⟩).symm)

variable (B)
lemma equationSections (d : Presentation s) :
    ∃ (V : Opens (Disk s.n)) (a : Fin d.e.count → Scalars B.O.ring V),
      (∀ y : Disk s.n, y ∈ V ↔ y.val ∈ d.e.ambient) ∧
      ∀ i y (hy : y ∈ V), (B.E y (germ B.O.ring.obj V y hy (a i))).val =
        (d.e.eqn i : Germ (𝓝 y.val) ℂ) := by
  let V : Opens (Disk s.n) :=
    ⟨Subtype.val ⁻¹' (d.e.ambient : Set _),d.e.ambient.isOpen.preimage continuous_subtype_val⟩
  have lift (i : Fin d.e.count) :
      ∃ a : Scalars B.O.ring V, B.O.eval V a = fun y => d.e.eqn i y.val.val := by
    apply (B.O.image _ _).mpr
    apply (B.chart _ _).mpr
    refine ⟨d.e.eqn i,?_,fun _ => rfl⟩
    apply (holomorphicIff ((diskOpen s.n).isOpenMap _ V.isOpen)).2
    exact ((holomorphicIff d.e.ambient.isOpen).1 (d.e.holo i)).mono (Set.image_preimage_subset _ _)
  choose a ha using lift
  exact ⟨V,a,fun _ => Iff.rfl,fun i => B.rep V (a i) (d.e.eqn i)
    (fun y => (congrFun (ha i) y).symm)⟩

variable {B}
lemma Presentation.inDomain (d : Presentation s) (x : Source s)
    (h : point s x ∈ d.e.ambient) : x.val ∈ d.e.domain := by
  change x.val ∈ (d.e.domain : Set X)
  rw [d.domain]
  refine ⟨x.property,?_⟩
  change tupleValue A s.F x.val ∈ d.e.ambient
  rw [← s.embedding.choose_spec.1 x]
  exact h

lemma Presentation.ofImage (d : Presentation s) (z : Disk s.n)
    (h : z.val ∈ Set.range d.e.coord) : ∃ x : Source s, stageMap s x = z := by
  obtain ⟨y,hy⟩ := h
  have m : y.val ∈ (d.e.domain : Set X) := y.property
  rw [d.domain] at m
  let x : Source s := ⟨y.val,m.1⟩
  exact ⟨x,Subtype.ext ((d.atPoint x y.property).symm.trans hy)⟩

open ProperImmersion Oka in
/-- Chart equations generate the kernel on the image and generate the unit
ideal at the other points of the same ambient open. -/
lemma stageKernel (hq : Induces B q) (x : Source s) : KernelFamily q (stageMap s x) := by
  obtain ⟨d,hx⟩ := hasPresentation s x
  obtain ⟨V,a,hV,ha⟩ := equationSections B d
  have m : stageMap s x ∈ V :=
    (hV _).mpr (show point s x ∈ d.e.ambient by rw [← d.atPoint x hx]; exact d.e.inside _)
  refine kernelFamilyOfGerms q V m a ?_ ?_
  · intro i
    apply section_ext A.ring (traceOpen s V)
    rintro _ ⟨y,hy,rfl⟩
    have h := d.inDomain y ((hV _).mp hy)
    let u : d.e.domain := ⟨y.val,h⟩
    let b := ambientGerm (d.e.eqn i) d.e.ambient.isOpen (d.e.holo i) (d.e.coord u) (d.e.inside u)
    refine (hq V (a i) y hy).trans ?_
    exact (d.applyGerm y h (d.e.eqn i) b _ rfl (ha i _ hy)).trans
      (((d.e.kernel u b).mpr (Ideal.subset_span (Set.mem_range_self i))).trans (map_zero _).symm)
  · intro z hz g hg
    let b := fun i => B.E z (st B.O.ring V z hz (a i))
    have mem : B.E z g ∈ Ideal.span (Set.range b) := by
      by_cases h : ∀ i, d.e.eqn i z.val = 0
      · have im : z.val ∈ Set.range d.e.coord := by
          rw [d.e.image]
          exact ⟨(hV z).mp hz,h⟩
        obtain ⟨y,rfl⟩ := d.ofImage z im
        have l := d.inDomain y ((hV _).mp hz)
        let u : d.e.domain := ⟨y.val,l⟩
        have zero := kerPull hq y g hg
        change project s y (B.E _ g) = 0 at zero
        rw [d.agree y l] at zero
        exact spanMove (d.e.proj u) (d.atPoint y l) d.e.eqn
          (fun i => ambientGerm (d.e.eqn i) d.e.ambient.isOpen (d.e.holo i) _ (d.e.inside u))
          b (fun _ => rfl) (fun i => ha i _ hz) (d.e.kernel u) _ zero
      · obtain ⟨i,hi⟩ := not_forall.mp h
        exact spanOutside d.e.eqn b (fun j => ha j _ hz) i hi _
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
    refine ⟨fun i => (B.E z).symm (c i),(B.E z).injective ?_⟩
    simp only [map_sum,map_mul,RingEquiv.apply_symm_apply]
    exact hc.symm

theorem stageQuotient (s : PolyhedralStage A) : StageQuotient s := by
  obtain ⟨B⟩ := hasModel s
  obtain ⟨q,hq⟩ := pullMorphism B
  have : Nonempty (Disk s.n) := ⟨⟨0,fun j => by simp⟩⟩
  have g := BlockGenerators.chartCoherent _ (diskOpen s.n) B.chart B.O
  have hf : IsClosedEmbedding (stageMap s) := s.embedding.choose_spec.2.1
  obtain ⟨J,j,h,fg⟩ := quotientOnImage hf q g (stageKernel hq) (ontoPull hq)
  exact ⟨_,B.O,B.chart,J,j,q,h,fg⟩
end Stage

/-- Every polyhedral stage is acyclic for the restricted coherent sheaf. -/
theorem stageAcyclic (s : PolyhedralStage A) (coh : coherent F) :
    Acyclic (inverseImage s.W (underlying F)) := by
  obtain ⟨P,O,chart,J,j,q,hq,fg⟩ := stageQuotient s
  let M := openModule (incOpen s.openW) F
  have hf : Topology.IsClosedEmbedding (stageMap s) := s.embedding.choose_spec.2.1
  let N := (ClosedPush.modules (stageMap s) q).obj M
  have hn : coherent N := ClosedPush.quotientPush hf j q hq fg M (openCoherent _ _ coh)
  intro n
  have z := PolydiskB.vanishing _ (diskOpen s.n) 0 (radius s.n) (diskRange s.n)
    O chart N hn (n+1) (Nat.succ_pos n)
  have a : IsZero ((H (Disk s.n) (n+1)).obj (directImage (stageMap s) (underlying M))) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr z
  exact a.of_iso ((ClosedPush.cohomology _ hf (underlying M) (n+1)).some ≪≫
    (H _ (n+1)).mapIso (compareIso s.openW F)).symm


end FourVolumes.AN05.CartanB

namespace FourVolumes.AN05.CartanB
open Filter Topology SectionTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X : TopCat.{0}} {A : ComplexSpace X} {F : Modules A.ring}

namespace Tower

/-- A continuous choice of representatives is unnecessary. We carry a representative
at each step and use openness to change it by an arbitrarily small amount. -/
structure Frames (A : ComplexSpace X) (F : Modules A.ring) where
  Y : Patch A F → Type
  top : ∀ p, TopologicalSpace (Y p)
  metric : ∀ p, @IsCompletelyMetrizableSpace (Y p) (top p)
  read : ∀ p, Y p → Sections F p.W
  onto : ∀ p, Function.Surjective (read p)
  closed : ∀ p q, letI := top p
                  letI := top q
                  IsClosed {a : Y p × Y q |
                    restrict F (inf_le_left : p.W ⊓ q.W ≤ p.W) (read p a.1) =
                      restrict F inf_le_right (read q a.2)}

variable (D : Frames A F) (S : Set (Patch A F)) (U V : Opens X)
abbrev Idx := {p : Patch A F // p ∈ S ∧ p.W ≤ U}
abbrev Coord := ∀ p : Idx S U, D.Y p.val
def Cover : Prop := ∀ x ∈ U, ∃ p : Idx S U, x ∈ p.val.W

structure State where
  sec : Sections F U
  coord : Coord D S U
  spec : ∀ p : Idx S U, restrict F p.property.2 sec = D.read p.val (coord p)

instance coordTopology : TopologicalSpace (Coord D S U) :=
  letI : ∀ p : Idx S U, TopologicalSpace (D.Y p.val) := fun p => D.top p.val
  Pi.topologicalSpace

instance stateTopology : TopologicalSpace (State D S U) :=
  .induced State.coord (coordTopology D S U)

lemma stateOnto : Function.Surjective (State.sec (D := D) (S := S) (U := U)) := by
  intro t
  choose a ha using fun p : Idx S U => D.onto p.val (restrict F p.property.2 t)
  exact ⟨⟨t,a,fun p => (ha p).symm⟩,rfl⟩

lemma countIdx (hS : S.Countable) : Countable (Idx S U) :=
  (hS.mono (fun _ h => h.1) : {p | p ∈ S ∧ p.W ≤ U}.Countable).to_subtype

lemma completeState (hS : S.Countable) (h : Cover S U) :
    IsCompletelyMetrizableSpace (State D S U) := by
  let : ∀ p, TopologicalSpace (D.Y p) := D.top
  have : ∀ p, IsCompletelyMetrizableSpace (D.Y p) := D.metric
  have : Countable (Idx S U) := countIdx S U hS
  have : IsCompletelyMetrizableSpace (Coord D S U) :=
    inferInstanceAs (IsCompletelyMetrizableSpace (∀ p : Idx S U, D.Y p.val))
  let W := fun p : Idx S U => p.val.W
  let k := fun p : Idx S U => homOfLE p.property.2
  have cov : U ≤ iSup W := by
    intro x hx
    exact Opens.mem_iSup.mpr (h x hx)
  let f := fun (a : Coord D S U) (p : Idx S U) => D.read p.val (a p)
  let C := fun a => IsCompatible (underlying F).obj W (f a)
  have cp (b : State D S U) : C b.coord := by
    intro i j
    change restrict F inf_le_left (D.read i.val (b.coord i)) =
      restrict F inf_le_right (D.read j.val (b.coord j))
    rw [← b.spec,← b.spec]
    exact ((F.val.map_comp_apply (k i).op (Opens.infLELeft (W i) (W j)).op b.sec).symm).trans
      (F.val.map_comp_apply (k j).op (Opens.infLERight (W i) (W j)).op b.sec)
  have ce : IsClosedEmbedding (State.coord (D := D) (S := S) (U := U)) := by
    refine ⟨⟨IsInducing.induced _,?_⟩,?_⟩
    · rintro ⟨a,t,ha⟩ ⟨b,u,hb⟩ (e : t = u)
      subst u
      obtain ⟨z,_,hz⟩ := (underlying F).existsUnique_gluing' W U k cov (f t) (cp ⟨a,t,ha⟩)
      have eq : a = b := (hz a ha).trans (hz b hb).symm
      subst b
      rfl
    · have eq : Set.range (State.coord (D := D) (S := S) (U := U)) = {a | C a} := by
        ext a
        constructor
        · rintro ⟨b,rfl⟩
          exact cp b
        · intro ha
          change C a at ha
          obtain ⟨b,hb,_⟩ := (underlying F).existsUnique_gluing' W U k cov (f a) ha
          exact ⟨⟨b,a,hb⟩,rfl⟩
      rw [eq]
      unfold C IsCompatible
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      have c : Continuous (fun a : Coord D S U => (a i, a j)) :=
        (continuous_apply i).prodMk (continuous_apply j)
      exact (D.closed i.val j.val).preimage c
  exact ce.IsCompletelyMetrizableSpace

variable {D S U V}
def up (i : U ≤ V) (p : Idx S U) : Idx S V :=
  ⟨p.val,p.property.1,p.property.2.trans i⟩

structure Step (D : Frames A F) (S : Set (Patch A F)) (i : U ≤ V) (a : Sections F U) where
  move : ∀ p : Idx S U, D.Y p.val → D.Y p.val
  cont : ∀ p, @Continuous _ _ (D.top p.val) (D.top p.val) (move p)
  shift : ∀ p y, D.read p.val (move p y) = restrict F p.property.2 a + D.read p.val y
  opn : ∀ p : Idx S U, @IsOpenMap _ _ (D.top p.val) p.val.space
    (fun y => D.read p.val y - restrict F p.property.2 a)
  bij : ∀ p, Function.Surjective (move p)

variable {i : U ≤ V} {a : Sections F U} (L : Step D S i a)

def Step.down (b : State D S V) : State D S U where
  sec := a + restrict F i b.sec
  coord p := L.move p (b.coord (up i p))
  spec p := by
    rw [L.shift,← show restrict F (up i p).property.2 b.sec =
        D.read p.val (b.coord (up i p)) from b.spec _]
    unfold restrict
    rw [map_add]
    exact congrArg (_ + ·) (F.val.map_comp_apply (homOfLE i).op (homOfLE p.property.2).op _).symm

lemma Step.continuous : Continuous L.down := by
  let : ∀ p, TopologicalSpace (D.Y p) := D.top
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro p
  exact (L.cont p).comp ((continuous_apply (up i p)).comp continuous_induced_dom)

lemma Step.dense (hd : @DenseRange _ (canonical A F U) _ (restrict F i)) :
    DenseRange L.down := by
  classical
  let : ∀ p, TopologicalSpace (D.Y p) := D.top
  let := canonical A F U
  intro b
  apply mem_closure_iff_nhds.mpr
  intro N hN
  rw [nhds_induced] at hN
  obtain ⟨M,hM,e⟩ := mem_comap.mp hN
  rw [nhds_pi] at hM
  obtain ⟨I,hI,T,hT,sub⟩ := Filter.mem_pi.mp hM
  let target (p : Idx S U) := fun y => D.read p.val y - restrict F p.property.2 a
  have near (p : Idx S U) :
      ∀ᶠ t in 𝓝 (b.sec - a), restrict F p.property.2 t ∈ target p '' T p := by
    let := p.val.space
    let q : On A F U := ⟨p.val,p.property.2⟩
    have c : Continuous (restrict F p.property.2) :=
      continuous_iInf_dom (i := q) continuous_induced_dom
    apply c.continuousAt.preimage_mem_nhds
    have eq : restrict F p.property.2 (b.sec - a) = target p (b.coord p) := by
      unfold target
      rw [← b.spec]
      unfold restrict; rw [map_sub]
    rw [eq]
    exact (L.opn p).image_mem_nhds (hT p)
  obtain ⟨_,hn,t,rfl⟩ := mem_closure_iff_nhds.mp (hd (b.sec - a)) _
    ((eventually_all_finite hI).mpr fun p _ => near p)
  have chooseCoord (q : Idx S V) : ∃ y : D.Y q.val,
      D.read q.val y = restrict F q.property.2 t ∧
        ∀ (h : q.val.W ≤ U), ∀ _hp : (⟨q.val,q.property.1,h⟩ : Idx S U) ∈ I,
          L.move ⟨q.val,q.property.1,h⟩ y ∈ T ⟨q.val,q.property.1,h⟩ := by
    by_cases k : ∃ h : q.val.W ≤ U, (⟨q.val,q.property.1,h⟩ : Idx S U) ∈ I
    · obtain ⟨h,hp⟩ := k
      let p : Idx S U := ⟨q.val,q.property.1,h⟩
      obtain ⟨v,hv,eq⟩ := hn p hp
      obtain ⟨y,rfl⟩ := L.bij p v
      refine ⟨y,?_,fun _ _ => hv⟩
      unfold target at eq
      rw [L.shift,add_sub_cancel_left] at eq
      exact eq.trans (F.val.map_comp_apply (homOfLE i).op (homOfLE h).op _).symm
    · obtain ⟨y,hy⟩ := D.onto q.val (restrict F q.property.2 t)
      exact ⟨y,hy,fun h hp => (k ⟨h,hp⟩).elim⟩
  choose y hy using chooseCoord
  let c : State D S V := ⟨t,y,fun q => (hy q).1.symm⟩
  exact ⟨L.down c,e (sub (show (L.down c).coord ∈ I.pi T from
    fun p hp => (hy (up i p)).2 p.property.2 hp)),c,rfl⟩

open private solveNear from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DenseInverse

variable (D S)
lemma solve (U : ℕ → Opens X) (i : ∀ n, U n ≤ U (n+1))
    (hS : S.Countable) (hc : ∀ n, Cover S (U n))
    (hd : ∀ n, @DenseRange _ (canonical A F (U n)) _ (restrict F (i n)))
    (a : ∀ n, Sections F (U n)) (L : ∀ n, Step D S (i n) (a n)) (j : ℕ) :
    DenseRange (fun b : {b : ∀ n, State D S (U n) // ∀ n, b n = (L n).down (b (n+1))} =>
      b.val j) := by
  let Y := fun n => State D S (U n)
  have : ∀ n, IsCompletelyMetrizableSpace (Y n) := fun n => completeState D S _ hS (hc n)
  let : ∀ n, Zero (Y n) := fun n => ⟨(stateOnto (D := D) (S := S) (U := U n) 0).choose⟩
  let := fun n => upgradeIsCompletelyMetrizable (Y n)
  apply Metric.denseRange_iff.mpr
  intro b ε hε
  obtain ⟨c,eq,h⟩ := solveNear (X := Y) (fun n => (L n).down)
    (fun n => (L n).continuous) (fun n => (L n).dense (hd n)) j b (half_pos hε)
  exact ⟨⟨c,eq⟩,h.trans_lt (half_lt_self hε)⟩

variable {S}
def Enough (A : ComplexSpace X) (F : Modules A.ring) : Prop :=
  ∀ (U : Opens X) (x : U), ∃ p : On A F U, x.val ∈ p.val.W

lemma select [SecondCountableTopology X] (h : Enough A F) (U : ℕ → Opens X)
    (extra : Set (Patch A F)) (he : extra.Countable) :
    ∃ S : Set (Patch A F), S.Countable ∧ extra ⊆ S ∧ ∀ n, Cover S (U n) := by
  choose T ht eq using fun n => isOpen_iUnion_countable
    (fun p : On A F (U n) => (p.val.W : Set X)) (fun p => p.val.W.isOpen)
  refine ⟨extra ∪ ⋃ n, Subtype.val '' T n,
    he.union (Set.countable_iUnion fun n => (ht n).image _),Set.subset_union_left,?_⟩
  intro n x hx
  obtain ⟨p,hp⟩ := h (U n) ⟨x,hx⟩
  have m : x ∈ ⋃ p ∈ T n, (p.val.W : Set X) := by
    rw [eq n]
    exact Set.mem_iUnion.mpr ⟨p,hp⟩
  obtain ⟨p,pt,xp⟩ := Set.mem_iUnion₂.mp m
  exact ⟨⟨p.val,Or.inr (Set.mem_iUnion.mpr ⟨n,p,pt,rfl⟩),p.property⟩,xp⟩

variable [SecondCountableTopology X] (h : Enough A F)
    (U : ℕ → Opens X) (i : ∀ n, U n ≤ U (n+1))
    (hd : ∀ n, @DenseRange _ (canonical A F (U n)) _ (restrict F (i n)))

include h hd in
lemma difference (L : ∀ S n a, Step D S (i n) a) :
    Function.Surjective (fun b : ∀ j, Sections F (U j) =>
      fun j => b j - restrict F (i j) (b (j+1))) := by
  intro a
  obtain ⟨S,hS,_,hc⟩ := select h U ∅ Set.countable_empty
  let f := fun n => L S n (a n)
  have dense := solve D S U i hS hc hd a f 0
  obtain ⟨b,_⟩ := dense.exists_mem_open isOpen_univ
    ⟨(stateOnto (D := D) (S := S) (U := U 0) 0).choose,Set.mem_univ _⟩
  refine ⟨fun j => (b.val j).sec,funext fun j => sub_eq_iff_eq_add.mpr ?_⟩
  exact congrArg State.sec (b.property j)

include h hd in
lemma projection (L : ∀ S n, Step D S (i n) 0)
    (readCont : ∀ p, @Continuous _ _ (D.top p) p.space (D.read p)) (j : ℕ) :
    letI := canonical A F (U j)
    DenseRange (fun b : {b : ∀ n, Sections F (U n) //
      ∀ n, b n = restrict F (i n) (b (n+1))} => b.val j) := by
  let := canonical A F (U j)
  let : ∀ p, TopologicalSpace (D.Y p) := D.top
  intro x
  apply mem_closure_iff_nhds.mpr
  intro N hN
  rw [nhds_iInf] at hN
  obtain ⟨I,hI,T,hT,rfl⟩ := Filter.mem_iInf.mp hN
  obtain ⟨S,hS,inc,hc⟩ := select h U (Subtype.val '' I) (hI.countable.image _)
  obtain ⟨b,hb⟩ := stateOnto (D := D) (S := S) (U := U j) x
  have near : ∀ᶠ c in 𝓝 b, c.sec ∈ ⋂ p, T p := by
    have : Finite I := hI
    simp only [Set.mem_iInter]
    apply eventually_all.mpr
    intro p
    let q : Idx S (U j) := ⟨p.val.val,inc ⟨p.val,p.property,rfl⟩,p.val.property⟩
    let := q.val.space
    let := test A F (U j) p.val
    have c : @Continuous _ _ (stateTopology D S (U j)) q.val.space
        (fun z : State D S (U j) => restrict F q.property.2 z.sec) := by
      simp only [State.spec]
      exact (readCont _).comp ((continuous_apply q).comp continuous_induced_dom)
    have d : @Continuous _ _ (stateTopology D S (U j)) (test A F (U j) p.val)
        State.sec := continuous_induced_rng.mpr c
    exact d.continuousAt.eventually (show T p ∈ @nhds _ (test A F (U j) p.val) b.sec
      by rw [hb]; exact hT p)
  have dense := solve D S U i hS hc hd (fun _ => 0) (L S) j
  obtain ⟨_,hn,c,rfl⟩ := mem_closure_iff_nhds.mp (dense b) _ near
  refine ⟨(c.val j).sec,hn,⟨fun n => (c.val n).sec,fun n => ?_⟩,rfl⟩
  exact (congrArg State.sec (c.property n)).trans (zero_add _)
end Tower

namespace Tower
abbrev Tuple (P : Patch A F) := Fin P.rank → Coeff P.D
abbrev Data (P : Patch A F) := Σ _ : Sections F P.W, Tuple P

variable (P Q : Patch A F)

/- For the homogeneous problem a section outside the lift range must
be approximated exactly in the coinduced topology. -/
open Classical in
def active (fixed : Bool) (s : Sections F P.W) : Prop := fixed = false ∨ s ∈ Set.range P.lift

open Classical in
def decode (fixed : Bool) (y : Data P) :=
  if active P fixed y.1 then y.1 + P.lift y.2 else y.1

def Displacements (P : Patch A F) : Prop :=
  (∃ b, P.lift b = 0) ∧
  ∀ a b : Tuple P, ∃ f : Tuple P → Tuple P, Continuous f ∧ f a = b ∧
    ∀ t, P.lift (f t) = P.lift t - P.lift a + P.lift b

lemma decodeOpen (h : Displacements P) (fixed : Bool) (d : Sections F P.W)
    (hd : fixed = true → d = 0) :
    @IsOpenMap _ _ inferInstance P.space (fun y => decode P fixed y - d) := by
  intro U hU
  apply isOpen_coinduced.mpr
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨⟨s,b⟩,hu,e⟩
  change decode P fixed ⟨s,b⟩ - d = P.lift a at e
  by_cases k : active P fixed s
  · obtain ⟨f,hf,eq,hf'⟩ := h.2 a b
    have m : ∀ᶠ t in 𝓝 a, (⟨s,f t⟩ : Data P) ∈ U := by
      have cf : Continuous (fun t => (⟨s,f t⟩ : Data P)) :=
        (show Continuous (fun v : Tuple P => (⟨s,v⟩ : Data P)) from continuous_sigmaMk (σ := fun _ : Sections F P.W => Tuple P) (i := s)).comp hf
      exact cf.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [eq] using hu))
    filter_upwards [m] with t ht
    refine ⟨⟨s,f t⟩,ht,?_⟩
    simp only [decode,ite_eq_left k] at e ⊢
    rw [hf',← e]
    abel
  · have z : fixed = true := by cases fixed <;> simp_all [active]
    simp only [decode,ite_eq_right k,hd z,sub_zero] at e
    exact (k (Or.inr ⟨a,e.symm⟩)).elim

lemma decodeCont (h : Displacements P) :
    @Continuous _ _ inferInstance P.space (decode P true) := by
  let := P.space
  apply continuous_sigma_iff.mpr
  intro s
  by_cases k : active P true s
  · obtain ⟨a,ha⟩ := k.resolve_left (by decide)
    obtain ⟨z,hz⟩ := h.1
    obtain ⟨f,hf,_,e⟩ := h.2 z a
    have eq : (fun b => decode P true ⟨s,b⟩) = P.lift ∘ f := by
      funext b
      simp [decode,k,e,hz,ha,add_comm]
    rw [eq]
    exact (show Continuous P.lift from continuous_coinduced_rng).comp hf
  · simp only [decode,ite_eq_right k]
    exact continuous_const

def ClosedMatch (P Q : Patch A F) : Prop :=
  ∀ (s : Sections F P.W) (t : Sections F Q.W),
    IsClosed {b : Tuple P × Tuple Q |
      restrict F (inf_le_left : P.W ⊓ Q.W ≤ P.W) (s + P.lift b.1) =
        restrict F inf_le_right (t + Q.lift b.2)}

lemma decodeForm (h : Displacements P) (fixed : Bool) (s : Sections F P.W) :
    ∃ f : Tuple P → Tuple P, Continuous f ∧ ∀ t, decode P fixed ⟨s,t⟩ = s + P.lift (f t) := by
  by_cases k : active P fixed s
  · exact ⟨id,continuous_id,fun t => by simp [decode,k]⟩
  obtain ⟨a,ha⟩ := h.1
  exact ⟨fun _ => a,continuous_const,fun t => by simp [decode,k,ha]⟩

lemma closedData (h : Displacements P) (k : Displacements Q) (cl : ClosedMatch P Q) (m : Bool) :
    IsClosed {a : Data P × Data Q |
      restrict F (inf_le_left : P.W ⊓ Q.W ≤ P.W) (decode P m a.1) =
        restrict F inf_le_right (decode Q m a.2)} := by
  apply isClosed_iff_frequently.mpr
  rintro ⟨⟨s,a⟩,⟨t,b⟩⟩ freq
  obtain ⟨f,hf,ef⟩ := decodeForm P h m s
  obtain ⟨g,hg,eg⟩ := decodeForm Q k m t
  let j : Tuple P × Tuple Q → Data P × Data Q := Prod.map (fun x => (⟨s,x⟩ : Data P)) (fun y => (⟨t,y⟩ : Data Q))
  have op : IsOpenMap j := (isOpenMap_sigmaMk (σ := fun _ : Sections F P.W => Tuple P) (i := s)).prodMap (isOpenMap_sigmaMk (σ := fun _ : Sections F Q.W => Tuple Q) (i := t))
  have E := isOpenMap_iff_nhds_le.mp op (a,b)
  have H := freq.filter_mono E
  simp only [Filter.frequently_map,Set.mem_ofPred_eq,j,Prod.map,ef,eg] at H ⊢
  exact isClosed_iff_frequently.mp ((cl s t).preimage (hf.prodMap hg)) (a,b) H

structure Input (A : ComplexSpace X) (F : Modules A.ring) : Prop where
  cover : Enough A F
  move : ∀ P : Patch A F, Displacements P
  complete : ∀ P : Patch A F, IsCompletelyMetrizableSpace (Tuple P)
  closed : ∀ P Q : Patch A F, ClosedMatch P Q

def frames (H : Input A F) (m : Bool) : Frames A F where
  Y := Data
  top _ := inferInstance
  metric p := by
    have := H.complete p
    exact IsCompletelyMetrizableSpace.sigma
  read p := decode p m
  onto p s := by
    obtain ⟨z,hz⟩ := (H.move p).1
    exact ⟨⟨s,z⟩,by simp [decode,hz]⟩
  closed p q := closedData p q (H.move p) (H.move q) (H.closed p q) m

variable (H : Input A F) (S : Set (Patch A F)) {U V : Opens X} (i : U ≤ V)

def affine (a : Sections F U) : Step (frames H false) S i a where
  move p y := ⟨restrict F p.property.2 a + y.1,y.2⟩
  cont p := by
    change Continuous (fun y : Data p.val => (⟨restrict F p.property.2 a + y.1,y.2⟩ : Data p.val))
    exact continuous_sigma_iff.mpr fun s => continuous_sigmaMk (σ := fun _ : Sections F p.val.W => Tuple p.val) (i := restrict F p.property.2 a + s)
  shift p y := by simp [frames,decode,active,add_assoc]
  opn p := decodeOpen _ (H.move p.val) _ _ (by simp)
  bij p := by
    rintro ⟨s,b⟩
    refine ⟨⟨-restrict F p.property.2 a + s,b⟩,?_⟩
    simp

def homogeneous : Step (frames H true) S i 0 where
  move _ := id
  cont p := by change Continuous (id : Data p.val → Data p.val); exact continuous_id
  shift p y := by simp [restrict]
  opn p := decodeOpen _ (H.move p.val) _ _ (by simp [restrict])
  bij _ := Function.surjective_id
end Tower

namespace Tower
variable {n : ℕ} {D : Opens (Cn n)}

def fn (a : Coeff D) := a.property.choose
lemma holo (a : Coeff D) : HolomorphicOn (fn a) D := a.property.choose_spec.1
lemma eval (a : Coeff D) (z : D) : fn a z.val = a.val z := a.property.choose_spec.2 z

lemma compactLimit {ι : Type} {l : Filter ι} {a : ι → Coeff D} {b : Coeff D}
    (h : Tendsto a l (𝓝 b)) : TendstoCompactOpenOn (fun i => fn (a i)) (fn b) l D := by
  intro K hK
  simp only [eval]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (continuous_subtype_val.continuousAt.tendsto.comp h) _ hK

lemma coeffComplete (D : Opens (Cn n)) : IsCompletelyMetrizableSpace (Coeff D) := by
  classical
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  apply IsClosed.isCompletelyMetrizableSpace
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha h
  let g : Cn n → ℂ := fun z => if hz : z ∈ D then b ⟨z,hz⟩ else 0
  have e (z : D) : g z.val = b z := dite_eq_left z.property
  let t : ℕ → Coeff D := fun i => ⟨a i,ha i⟩
  have conv : TendstoCompactOpenOn (fun i => fn (t i)) g atTop D := by
    intro K hK
    simp only [eval,e]
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _ hK
  exact ⟨g,(holomorphicLimit D.isOpen (fun i => holo (t i)) conv).1,e⟩

def zeroC (D : Opens (Cn n)) : Coeff D :=
  ⟨0,fun _ => 0,(holomorphicIff D.isOpen).mpr (differentiableOn_const _),fun _ => rfl⟩

def shiftC (a b t : Coeff D) : Coeff D :=
  ⟨t.val - a.val + b.val,fun z => fn t z - fn a z + fn b z,
    (holomorphicIff D.isOpen).mpr (((powerDifferentiable (holo t)).sub
      (powerDifferentiable (holo a))).add (powerDifferentiable (holo b))),
    fun z => by simp only [eval]; rfl⟩

lemma shiftContinuous (a b : Coeff D) : Continuous (shiftC a b) :=
  ((continuous_subtype_val.sub continuous_const).add continuous_const).subtype_mk _

lemma displacements (P : Patch A F) : Displacements P := by
  have z : P.q (zeroC P.D) = 0 := by
    apply section_ext A.ring
    intro x hx
    rw [P.germs _ (fun _ => 0) ((holomorphicIff P.D.isOpen).mpr (differentiableOn_const _))
      (fun _ => rfl) ⟨x,hx⟩]
    exact (map_zero _).trans (map_zero _).symm
  refine ⟨⟨fun _ => zeroC _,by simp [Patch.lift,z]⟩,?_⟩
  intro a b
  refine ⟨fun t j => shiftC (a j) (b j) (t j),
    continuous_pi fun j => (shiftContinuous _ _).comp (continuous_apply j),?_,?_⟩
  · exact funext fun i => Subtype.ext (by change (a i).val - (a i).val + (b i).val = _; simp)
  intro t
  have eq (i) : P.q (shiftC (a i) (b i) (t i)) = P.q (t i) - P.q (a i) + P.q (b i) := by
    apply section_ext A.ring
    intro x hx
    let y : P.W := ⟨x,hx⟩
    rw [map_add,map_sub,P.germs _ _ (holo _) (eval _) y,P.germs _ _ (holo _) (eval _) y,
      P.germs _ _ (holo _) (eval _) y,P.germs _ _ (holo _) (eval _) y]
    rw [← map_sub,← map_add]
    apply congrArg
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [P.D.isOpen.eventually_mem ((P.cut ⟨x,P.sub hx⟩).mp hx)] with w hw
    exact (eval _ ⟨w,hw⟩).trans (by
      change (t i).val ⟨w,hw⟩ - (a i).val ⟨w,hw⟩ + (b i).val ⟨w,hw⟩ =
        fn (t i) w - fn (a i) w + fn (b i) w
      rw [eval _ ⟨w,hw⟩,eval _ ⟨w,hw⟩,eval _ ⟨w,hw⟩])
  simp only [Patch.lift,eq,add_smul,sub_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

end Tower

namespace Tower

lemma enough (h : coherent F) : Enough A F := by
  intro U x
  obtain ⟨n,e,hx⟩ := A.cover x.val
  obtain ⟨V,hv,r,s,hs⟩ := h.1 x.val
  obtain ⟨T,ot,et⟩ := e.embedding.isInducing.isOpen_iff.mp
    ((U ⊓ V).isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  have ht (y : e.domain) : e.coord y ∈ T ↔ y.val ∈ U ⊓ V := Set.ext_iff.mp et y
  let y : e.domain := ⟨x.val,hx⟩
  obtain ⟨ρ,k,_⟩ := (holomorphicIff (e.ambient.isOpen.inter ot)).mpr
    (differentiableOn_const (0 : ℂ)) (e.coord y) ⟨e.inside _,(ht y).mpr ⟨x.property,hv⟩⟩
  let D : Opens (Cn n) := ⟨_,SpaceCharts.discOpen (e.coord y) ρ⟩
  let W : Opens X := ⟨_,e.domain.isOpen.isOpenMap_subtype_val _
    (D.isOpen.preimage e.embedding.continuous)⟩
  have sub : W ≤ e.domain := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have cut (z : e.domain) : z.val ∈ W ↔ e.coord z ∈ D := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact (Subtype.ext he : w = z) ▸ (show e.coord w ∈ D from hw)
    exact fun hz => ⟨z,hz,rfl⟩
  have le : W ≤ U ⊓ V := by rintro _ ⟨z,hz,rfl⟩; exact (ht z).mp (k hz).2
  have lift (a : Coeff D) : ∃ b : Scalars A.ring W, ∀ z : W,
      germ A.ring.obj W z.val z.property b =
        e.proj ⟨z.val,sub z.property⟩
          (ambientGerm (fn a) D.isOpen (holo a) _ ((cut ⟨z.val,sub z.property⟩).mp z.property)) := by
    choose L i c m hc using fun z : W => e.sections D _ (holo a)
      ⟨z.val,sub z.property⟩ ((cut _).mp z.property)
    have j (z : W) : L z ≤ W := fun w hw => (cut ⟨w,i z hw⟩).mpr (hc z ⟨w,hw⟩).choose
    have cover : W ≤ iSup L := fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,m _⟩
    have compat : IsCompatible A.ring.obj L c := by
      intro u v
      apply section_ext A.ring
      intro z hz
      rw [germ_res_apply,germ_res_apply]
      exact (hc u ⟨z,hz.1⟩).choose_spec.trans (hc v ⟨z,hz.2⟩).choose_spec.symm
    obtain ⟨b,hb,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring L _ (fun z => homOfLE (j z)) cover c compat
    refine ⟨b,fun z => ?_⟩
    obtain ⟨_,eq⟩ := hc z ⟨z.val,m z⟩
    rw [← hb z,germ_res_apply] at eq
    exact eq
  choose q hq using lift
  refine ⟨⟨⟨n,e,D,⟨_,ρ,rfl⟩,fun _ hz => (k hz).1,W,sub,cut,q,?_,r,_,
    Operations.smaller hs (le.trans inf_le_right)⟩,le.trans inf_le_left⟩,
    (cut y).mpr (fun j => by simpa using ρ.property j)⟩
  intro a g hg eg z
  rw [hq]
  apply congrArg
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [D.isOpen.eventually_mem ((cut ⟨z.val,sub z.property⟩).mp z.property)] with w hw
  exact (eval a ⟨w,hw⟩).trans (eg ⟨w,hw⟩).symm

open PolyExhaustion
lemma transition {n m : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n)
    (d : AnalyticChart A.toLocalComplexSheaf m) (x : X) (hx : x ∈ e.domain) (hy : x ∈ d.domain) :
    ∃ (g : Cn n → Cn m) (h : g (e.coord ⟨x,hx⟩) = d.coord ⟨x,hy⟩)
      (k : ∀ᶠ z in 𝓝 (e.coord ⟨x,hx⟩), DifferentiableAt ℂ g z),
      d.proj ⟨x,hy⟩ = (e.proj ⟨x,hx⟩).comp (pull g k.self_of_nhds h k) := by
  let y : e.domain := ⟨x,hx⟩
  let z : d.domain := ⟨x,hy⟩
  choose u hu using fun i => e.onto y (d.proj z (coordAt _ i))
  choose f hf eq using fun i => (u i).property
  let g : Cn n → Cn m := fun a i => f i a
  have hg : g (e.coord y) = d.coord z := by
    funext i
    obtain ⟨v,_,hv,hc,hk,_⟩ := (SpaceCharts.chartAlgebra e y).2
    obtain ⟨w,_,hw,hd,hl,_⟩ := (SpaceCharts.chartAlgebra d z).2
    have H : w (e.proj y (u i) - globalGerm A (A.scalar ⊤ (d.coord z i)) x) = 0 := by
      rw [hu,map_sub,hw,← scalarGerm A d.domain _ z.property,hd]
      exact sub_self _
    have L := (hk _).mpr ((hl _).mp H)
    rw [map_sub,hv,← scalarGerm A e.domain _ y.property,hc] at L
    refine Eq.trans ?_ (sub_eq_zero.mp L)
    exact congrArg Germ.value (eq i)
  have dg : ∀ᶠ a in 𝓝 (e.coord y), DifferentiableAt ℂ g a := by
    apply Eventually.mono _ fun a h => differentiableAt_pi.mpr h
    apply eventually_all.mpr
    intro i
    obtain ⟨D,o,h,hf⟩ := hf i
    exact (o.eventually_mem h).mono fun a ha => (powerDifferentiable hf).differentiableAt (o.mem_nhds ha)
  refine ⟨g,hg,dg,analyticUnique _ _ (d.onto z) ?_ ?_⟩
  · intro c
    exact ((d.constants z c _ rfl).trans (scalarGerm A _ _ _ c)).trans
      ((e.constants y c _ rfl).trans (scalarGerm A _ _ _ c)).symm
  · intro i
    exact (hu i).symm.trans (congrArg (e.proj y) (Subtype.ext (eq i).symm))

end Tower

namespace Tower
open Operations Oka
variable {n r : ℕ} {z : Cn n} {x : X} {V : Opens X} (hx : x ∈ V)
  (p : germRing z →+* analyticStalk A.ring x)

def rel (s : Fin r → Sections F V) :
    Submodule (germRing z) (Fin r → germRing z) where
  carrier := {v | ∃ (W : Opens X) (i : W ≤ V) (h : x ∈ W) (a : Fin r → Scalars A.ring W),
    familyMap F s i a = 0 ∧ ∀ j, st A.ring W x h (a j) = p (v j)}
  zero_mem' := by
    refine ⟨V,le_rfl,hx,0,map_zero _,fun j => ?_⟩
    simp
  add_mem' := by
    rintro v w ⟨U,i,hu,a,ha,ea⟩ ⟨W,j,hw,b,hb,eb⟩
    let l : U ⊓ W ≤ U := inf_le_left
    let k : U ⊓ W ≤ W := inf_le_right
    refine ⟨U ⊓ W,l.trans i,⟨hu,hw⟩,restrictTuple A.ring l a + restrictTuple A.ring k b,?_,?_⟩
    · rw [map_add,← familyMap_restrict F s i l,← familyMap_restrict F s j k,ha,hb,rz,rz,zero_add]
    intro t
    rw [Pi.add_apply,map_add,Pi.add_apply,map_add,← ea,← eb]
    exact congrArg₂ (· + ·) (stRes _ l _ _) (stRes _ k _ _)
  smul_mem' := by
    rintro u v ⟨U,i,hu,a,ha,ea⟩
    obtain ⟨W,hw,b,eb⟩ := exists_germ_eq A.ring.obj (p u)
    let l : U ⊓ W ≤ U := inf_le_left
    let k : U ⊓ W ≤ W := inf_le_right
    refine ⟨U ⊓ W,l.trans i,⟨hu,hw⟩,rs A.ring k b • restrictTuple A.ring l a,?_,?_⟩
    · rw [map_smul,← familyMap_restrict F s i l,ha,rz,smul_zero]
    intro t
    rw [Pi.smul_apply,smul_eq_mul,map_mul,Pi.smul_apply,smul_eq_mul,map_mul,← ea,← eb]
    exact congrArg₂ (· * ·) (stRes _ k _ _) (stRes _ l _ _)

def Converges (D : Opens (Cn n)) (h : z ∈ D)
    (a : ℕ → Scalars A.ring V) (b : Scalars A.ring V) : Prop :=
  ∃ (f : ℕ → Cn n → ℂ) (g : Cn n → ℂ) (hf : ∀ i, HolomorphicOn (f i) D)
    (hg : HolomorphicOn g D), TendstoUniformlyOn f g atTop D ∧
    (∀ i, st A.ring V x hx (a i) = p (ambientGerm (f i) D.isOpen (hf i) z h)) ∧
    st A.ring V x hx b = p (ambientGerm g D.isOpen hg z h)

lemma vanishLimit {D : Opens (Cn n)} {h : z ∈ D}
    (s : Fin r → Sections F V) (a : ℕ → Fin r → Scalars A.ring V) (b : Fin r → Scalars A.ring V)
    (ha : ∀ i, familyMap F s le_rfl (a i) = 0)
    (hc : ∀ j, Converges hx p D h (fun i => a i j) (b j)) :
    germAt F V ⟨x,hx⟩ (familyMap F s le_rfl b) = 0 := by
  choose f g hf hg conv ea eb using hc
  let M := rel hx p s
  have mem (i) : ∃ u ∈ M, ∀ j, (f j i : Germ (𝓝 z) ℂ) = (u j).val :=
    ⟨fun j => ambientGerm _ D.isOpen (hf j i) z h,⟨V,le_rfl,hx,a i,ha i,fun j => ea j i⟩,fun _ => rfl⟩
  obtain ⟨_,v,⟨W,k,hw,c,ec,ev⟩,e⟩ := closedGerms M (fun i j => f j i) g D.isOpen h
    (fun i j => hf j i) mem conv
  obtain ⟨N,l,hn,en⟩ := stEq c (restrictTuple A.ring k b) hw (fun j =>
    (ev j).trans ((congrArg p (Subtype.ext (e j).symm)).trans
      ((eb j).symm.trans (stRes A.ring k hw _).symm)))
  have eq : restrict F l (restrict F k (familyMap F s le_rfl b)) = 0 := by
    rw [familyMap_restrict,familyMap_restrict,← en,← familyMap_restrict F s k l,ec,rz]
  have H := congrArg (germAt F N ⟨x,hn⟩) eq
  rw [map_zero] at H
  exact (germ_res_apply (underlying F).obj (homOfLE k) x hw _).symm.trans
    ((germ_res_apply (underlying F).obj (homOfLE l) x hn _).symm.trans H)

lemma sumLimit {D : Opens (Cn n)} {h : z ∈ D} {J : Type} [Fintype J]
    (s : J → Sections F V) (a : ℕ → J → Scalars A.ring V) (b : J → Scalars A.ring V)
    (ha : ∀ i, ∑ j, a i j • s j = 0)
    (hc : ∀ j, Converges hx p D h (fun i => a i j) (b j)) :
    germAt F V ⟨x,hx⟩ (∑ j, b j • s j) = 0 := by
  let e := (Fintype.equivFin J).symm
  have E (c : J → Scalars A.ring V) :
      familyMap F (s ∘ e) le_rfl (c ∘ e) = ∑ j, c j • s j := by
    change (∑ i, c (e i) • restrict F le_rfl (s (e i))) = _
    simp only [rid]
    exact e.sum_comp (fun j => c j • s j)
  rw [← E]
  exact vanishLimit hx p (s ∘ e) (fun i => a i ∘ e) (b ∘ e)
    (fun i => (E _).trans (ha i)) (fun j => hc (e j))


open private ambientUniform from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits
lemma convergePull (P : Patch A F) (k : V ≤ P.W)
    (g : Cn n → Cn P.dim) (hg : g z = P.e.coord ⟨x,P.sub (k hx)⟩)
    (dg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w)
    (eq : P.e.proj ⟨x,P.sub (k hx)⟩ = p.comp (PolyExhaustion.pull g dg.self_of_nhds hg dg))
    {D : Opens (Cn n)} (h : z ∈ D) (hd : DifferentiableOn ℂ g D)
    {K : Set (Cn n)} (sub : (D : Set _) ⊆ K) (comp : IsCompact (g '' K))
    (im : g '' K ⊆ P.D) {a : ℕ → Coeff P.D} {b : Coeff P.D} (c : Tendsto a atTop (𝓝 b)) :
    Converges hx p D h (fun i => rs A.ring k (P.q (a i))) (rs A.ring k (P.q b)) := by
  have H (t : Coeff P.D) : HolomorphicOn (fn t ∘ g) D :=
    (holomorphicIff D.isOpen).mpr ((powerDifferentiable (holo t)).comp hd fun w hw => im ⟨w,sub hw,rfl⟩)
  have E (t : Coeff P.D) : st A.ring V x hx (rs A.ring k (P.q t)) =
      p (ambientGerm (fn t ∘ g) D.isOpen (H t) z h) := by
    refine (stRes A.ring k hx _).trans ((P.germs t _ (holo t) (eval t) ⟨x,k hx⟩).trans ?_)
    rw [eq]
    rfl
  exact ⟨_,_,fun i => H (a i),H b,((ambientUniform (compactLimit c) _ im comp).comp g).mono
    (fun w hw => ⟨w,sub hw,rfl⟩),fun i => E (a i),E b⟩
end Tower

namespace Tower
open Operations Oka
variable (P Q : Patch A F)
abbrev Index := Option (Fin P.rank ⊕ Fin Q.rank)
abbrev overlap := P.W ⊓ Q.W

def row (s : Sections F P.W) (t : Sections F Q.W) : Index P Q → Sections F (overlap P Q)
  | none => restrict F inf_le_left s - restrict F inf_le_right t
  | some (.inl i) => restrict F inf_le_left (P.row i)
  | some (.inr i) => -restrict F inf_le_right (Q.row i)

def scalar (b : Tuple P × Tuple Q) : Index P Q → Scalars A.ring (overlap P Q)
  | none => 1
  | some (.inl i) => rs A.ring inf_le_left (P.q (b.1 i))
  | some (.inr i) => rs A.ring inf_le_right (Q.q (b.2 i))

lemma restrictLift {V : Opens X} (l : V ≤ P.W) (s : Sections F P.W) (b : Tuple P) :
    restrict F l (s + P.lift b) =
      restrict F l s + ∑ i, rs A.ring l (P.q (b i)) • restrict F l (P.row i) := by
  have E : P.lift b = familyMap F P.row le_rfl (fun i => P.q (b i)) := by
    change _ = ∑ i, P.q (b i) • restrict F le_rfl (P.row i)
    simp only [rid,Patch.lift]
  rw [E,show ∀ t, restrict F l (s + t) = _ + restrict F l t from
    fun t => map_add (F.val.restrictₛₗ (homOfLE l).op) s t,familyMap_restrict]
  rfl

lemma equation (s : Sections F P.W) (t : Sections F Q.W) (b : Tuple P × Tuple Q) :
    (∑ j, scalar P Q b j • row P Q s t j) =
      restrict F (inf_le_left : P.W ⊓ Q.W ≤ P.W) (s + P.lift b.1) -
        restrict F inf_le_right (t + Q.lift b.2) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,restrictLift,restrictLift]
  simp only [scalar,row,one_smul,smul_neg,Finset.sum_neg_distrib]
  abel

lemma closedMatch : ClosedMatch P Q := by
  have := coeffComplete P.D
  have := coeffComplete Q.D
  intro s t
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha hb
  apply section_ext (underlying F)
  intro x hx
  let y : P.e.domain := ⟨x,P.sub hx.1⟩
  let z := P.e.coord y
  let p := P.e.proj y
  obtain ⟨g,hg,dg,eq⟩ := transition (A := A) P.e Q.e x (P.sub hx.1) (Q.sub hx.2)
  have hd : z ∈ P.D := (P.cut y).mp hx.1
  have he : g z ∈ Q.D := hg.symm ▸ (Q.cut _).mp hx.2
  obtain ⟨r,hr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (P.D.isOpen.mem_nhds hd) (inter_mem dg
      (dg.self_of_nhds.continuousAt.preimage_mem_nhds (Q.D.isOpen.mem_nhds he))))
  let K := Metric.closedBall z r
  let D : Opens (Cn P.dim) := ⟨Metric.ball z r,Metric.isOpen_ball⟩
  have h : z ∈ D := Metric.mem_ball_self hr
  have sub : (D : Set _) ⊆ K := Metric.ball_subset_closedBall
  have dk : DifferentiableOn ℂ g K := fun w hw => (inc hw).2.1.differentiableWithinAt
  have ck : IsCompact K := isCompact_closedBall _ _
  have C (j) : Converges (V := overlap P Q) hx p D h
      (fun i => scalar P Q (a i) j) (scalar P Q b j) := by
    rcases j with _ | (i | i)
    · have ho : HolomorphicOn (fun _ : Cn P.dim => 1) (D : Set (Cn P.dim)) :=
        (holomorphicIff D.isOpen).mpr (differentiableOn_const _)
      exact ⟨_,_,fun _ => ho,ho,fun _ hU => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU,
        fun _ => (map_one _).trans (map_one p).symm,(map_one _).trans (map_one p).symm⟩
    · have e : p = p.comp (PolyExhaustion.pull id (differentiableAt_id) (rfl : id z = z)
          (Eventually.of_forall fun _ => differentiableAt_id)) := by
        ext1 u
        obtain ⟨f,hf,ef⟩ := u.property
        apply congrArg p
        exact Subtype.ext (by change u.val = u.val.compTendsto id tendsto_id; rw [← ef]; rfl)
      exact convergePull hx p P inf_le_left id rfl (Eventually.of_forall fun _ => differentiableAt_id) e h differentiableOn_id sub
        (ck.image continuous_id) (by rw [Set.image_id];exact fun w hw => (inc hw).1)
        (a := fun n => (a n).1 i) (b := b.1 i) ((tendsto_pi_nhds.mp hb.fst_nhds) i)
    · exact convergePull hx p Q inf_le_right g hg dg eq h (dk.mono sub) sub
        (ck.image_of_continuousOn dk.continuousOn)
        (by rintro _ ⟨w,hw,rfl⟩; exact (inc hw).2.2)
        (a := fun n => (a n).2 i) (b := b.2 i) ((tendsto_pi_nhds.mp hb.snd_nhds) i)
  have H := sumLimit hx p (row P Q s t) (fun n => scalar P Q (a n)) (scalar P Q b)
    (fun n => (equation P Q s t (a n)).trans (sub_eq_zero.mpr (ha n))) C
  rw [equation,map_sub] at H
  exact sub_eq_zero.mp H

lemma input (coh : coherent F) : Input A F :=
  ⟨enough coh,displacements,fun p => by have := coeffComplete p.D; infer_instance,closedMatch⟩
end Tower

open Godement PolyhedronLift
/-- Apply the two conclusions of dense inverse limits to the same open cover. -/
lemma onExhaustion (density : Expected.density)
    (stein : IsStein A) (s : ℕ → PolyhedralStage A) (cov : (⋃ j, (s j).W) = Set.univ)
    (step : ∀ j, (s j).Extends (s (j+1))) (coh : coherent F) :
    ((∀ j, Acyclic (inverseImage (s j).W (underlying F))) → Acyclic (underlying F)) ∧
    ∀ j, letI := canonical A F (stageOpen (s j))
         DenseRange
           (restrict F (le_top : stageOpen (s j) ≤ ⊤)) := by
  let U := fun j => stageOpen (s j)
  let k : ∀ j, U j ≤ U (j+1) := fun j _ hx => (step j).1 (subset_closure hx)
  let : SecondCountableTopology X := stein.1
  have H := Tower.input (A := A) coh
  have hd := density A stein s cov step F coh
  have sur := Tower.difference (Tower.frames H false) H.cover U k hd
    (fun S n a => Tower.affine H S (k n) a)
  have dense := Tower.projection (Tower.frames H true) H.cover U k hd
    (fun S n => Tower.homogeneous H S (k n)) (fun p => Tower.decodeCont p (H.move p))
  refine ⟨fun ac => acyclicOpen (underlying F) U k cov ac sur,fun j => ?_⟩
  let := canonical A F (stageOpen (s j))
  refine Dense.mono ?_ (dense j)
  rintro _ ⟨b,rfl⟩
  obtain ⟨t,ht⟩ := glueOpen (underlying F) U k cov b.val b.property
  exact ⟨t,ht j⟩

theorem globalDensity_conditional (density : Expected.density)
    : Expected.globalDensity := by
  intro X A stein s cov step F coh j
  exact (onExhaustion density stein s cov step coh).2 j

theorem cartanB_conditional (density : Expected.density)
    : Expected.cartanB := by
  intro X A stein F coh
  obtain ⟨s,cov,step⟩ := PolyExhaustion.polyExhaustion A stein
  exact (onExhaustion density stein s cov step coh).1 (fun j => stageAcyclic (s j) coh)

end FourVolumes.AN05.CartanB

theorem _root_.«FourVolumes».«AN05».«cartanB» : _root_.«FourVolumes».«AN05».«Expected».«cartanB» :=
  @_root_.«FourVolumes».«AN05».«CartanB».«cartanB_conditional» (@_root_.«FourVolumes».«AN05».«density»)
theorem _root_.«FourVolumes».«AN05».«globalDensity» : _root_.«FourVolumes».«AN05».«Expected».«globalDensity» :=
  @_root_.«FourVolumes».«AN05».«CartanB».«globalDensity_conditional» (@_root_.«FourVolumes».«AN05».«density»)
