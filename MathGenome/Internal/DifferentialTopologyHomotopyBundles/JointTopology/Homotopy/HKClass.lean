import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HKClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
noncomputable section
universe u
open P202.Cellular P202Specs.Topology P202.Topology P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass P202Specs.UniversalCoefficientsCohomology
open scoped unitInterval
open Function
namespace JointTopology.Homotopy.HKClass
open HCG (forgetK)
open Spec HCG.Spec HReplacements.Spec HPi.Spec HRel.Spec C1_2.Spec C1_4.Spec
open HDiskClass.Spec HUniversal.Spec C3_6.Spec HTrunc.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E B X Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {e : E} {b : B}
  {A : Type u} [AddCommGroup A] {n : ℕ}

private def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

private lemma clip_val (r : I) : clip (r : ℝ) = r :=
  Set.projIcc_of_mem zero_le_one r.property

/-- The reverse path and the track meet at the attaching end of the cylinder. -/
lemma traverse [Generated E] [Generated B] (q : basedMap e b) :
    ∃ D : C(F q × I,reducedCylinder q), (∀ a, traversal q a (fun t => D (a,t))) ∧
      (∀ t, D (o q,t) = reducedIn q e) ∧ (∀ a, D (a,0) = reducedIn q e) ∧
      ∀ a, D (a,1) = reducedIn q (source q a) := by
  let d : F q × I → ℝ := fun p => 2 * p.2
  have hd : Continuous d := by unfold d; fun_prop
  have hc : Continuous clip := continuous_projIcc
  let L : F q × I → reducedCylinder q := fun p =>
    reducedTarget q (arc q p.1 (clip (1 - d p)))
  let W : F q × I → reducedCylinder q := fun p =>
    track q (source q p.1) (clip (2 - d p))
  have hl : Continuous L := (HReplacements.continuous_reducedTarget q).comp
    (continuous_eval.comp (((HFiberWeak.omega q.val b).continuous.comp continuous_fst).prodMk
      (hc.comp (continuous_const.sub hd))))
  have hw : Continuous W := (HReplacements.continuous_reduceCylinder q).comp
    ((HReplacements.continuous_cylinderPoint q.val).comp ((HCGMaps.product E I).comp
      (((HFiberWeak.src q.val b).continuous.comp continuous_fst).prodMk
        (hc.comp (continuous_const.sub hd)))))
  have seam (p) (hp : d p = 1) : L p = W p := by
    unfold L W track
    rw [hp, sub_self, show (2:ℝ)-1 = 1 by norm_num,
      show clip 0 = 0 from clip_val 0, show clip 1 = 1 from clip_val 1]
    refine Eq.trans ?_ (congrArg (reduceCylinder q) (HReplacements.cylinder_attach q.val (source q p.1))).symm
    exact congrArg (reducedTarget q) (forgetK (forgetK p.1).val).property
  let D : C(F q × I,reducedCylinder q) := ⟨fun p => if d p ≤ 1 then L p else W p,
    continuous_if_le hd continuous_const hl.continuousOn hw.continuousOn seam⟩
  have rule (a) : traversal q a (fun t => D (a,t)) := by
    constructor
    · intro t s hs
      change (s:ℝ) = 1 - d (a,t) at hs
      change (if d (a,t) ≤ 1 then L (a,t) else W (a,t)) = _
      rw [ite_eq_left (by linarith [s.property.1])]
      unfold L
      rw [← hs,clip_val]
    · intro t s hs
      change (s:ℝ) = 2 - d (a,t) at hs
      change (if d (a,t) ≤ 1 then L (a,t) else W (a,t)) = _
      have eq : W (a,t) = track q (source q a) s := by unfold W; rw [← hs,clip_val]
      split
      · exact (seam _ (by linarith [s.property.2])).trans eq
      · exact eq
  refine ⟨D, rule, ?_, ?_, fun a => (rule a).2 1 0 (by norm_num)⟩
  · intro t
    change (if d (o q,t) ≤ 1 then L (o q,t) else W (o q,t)) = _
    apply Eq.trans _ (HReplacements.reduced_track q 0).symm
    split
    · exact congrArg (reducedTarget q) q.property
    · exact HReplacements.reduced_track q _
  · intro a
    exact ((rule a).1 0 1 (by norm_num)).trans
      ((congrArg (reducedTarget q) (forgetK a).property).trans
        (HReplacements.reduced_track q 0).symm)

lemma preRel {f g : C(X,Y)} {U : Set X} (h : f.HomotopicRel g U)
    (j : C(E,X)) {V : Set E} (s : Set.MapsTo j V U) :
    (f.comp j).HomotopicRel (g.comp j) V := by
  obtain ⟨H⟩ := h
  exact ⟨⟨H.toHomotopy.compContinuousMap j,fun t z hz => H.prop t (j z) (s hz)⟩⟩

lemma represent [CWStructure B] (q : basedMap e b) (hb : b ∈ skeleton B 0)
    [CWStructure (reducedCylinder q)] (S : Subcomplex (reducedCylinder q)) (x : S)
    (hx : x.val = reducedIn q e) {y : Y} (a : cohom A n y) (ha : represents a)
    (c : Coh A n S.carrier) : represented q S x a c := by
  obtain ⟨sur,uniq⟩ := ha.2 _ S x
  obtain ⟨v,hv⟩ := sur c
  let p : C(reducedCylinder q,HCWQuotient.Collapse S.carrier) :=
    ⟨_,continuous_quot_mk⟩
  let j : C(B,reducedCylinder q) := ⟨_,HReplacements.continuous_reducedTarget q⟩
  have hj : j b = x.val := (HReplacements.reduced_track q 0).symm.trans hx.symm
  let w := v.map.comp p
  let k : PointedMap B Y b y := ⟨w.comp j,(congrArg w hj).trans v.point⟩
  have hp : Set.MapsTo p S.carrier {p x.val} :=
    fun z hz => Quotient.sound (show (HCWQuotient.rel S.carrier).r z x.val from
      .inr ⟨hz,x.property⟩)
  refine ⟨v,w,k,pull k a,hv,fun _ => rfl,fun z hz =>
    (congrArg v.map (show p z = p x.val from hp hz)).trans v.point,fun _ => rfl,rfl,?_⟩
  intro v' hv' w' k' hw' hk'
  have hw : w.HomotopicRel w' S.carrier := by
    rw [show w' = v'.map.comp p from ContinuousMap.ext hw']
    exact preRel ((uniq v v').mp (hv.trans hv'.symm)) p hp
  have hk : k.map.HomotopicRel k'.map {b} := by
    rw [show k'.map = w'.comp j from ContinuousMap.ext hk']
    apply preRel hw
    rintro z (rfl : z = b)
    rw [hj]
    exact x.property
  exact ⟨hw,hk,((ha.1 B b hb).1.2 k' k).mpr hk.symm⟩

/-- Lift the parameter cube to the universe of the Hurewicz lifting property. -/
lemma serre {p : C(E,B)} [Generated E] [Generated B]
    (h : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) : C1_5.Spec.IsSerreFibration p := by
  intro m H f eq
  let D := ULift.{u} (UnitCube m)
  let d : C(kProd D I,kProd (UnitCube m) I) :=
    ⟨fun z => forgetK.symm ((forgetK z).1.down,(forgetK z).2),
      (HCGMaps.product _ I).comp ((continuous_uliftDown.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  let a : C(D,UnitCube m) := ⟨ULift.down,continuous_uliftDown⟩
  obtain ⟨L,h0,h1⟩ := h D (H.comp d) (f.comp a) (fun z => eq z.down)
  let i : C(kProd (UnitCube m) I,kProd D I) :=
    ⟨fun z => forgetK.symm (ULift.up (forgetK z).1,(forgetK z).2),
      (HCGMaps.product D I).comp ((continuous_uliftUp.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  exact ⟨L.comp i,fun z => h0 (ULift.up z),fun z => h1 (ULift.up z)⟩

/-- The neighboring groups of the base vanish. Hence projection from the homotopy fiber induces an isomorphism. -/
lemma fiberBij [Generated E] [Generated B] (q : C(E,B)) (e : E) (i : ℕ)
    (lo : Subsingleton (positivePi i B (q e)))
    (hi : Subsingleton (positivePi (i+1) B (q e))) :
    let Q : basedMap e (q e) := ⟨q,rfl⟩
    Bijective (higherInduced i (PointedMap.mk (HFiberWeak.src q (q e))
      (show HFiberWeak.src q (q e) (o Q) = e from rfl))) := by
  obtain ⟨gen,hp,hf⟩ := HPathFib.endpoint q
  let p : C(mappingPath q,B) := ⟨_,hp⟩
  let a := constantPath q e
  obtain ⟨L,_,_,_,_,hm,hk,hs,_⟩ := C1_8.sequence p (serre hf) a
  have bij : Bijective (higherInduced i (incl (C1_8.Spec.pt p a))) := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro y hy
      obtain ⟨z,rfl⟩ := (hk i y).mpr hy
      let δ := MonoidHom.mk' (C1_8.Spec.delta p a L i) (hm i)
      change δ z = 1
      rw [hi.elim z 1,map_one]
    · intro y
      exact (hs i y).mpr (lo.elim _ _)
  obtain ⟨hc,hr,_,D,h0,h1,_⟩ := HPathFib.shrink q
  let r : C(mappingPath q,E) := ⟨_,hr⟩
  have weak : weakEquivalence r := by
    apply HWeakLaws.ofHomotopyInverse
    refine ⟨⟨_,hc⟩,?_,.refl _⟩
    exact ⟨{ toFun := fun z => D (forgetK.symm (z.2,z.1))
             continuous_toFun := D.continuous.comp ((HCGMaps.product _ I).comp continuous_swap)
             map_zero_left := h0
             map_one_left := h1 }⟩
  obtain ⟨hc',wk⟩ := HCGMaps.weak (C1_8.Spec.F p a)
  let j : PointedMap _ _ (o (e := e) (b := q e) ⟨q,rfl⟩) (C1_8.Spec.pt p a) :=
    ⟨⟨forgetK,hc'⟩,rfl⟩
  let k : PointedMap _ _ a e := ⟨r,rfl⟩
  change Bijective (higherInduced i (k.comp ((incl (C1_8.Spec.pt p a)).comp j)))
  rw [higherInduced_comp,higherInduced_comp,MonoidHom.coe_comp,MonoidHom.coe_comp]
  exact (weak.2 i a).comp (bij.comp (wk.2 i _))

lemma bond {x : X} [CWStructure X] (U : Stage x 0 (n+2)) (V : Stage x 0 (n+1))
    (q : C(U.space,V.space)) (eq : q.comp U.i = V.i) (i : ℕ) (hi : i+1 ≤ n+1) :
    Bijective (higherInduced i (⟨q,rfl⟩ : PointedMap _ _ (U.i x) (q (U.i x)))) := by
  have aux (j : C(X,V.space)) (hj : j = V.i) :
      Bijective (higherInduced i (⟨j,rfl⟩ : PointedMap _ _ x (j x))) := by
    subst j; exact V.low i hi
  have hk := aux _ eq
  change Bijective (higherInduced i ((⟨q,rfl⟩ : PointedMap _ _ (U.i x) (q (U.i x))).comp
    (⟨U.i,rfl⟩ : PointedMap _ _ x (U.i x)))) at hk
  rw [higherInduced_comp,MonoidHom.coe_comp] at hk
  exact ((U.low i (by omega)).of_comp_iff _).mp hk

lemma compareEnds [Generated E] [Generated B] [PathConnectedSpace B]
    (q : basedMap e b) (S : Set (reducedCylinder q)) (x : S)
    (j : PointedMap E S e x) (hj : ∀ a, (j.map a).val = reducedIn q a)
    (wj : weakEquivalence j.map) :
    PathConnectedSpace (reducedCylinder q) ∧
    (∀ i, Subsingleton (positivePi i B b) → Subsingleton (positivePi i _ x.val)) ∧
    ∀ i, Bijective (higherInduced i (⟨q.val,q.property⟩ : PointedMap E B e b)) →
      Bijective (higherInduced i (incl x)) := by
  obtain ⟨gen,_,_,_,ht,hp,_,D,h0,h1,_⟩ := HCylinder.reduced q
  let p : C(reducedCylinder q,B) := ⟨_,hp⟩
  have wk : weakEquivalence p := by
    apply HWeakLaws.ofHomotopyInverse
    refine ⟨⟨_,ht⟩,ContinuousMap.Homotopic.symm ?_,.refl _⟩
    exact ⟨{ toFun := fun z => D (forgetK.symm (z.2,z.1))
             continuous_toFun := D.continuous.comp ((HCGMaps.product _ I).comp continuous_swap)
             map_zero_left := h0
             map_one_left := h1 }⟩
  have hx : p x = b := by
    rw [← j.point,hj]; exact q.property
  let k : PointedMap _ _ x.val b := ⟨p,hx⟩
  have bk (i) : Bijective (higherInduced i k) := by
    have aux {a : B} (ha : p x = a) : Bijective (higherInduced i (⟨p,ha⟩ : PointedMap _ _ x.val a)) := by
      subst a; exact wk.2 i x.val
    exact aux hx
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk x.val⟩,wk.1.injective.subsingleton⟩,
    fun i h => (bk i).injective.subsingleton,?_⟩
  intro i h
  have bj : Bijective (higherInduced i j) := by
    have aux {a : S} (ha : j.map e = a) :
        Bijective (higherInduced i (⟨j.map,ha⟩ : PointedMap _ _ e a)) := by
      subst a
      exact wj.2 i e
    exact aux j.point
  have eq : (⟨q.val,q.property⟩ : PointedMap E B e b) = k.comp ((incl x).comp j) := by
    congr 1
    exact ContinuousMap.ext fun a => (congrArg p (hj a)).symm
  rw [eq,higherInduced_comp,higherInduced_comp,MonoidHom.coe_comp,MonoidHom.coe_comp] at h
  exact (bj.of_comp_iff _).mp (h.of_comp_left (bk i).injective)

/-- Use exactness at the chosen basepoint and transport along paths in the subspace. -/
lemma pairLow {S : Set X} (x : S) [PathConnectedSpace S] [PathConnectedSpace X]
    (sur : ∀ i, i+1 ≤ n → Surjective (higherInduced i (incl x)))
    (inj : ∀ i, i+2 ≤ n → Injective (higherInduced i (incl x))) :
    relativeConnected n S := by
  refine ⟨fun z => ⟨x,PathConnectedSpace.joined _ _⟩,?_⟩
  intro i hi a
  obtain ⟨p⟩ := PathConnectedSpace.joined a x
  obtain ⟨D,_,_⟩ := (C1_3.existence.2 _ S a x p i).1
  have eq (r : relativePi i S x) : r = constantClass i S x := by
    have inr : r ∈ Set.range (C1_2.inc i S x) := by
      cases i with
      | zero =>
        apply (HPairLow.exact_relative _ C1_2.incFormula r).mpr
        exact Subsingleton.elim _ _
      | succ i =>
        apply ((C1_4.exactGroups X S x i).2.2 _ C1_2.incFormula r).mpr
        apply inj i hi
        rw [map_one]
        exact (C1_4.atSubspace _).mp ⟨r,rfl⟩
    obtain ⟨z,rfl⟩ := inr
    exact ((C1_4.exactGroups X S x i).2.1 _ C1_2.incFormula z).mp (sur i hi z)
  exact ⟨fun r s => D.injective ((eq _).trans (eq _).symm)⟩

lemma boundaryIso {S : Set X} (x : S) (i : ℕ)
    (lo : Subsingleton (positivePi i X x.val))
    (hi : Subsingleton (positivePi (i+1) X x.val)) :
    ∃ G : Group (relativePi (i+1) S x), letI := G
      laws G ∧ ∃ D : relativePi (i+1) S x ≃* positivePi i S x, ∀ a, D a = boundary i a := by
  obtain ⟨G,hl,_,_,_,_,_,_,_,hm⟩ := C1_2.groups X S x i
  let := G
  let j := MonoidHom.mk' (boundary (x := x) i) hm
  have hj : Bijective j := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro a ha
      obtain ⟨t,ht⟩ := (C1_2.inclusion X S x).2 i G hl
      obtain ⟨z,rfl⟩ := ((C1_4.exactGroups X S x i).2.2 _ ht a).mpr ha
      rw [hi.elim z 1,map_one]
    · intro z
      exact (C1_4.atSubspace z).mpr (lo.elim _ _)
  exact ⟨G,hl,MulEquiv.ofBijective j hj,fun _ => rfl⟩

lemma relEvaluation (A : Type u) [AddCommGroup A] (S : Set X) (r : ℕ)
    (hv : Subsingleton ((R r).obj (boundaryPair X S))) :
    Bijective (evaluation ℤ A (ordinary ℤ ℤ (boundaryPair X S)) ((r+1 : ℕ) : ℤ)) := by
  let C := ordinary ℤ ℤ (boundaryPair X S)
  have : Subsingleton (C.homology (r : ℤ)) := hv
  have : Module.Free ℤ (C.homology (r : ℤ)) := Module.Free.of_subsingleton ℤ _
  have small : Subsingleton (actualExt ℤ A C r) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ _ A Module.Projective.of_free
      (AlgebraicExt.resolutionFamily ℤ (C.homology r)).val
      (AlgebraicExt.resolutionFamily ℤ (C.homology r)).property 0
  obtain ⟨_,s⟩ := (P202.UniversalCoefficientsCohomology.singular_uct ℤ A).2 (boundaryPair X S)
  obtain ⟨α,_,_,he,hs,_⟩ := s r
  refine ⟨fun a b h => ?_,hs⟩
  obtain ⟨z,hz⟩ := (he (a-b)).mp (by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp (hz.symm.trans ((congrArg α (small.elim z 0)).trans (map_zero α)))

/-- Changing the disk generator scales the relative Hurewicz map by a single integer in each degree. -/
lemma scaled {z z' : ∀ j, Volume.{u} (j+1)} {g g' : Family.{u}}
    (hz : ∀ j, ∃ e : Volume.{u} (j+1) ≃ₗ[ℤ] ℤ, e (z j) = 1)
    (hg : formula z g) (hg' : formula z' g') (S : Set X) (x : S) (i : ℕ) :
    ∃ t : ℤ, ∀ a, g' i X S x a = t • g i X S x a := by
  obtain ⟨e,he⟩ := hz i
  refine ⟨e (z' i),?_⟩
  intro a
  obtain ⟨r,rfl⟩ := Quotient.exists_rep a
  change g' i X S x (cls r) = _ • g i X S x (cls r)
  have eq : e (z' i) • z i = z' i := by
    apply e.injective
    rw [map_zsmul,he,zsmul_eq_mul,mul_one,Int.cast_id]
  rw [hg',hg,← map_zsmul,eq]

/-- Compare the two generator choices in both directions to preserve bijectivity and additivity. -/
lemma transport {z z' : ∀ j, Volume.{u} (j+1)} {g g' : Family.{u}}
    (hz : ∀ j, ∃ e : Volume.{u} (j+1) ≃ₗ[ℤ] ℤ, e (z j) = 1)
    (hz' : ∀ j, ∃ e : Volume.{u} (j+1) ≃ₗ[ℤ] ℤ, e (z' j) = 1)
    (hg : formula z g) (hg' : formula z' g') (add : additive g) (S : Set X) (x : S)
    (i : ℕ) (G : Group (relativePi (i+1) S x)) (hl : laws G)
    (bij : Bijective (g i X S x)) : letI := G
    Bijective (g' i X S x) ∧ ∀ a b, g' i X S x (a*b) = g' i X S x a + g' i X S x b := by
  obtain ⟨t,ht⟩ := scaled hz hg hg' S x i
  obtain ⟨s,hs⟩ := scaled hz' hg' hg S x i
  let := G
  refine ⟨⟨fun a b h => bij.injective ((hs a).trans ((congrArg (s • ·) h).trans
    (hs b).symm)),?_⟩,fun a b => ?_⟩
  · intro y
    obtain ⟨a,rfl⟩ := bij.surjective y
    obtain ⟨b,hb⟩ := bij.surjective (s • g i X S x a)
    refine ⟨b,?_⟩
    rw [ht,hb,smul_comm,← ht,← hs]
  · rw [ht,ht,ht,add i X S x G hl,zsmul_add]

/-- Evaluate on the inverse Hurewicz correspondence followed by the chosen label. -/
lemma chooseClass {S : Set X} (x : S) (g : Family.{u}) (i : ℕ)
    (G : Group (relativePi (i+1) S x)) (l : letI := G; relativePi (i+1) S x ≃* Multiplicative A)
    (bij : Bijective (g i X S x))
    (add : letI := G; ∀ a b, g i X S x (a*b) = g i X S x a + g i X S x b)
    (hv : Subsingleton ((R (i+1)).obj (boundaryPair X S))) :
    ∃! c, identityClass S x g G l c := by
  let := G
  let H := (R (i+2)).obj (boundaryPair X S)
  let e := Equiv.ofBijective _ bij
  let f : H → A := fun z => (l (e.symm z)).toAdd
  have hf (a) : f (g i X S x a) = (l a).toAdd :=
    congrArg (fun v => (l v).toAdd) (e.symm_apply_apply a)
  have ha (a b) : f (a+b) = f a + f b := by
    obtain ⟨a,rfl⟩ := bij.surjective a
    obtain ⟨b,rfl⟩ := bij.surjective b
    rw [← add,hf,hf,hf,map_mul]
    rfl
  let t : H →ₗ[ℤ] A :=
    { toFun := f, map_add' := ha, map_smul' := fun m a =>
      (congrArg f (int_smul_eq_zsmul _ m a)).trans (map_zsmul (AddMonoidHom.mk' f ha) m a) }
  have ev := relEvaluation A S (i+1) hv
  obtain ⟨c,hc⟩ := ev.surjective t
  refine ⟨c,fun a => ?_,fun c' h => ev.injective ?_⟩
  · rw [hc]; exact hf a
  · rw [hc]
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := bij.surjective y
    exact (h a).trans (hf a).symm

/-- Reading the top face recovers the source coordinate of every path. -/
lemma readTraversal [Generated E] [Generated B] (q : basedMap e b)
    (S : Set (reducedCylinder q)) (x : S) (j : PointedMap E S e x)
    (hj : ∀ a, (j.map a).val = reducedIn q a) (i : ℕ)
    (f : CubeMap (i+1) (o q)) :
    ∃ r : relativeCube (i+1) S x,
      (∀ z, traversal q (f.val z) (fun t => r.val (z,t))) ∧
      boundary i (cls r) = higherInduced i j (higherInduced i
        (⟨HFiberWeak.src q.val b,rfl⟩ : PointedMap _ _ (o q) e) (cubeClass f)) := by
  obtain ⟨D,hr,ho,h0,h1⟩ := traverse q
  have hx : reducedIn q e = x.val := (hj e).symm.trans (congrArg Subtype.val j.point)
  let r : relativeCube (i+1) S x :=
    ⟨⟨fun p => D (f.val p.1,p.2), D.continuous.comp
      ((f.val.continuous.comp continuous_fst).prodMk continuous_snd)⟩,by
      constructor
      · rintro ⟨z,t⟩ (hz|ht)
        · change D (f.val z,t) = x.val
          exact (congrArg (fun a => D (a,t)) (GenLoop.boundary f z hz)).trans ((ho t).trans hx)
        · change t = 0 at ht
          exact (congrArg (fun u => D (f.val z,u)) ht).trans ((h0 _).trans hx)
      · rintro ⟨z,t⟩ (ht : t = 1)
        subst t
        change D (f.val z,1) ∈ S
        rw [h1,← hj]
        exact Subtype.property _⟩
  refine ⟨r,fun z => hr _,?_⟩
  change cubeClass (topFace r) = cubeClass (cubeMap j (cubeMap
    (⟨HFiberWeak.src q.val b,rfl⟩ : PointedMap _ _ (o q) e) f))
  apply congrArg cubeClass
  apply Subtype.ext
  exact ContinuousMap.ext fun z => Subtype.ext ((h1 _).trans (hj _).symm)

lemma endHomeo {i : E → X} (hi : Topology.IsEmbedding i) (S : Set X)
    (hs : S = Set.range i) : ∃ j : E ≃ₜ S, ∀ z, (j z).val = i z := by
  subst S
  exact ⟨hi.toHomeomorph,fun _ => rfl⟩

/-- Construct the class for any cellular stage with the required low and high homotopy groups. -/
lemma build (repr : C3_6.Spec.representability.{u})
    [CWStructure E] [CWStructure B] [PathConnectedSpace E] [PathConnectedSpace B]
    (q : C(E,B)) (e : E) (he : e ∈ skeleton E 0) (hb : q e ∈ skeleton B 0)
    (hc : Cellular q) (simple : Subsingleton (positivePi 0 E e))
    (low : ∀ i, i+1 ≤ n+1 → Bijective (higherInduced i
      (⟨q,rfl⟩ : PointedMap _ _ e (q e)))) (high : Truncated (q e) (n+1)) :
    let Q : basedMap e (q e) := ⟨q,rfl⟩
    ∀ l : positivePi (n+1) (F Q) (o Q) ≃* Multiplicative A, construction Q n l := by
  intro Q l
  let := C1_6.cwGenerated E
  let := C1_6.cwGenerated B
  obtain ⟨cw,hi,ht⟩ := HCWCylinder.reduced Q hc he
  obtain ⟨hcIn,emb,S,hs,charts⟩ := hi
  obtain ⟨J,hj⟩ := endHomeo emb.isEmbedding S.carrier hs
  let x : S := J e
  let j : PointedMap E S e x := ⟨⟨J,J.continuous⟩,rfl⟩
  have wj : weakEquivalence j.map := homeomorph_weakHomotopyEquivalence J
  let := J.pathConnectedSpace
  obtain ⟨paths,small,both⟩ := compareEnds Q S.carrier x j hj wj
  have lo := high (n+1) (by omega)
  have up := high (n+2) (by omega)
  have conn : relativeConnected (n+2) S.carrier := by
    apply pairLow x
    · intro i h
      by_cases lt : i+1 ≤ n+1
      · exact (both i (low i lt)).surjective
      · have := small i (high i (by omega))
        exact surjective_to_subsingleton _
    · intro i h
      exact (both i (low i (by omega))).injective
  obtain ⟨G,lawsG,D,hD⟩ := boundaryIso x (n+1) (small _ lo) (small _ up)
  let := G
  let r : PointedMap _ _ (o Q) e := ⟨HFiberWeak.src q (q e),rfl⟩
  let dr := MulEquiv.ofBijective (higherInduced (n+1) r) (fiberBij q e (n+1) lo up)
  let dj := MulEquiv.ofBijective (higherInduced (n+1) j) (wj.2 (n+1) e)
  let d := (dr.trans dj).trans D.symm
  have db : Bijective (boundary (x := x) (n+1)) := (funext hD) ▸ D.bijective
  refine ⟨cw,S,x,⟨hcIn,emb,S,hs,charts⟩,ht,hs,hj e,conn,G,lawsG,db,d,?_,?_⟩
  · intro f
    obtain ⟨a,h,ha⟩ := readTraversal Q S.carrier x j hj (n+1) f
    refine ⟨a,h,D.injective ?_⟩
    exact (D.apply_symm_apply _).trans ((hD (cls a)).trans ha).symm
  · have sc (y : S) : Subsingleton (positivePi 0 S y) := by
      obtain ⟨T,_,_⟩ := (C1_3.existence.1 S x y (PathConnectedSpace.somePath x y) 0).1
      have : Subsingleton (positivePi 0 S x) := (wj.2 0 e).surjective.subsingleton
      exact T.surjective.subsingleton
    let := C1_6.cwGenerated (reducedCylinder Q)
    obtain ⟨v,g₀,_,hv,hg₀,_,add,_,_,_,rel,_⟩ := C2_8.hurewicz.{u}
    obtain ⟨bij,van⟩ := rel (n+1) _ S.carrier x PathConnectedSpace.joined sc conn
    have zero := van (n+2) (by omega)
    obtain ⟨h,hn,models⟩ := repr
    obtain ⟨z,g,f,hz,hg,sp,_,agree⟩ := hn.2.2
    obtain ⟨bg,ag⟩ := transport hv hz hg₀ hg add S.carrier x (n+1) G lawsG bij
    obtain ⟨c,hc,uniq⟩ := chooseClass x g (n+1) G (d.symm.trans l) bg ag zero
    obtain ⟨Y,t,W,M,_⟩ := C3_5.existence.1 A (n+2)
    obtain ⟨_,⟨a,ha,_,hp⟩,_⟩ := models A (n+2) Y M
    exact ⟨h,z,g,f,hn,hg,sp,agree,bg,zero,c,hc,uniq,Y,t,W,M,a,ha,hp,
      represent Q hb S x (hj e) a hp c⟩

theorem kClass_conditional (post : C3_11.Spec.postnikov.{u})
    (repr : C3_6.Spec.representability.{u}) : Spec.kClass.{u} := by
  intro X _ _ _ x hx simple
  obtain ⟨P,q,h⟩ := post X x hx
  refine ⟨P,q,h,?_⟩
  intro n
  let U := P (n+2)
  let V := P (n+1)
  have eq := (h (n+1)).2.1
  have eqx : q (n+1) (U.i x) = V.i x := DFunLike.congr_fun eq x
  have s : Subsingleton (positivePi 0 U.space (U.i x)) :=
    (U.low 0 (by omega)).surjective.subsingleton
  exact build (A := additivePi (n+1) X x) repr (q (n+1)) (U.i x) U.vertex
    (eqx.symm ▸ V.vertex) (h (n+1)).1 s (bond U V _ eq) (eqx.symm ▸ V.high)

theorem kClass : Spec.kClass.{u} :=
  kClass_conditional.{u} C3_11.postnikov.{u} C3_6.representability.{u}

end JointTopology.Homotopy.HKClass
