import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
namespace JointTopology.ThomClass
open ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec
universe u v w z

theorem zero : zeroType.{w} := by
  intro X _ V hr
  have he : (punctured V).subspace = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    have : Subsingleton V.F := (Module.finrank_eq_zero_iff_of_free ℝ V.F).mp hr
    exact hp ((VectorBundle.continuousLinearEquivAt ℝ V.F V.E p.1).injective
      (Subsingleton.elim _ _))
  refine ⟨he, ?_⟩
  let P := punctured V
  let L := constLine ℤ P.space
  let a : RelativeCochain P L 0 := ⟨fun _ => (1 : ℤ), by
    intro s hs
    have h := hs (Top03Specs.LocalSingular.initial _)
    rw [show P.subspace = ∅ from he] at h
    exact h.elim⟩
  have ha : a ∈ cycles ℤ P L 0 := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext s
    change coboundary L 0 a.val s = 0
    rw [Compare.coboundary_eval, Fin.sum_univ_two]
    change (1 : ℤ) • (1 : ℤ) + (-1 : ℤ) • (1 : ℤ) = 0
    norm_num
  let b : cycles ℤ P L 0 := ⟨a,ha⟩
  refine ⟨Submodule.Quotient.mk b, ⟨b,rfl,fun _ => rfl⟩, ?_⟩
  rintro _ ⟨c,rfl,hc⟩
  exact congrArg Submodule.Quotient.mk (show c = b from Subtype.ext (Subtype.ext (funext hc)))

section Descent
open BCoverGrid CoverComparison
variable {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z} [LinearOrder ι]
  (L : System.{u,v} R P.space) (U : OpenCover P.space ι)

def Vanishes (r : ℕ) : Prop :=
  (∀ p, Function.Injective (vertical L U p 0)) ∧
  ∀ p q, q+1 < r → Function.Exact (vertical L U p q) (vertical L U p (q+1))

lemma comm (p q) (a : C L U p q) :
    vertical L U (p+1) q (horizontal L U p q a) =
    horizontal L U p (q+1) (vertical L U p q a) :=
  DFunLike.congr_fun (commute L U p q) a

lemma row (p q) : Function.Exact (horizontal L U p q) (horizontal L U (p+1) q) := by
  have h := (Bundles.Cover.exactRows L U q).2.2 p
  have hd (i : ℕ) : ((grid L U).d i (i+1)).f q = ModuleCat.ofHom (horizontal L U i q) := by simp [grid,columnMap]
  rw [hd,hd] at h
  exact h

/-- Make a primitive horizontally closed without changing its vertical derivative.
At each step the horizontal defect is closed one degree lower than the previous one. -/
lemma closePrimitive {r : ℕ} (hv : Vanishes L U r) (q : ℕ) (hq : q < r)
    (p : ℕ) (b : C L U p q)
    (hb : horizontal L U p (q+1) (vertical L U p q b) = 0) :
    ∃ c : C L U p q, horizontal L U p q c = 0 ∧
      vertical L U p q c = vertical L U p q b := by
  induction q generalizing p with
  | zero =>
    refine ⟨b, hv.1 (p+1) ?_, rfl⟩
    rw [comm,hb,map_zero]
  | succ q ih =>
    obtain ⟨d,hd⟩ := (hv.2 (p+1) q hq _).mp ((comm L U p _ b).trans hb)
    obtain ⟨e,he,hed⟩ := ih (by omega) (p+1) d (by
      rw [hd]
      exact DFunLike.congr_fun (horizontalSquare L U p _) b)
    obtain ⟨f,hf⟩ := (row L U p q e).mp he
    refine ⟨b - vertical L U p q f, ?_, ?_⟩
    · rw [map_sub, ← comm, hf, hed, hd, sub_self]
    · have hs : vertical L U p (q+1) (vertical L U p q f) = 0 :=
        DFunLike.congr_fun (verticalSquare L U p q) f
      rw [map_sub, hs, sub_zero]

lemma glue (q) (a : C L U 0 q) (ha : horizontal L U 0 q a = 0) :
    ∃ b, augmentation L U q b = a := by
  have h := (Bundles.Cover.exactRows L U q).2.1
  obtain ⟨b,hb⟩ := (h a).mp ha
  exact ⟨b.down,hb⟩

abbrev res (q) := (augmentation L U q).comp (restrictSmall L U q)

lemma res_d (q) (a : RelativeCochain P L q) :
    res L U (q+1) (relativeCoboundary P L q a) = vertical L U 0 q (res L U q a) := by
  rw [res, LinearMap.comp_apply, Bundles.Cover.restrict_d]
  have h := augment_comm L U q
  simp only [grid,column,smallComplex,CochainComplex.of_d] at h
  exact (ConcreteCategory.congr_hom h (ULift.up (restrictSmall L U q a))).symm

lemma res_zero (q) (a : RelativeCochain P L q) :
    res L U q a = 0 ↔ a ∈ LocalSmall.nullPart P U L q := by
  rw [← Bundles.Cover.restrict_null]
  refine ⟨fun h => ?_,fun h => by rw [res,LinearMap.comp_apply,h,map_zero]⟩
  exact congrArg ULift.down ((Bundles.Cover.exactRows L U q).1
    (show augment L U q (ULift.up (restrictSmall L U q a)) = augment L U q 0 by
      rw [map_zero]; exact h))


lemma res_h (q) (a : RelativeCochain P L q) :
    horizontal L U 0 q (res L U q a) = 0 := by
  have h := augment_zero L U q
  exact ConcreteCategory.congr_hom h (ULift.up (restrictSmall L U q a))

lemma liftClosed (q) (a : C L U 0 q) (ha : horizontal L U 0 q a = 0)
    (hc : vertical L U 0 q a = 0) :
    ∃ b : cycles R P L q, res L U q b.val = a := by
  obtain ⟨b,hb⟩ := glue L U q a ha
  obtain ⟨c,rfl⟩ := Bundles.Cover.restrict_surj L U q b
  obtain ⟨p,_,hp,_,hk,hd,_⟩ := (LocalSmall.comparison P U L).2.2
  change res L U q c = a at hb
  have h : relativeCoboundary P L q (p q c) = 0 := by
    rw [hd]
    apply hk
    rw [← res_zero L U, res_d, hb, hc]
  refine ⟨⟨p q c,LinearMap.mem_ker.mpr h⟩, ?_⟩
  have h' := (res_zero L U q _).mpr (hp q c)
  rw [map_sub, sub_eq_zero,hb] at h'
  exact h'.symm

lemma descend (q : ℕ) (hv : Vanishes L U (q+1))
    (a : C L U 0 (q+1)) (ha : vertical L U 0 (q+1) a = 0)
    (b : C L U 1 q) (hb : vertical L U 1 q b = horizontal L U 0 (q+1) a) :
    ∃ c : cycles R P L (q+1), ∃ d, a - res L U (q+1) c.val = vertical L U 0 q d := by
  obtain ⟨e,he,he'⟩ := closePrimitive L U hv q (Nat.lt_succ_self q) 1 b (by
    rw [hb]
    exact DFunLike.congr_fun (horizontalSquare L U 0 _) a)
  obtain ⟨d,hd⟩ := (row L U 0 q e).mp he
  obtain ⟨c,hc⟩ := liftClosed L U (q+1) (a - vertical L U 0 q d)
    (by rw [map_sub, ← comm, hd, he', hb, sub_self]) (by
      have hs : vertical L U 0 (q+1) (vertical L U 0 q d) = 0 :=
        DFunLike.congr_fun (verticalSquare L U 0 q) d
      rw [map_sub, ha, hs, sub_zero])
  exact ⟨c,d,by rw [hc, sub_sub_cancel]⟩

lemma detect (q : ℕ) (hv : Vanishes L U (q+1))
    (a : cycles R P L (q+1)) (b : C L U 0 q)
    (hb : vertical L U 0 q b = res L U (q+1) a.val) :
    a.val ∈ boundaries R P L (q+1) := by
  obtain ⟨e,he,he'⟩ := closePrimitive L U hv q (Nat.lt_succ_self q) 0 b
    (by rw [hb, res_h])
  obtain ⟨d,hd⟩ := glue L U q e he
  obtain ⟨c,rfl⟩ := Bundles.Cover.restrict_surj L U q d
  change res L U q c = e at hd
  obtain ⟨p,k,_,_,hk,hcomm,_,hsucc⟩ := (LocalSmall.comparison P U L).2.2
  have hp := hk (q+1) (a.val - relativeCoboundary P L q c) (by
    rw [← res_zero L U, map_sub,res_d,hd,he',hb,sub_self])
  rw [map_sub,sub_eq_zero,← hcomm] at hp
  have ht := hsucc q a.val
  rw [LinearMap.mem_ker.mp a.property,map_zero,add_zero,hp] at ht
  exact ⟨k q a.val + p q c,by rw [map_add,← ht,sub_add_cancel]⟩

def Matches (q : ℕ) (a : C L U 0 (q+1)) (x : localH R P L (q+1)) : Prop :=
  ∃ c : cycles R P L (q+1), Submodule.Quotient.mk c = x ∧
    ∃ d, a - res L U (q+1) c.val = vertical L U 0 q d

theorem uniqueDescent (q : ℕ) (hv : Vanishes L U (q+1))
    (a : C L U 0 (q+1)) (ha : vertical L U 0 (q+1) a = 0)
    (b : C L U 1 q) (hb : vertical L U 1 q b = horizontal L U 0 (q+1) a) :
    ∃! x, Matches L U q a x := by
  obtain ⟨c,d,hd⟩ := descend L U q hv a ha b hb
  refine ⟨Submodule.Quotient.mk c,⟨c,rfl,d,hd⟩,?_⟩
  rintro _ ⟨e,rfl,f,hf⟩
  apply (Submodule.Quotient.eq _).mpr
  apply detect L U q hv (e-c) (d-f)
  change _ = res L U _ (e.val - c.val)
  rw [map_sub, ← hd, ← hf, map_sub]; abel

open Geo0702.CoverComplex.Spec (Tuple intersection)

/-- A cochain equivalence with each intersection, in the direction from
ambient simplex coordinates to ordinary relative cochains on a model pair. -/
structure PatchModel (S : Set P.space) (Q : Pair.{w}) (M : System.{u,v} R Q.space) where
  equiv : ∀ n, relative L (patch P S) n ≃ₗ[R] RelativeCochain Q M n
  commutes : ∀ n c, equiv (n+1) (differential L (patch P S) n c) =
    relativeCoboundary Q M n (equiv n c)

def ExactPatch (r : ℕ) (S : Set P.space) : Prop :=
  (∀ c, differential L (patch P S) 0 c = 0 → c = 0) ∧
    ∀ q, q+1 < r → ∀ c, differential L (patch P S) (q+1) c = 0 →
      ∃ b, differential L (patch P S) q b = c

lemma exactOfModel (S : Set P.space) (Q : Pair.{w}) (M : System.{u,v} R Q.space)
    (e : PatchModel L S Q M) (r : ℕ) (hr : 0 < r)
    (hv : ∀ n, n < r → Subsingleton (localH R Q M n)) : ExactPatch L r S := by
  have exactAt (n : ℕ) (hn : n < r) (c) (hc : differential L (patch P S) n c = 0) :
      e.equiv n c ∈ boundaries R Q M n := by
    let b : cycles R Q M n := ⟨e.equiv n c,LinearMap.mem_ker.mpr (by
      rw [← e.commutes, hc, map_zero])⟩
    have := hv n hn
    have h : (Submodule.Quotient.mk b : localH R Q M n) = 0 := Subsingleton.elim _ _
    have h0 := (Submodule.Quotient.mk_eq_zero _).mp h
    exact h0
  constructor
  · intro c hc
    exact (map_eq_zero_iff _ (e.equiv 0).injective).mp (show e.equiv 0 c = 0 from exactAt 0 hr c hc)
  · intro q hq c hc
    obtain ⟨d,hd⟩ := exactAt (q+1) hq c hc
    refine ⟨(e.equiv q).symm d,(e.equiv _).injective ?_⟩
    rw [e.commutes,LinearEquiv.apply_symm_apply,hd]

lemma vanishesOfPatches (r : ℕ)
    (h : ∀ p (t : Tuple ι p), ExactPatch L r (intersection U t)) : Vanishes L U r := by
  constructor
  · intro p a b hab
    apply sub_eq_zero.mp
    have he : vertical L U p 0 (a-b) = 0 := by rw [map_sub,hab,sub_self]
    exact funext fun t => (h p t).1 _ (congrFun he t)
  · intro p q hq c
    constructor
    · intro hc
      choose b hb using fun t => (h p t).2 q hq (c t) (congrFun hc t)
      exact ⟨b,funext hb⟩
    · rintro ⟨d,rfl⟩
      exact DFunLike.congr_fun (verticalSquare L U p q) d

section Chart
open Top03Specs.LocalSingular (postcompose vertex)
open P202Specs.SingularChains (Simplex simplexEquiv)
open Classical
variable {S : Set P.space} {Q : Pair.{w}} {M : System.{u,v} R Q.space}
  (f : Q ⟶ P) (e : Q.space ≃ₜ S) (he : ∀ x, f.map x = (e x).val)
  (hs : ∀ x, f.map x ∈ P.subspace → x ∈ Q.subspace)
  (η : pullback f.map L ≅ M)

def indexEquiv (n : ℕ) : Simplex Q.space n ≃ Coord (patch P S) n :=
  Equiv.ofBijective (fun s => ⟨postcompose f.map s,
    Set.range_subset_iff.mpr fun t => by
      change f.map (simplexEquiv _ _ s t) ∈ S
      rw [he]
      exact (e _).property⟩) (by
    constructor
    · intro a b h
      apply (simplexEquiv _ _).injective
      ext t
      apply e.injective
      apply Subtype.ext
      rw [← he, ← he]
      exact congrArg (fun c : Coord (patch P S) n => simplexEquiv _ _ c.val t) h
    · intro a
      let g : C(Convexity.StdSimplex ℝ (Fin (n+1)), S) := ⟨fun t => ⟨simplexEquiv _ _ a.val t, Set.range_subset_iff.mp a.property t⟩, (simplexEquiv _ _ a.val).continuous.subtype_mk _⟩
      refine ⟨(simplexEquiv _ _).symm ((⟨e.symm,e.symm.continuous⟩ : C(S,Q.space)).comp g), Subtype.ext ?_⟩
      apply (simplexEquiv _ _).injective
      ext t
      change f.map (simplexEquiv Q.space n ((simplexEquiv Q.space n).symm ((⟨e.symm,e.symm.continuous⟩ : C(S,Q.space)).comp g)) t) = _
      rw [Equiv.apply_symm_apply,he]
      exact congrArg Subtype.val (e.apply_symm_apply (g t)))

def chartEquiv (n : ℕ) : relative L (patch P S) n ≃ₗ[R] RelativeCochain Q M n := by
  let i := indexEquiv f e he n
  let E : ((s : Coord (patch P S) n) → Fiber L s.val) ≃ₗ[R] Cochain M n :=
    (LinearEquiv.piCongrLeft R (fun s : Coord (patch P S) n => Fiber L s.val) i).symm.trans
      (LinearEquiv.piCongrRight (fun s => (η.app ⟨vertex s 0⟩).toLinearEquiv))
  refine E.ofSubmodules _ _ ?_
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩ s h
    change (η.app ⟨vertex s 0⟩).toLinearEquiv (a (i s)) = 0
    rw [ha (i s) (fun t => f.mapsTo (h t)),map_zero]
  · intro hb
    obtain ⟨a,rfl⟩ := E.surjective b
    refine ⟨a,?_,rfl⟩
    intro t ht
    obtain ⟨s,rfl⟩ := i.surjective t
    apply (η.app ⟨vertex s 0⟩).toLinearEquiv.injective
    rw [map_zero]
    exact hb s (fun t => hs _ (ht t))

def chartModel : PatchModel L S Q M where
  equiv := chartEquiv L f e he hs η
  commutes := by
    intro n c
    let a : Cochain L n := fun s => if h : (patch P S).mem s then c.val ⟨s,h⟩ else 0
    have ha : a ∈ vanishing P L n := by
      intro s h
      unfold a
      split
      · exact c.property _ h
      · rfl
    let b : RelativeCochain P L n := ⟨a,ha⟩
    have hb : (⟨fun s => b.val s.val, fun s h => b.property s.val h⟩ :
        relative L (patch P S) n) = c := by
      apply Subtype.ext
      funext s
      exact dite_eq_left s.property
    rw [← hb]
    have hd : differential L (patch P S) n
        ⟨fun s => b.val s.val, fun s h => b.property s.val h⟩ =
        ⟨fun s => (relativeCoboundary P L n b).val s.val,
          fun s h => (relativeCoboundary P L n b).property s.val h⟩ := by
      apply Subtype.ext
      funext s
      change _ = coboundary L n b.val s.val
      rw [Compare.coboundary_eval]
      simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
        Finset.sum_apply]
      rfl
    rw [hd]
    exact (((Compare.pairs Q M n).2 (B := L) f).2 η.hom).1 b |>.symm
end Chart

end Descent
lemma cycleValue_surj {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{w} R) ℤ)
    (n : ℤ) : Function.Surjective (cycleValue K n) := by
  intro y
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ ((K.sc n).moduleCatHomologyIso.toLinearEquiv y)
  exact ⟨z,(congrArg (K.sc n).moduleCatHomologyIso.toLinearEquiv.symm hz).trans
      (LinearEquiv.symm_apply_apply _ y)⟩



open BOrientationSpec P202Specs.RelativeSingularChains
lemma lift_unique {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (x : X)
    {e d : H V x ≃ₗ[ℤ] orientationFiber V x} (he : LiftCompatible V x e)
    (hd : LiftCompatible V x d) : e = d := by
  let P := P202Specs.LocalOrientation.localPair (V.E x) 0
  let K := ordinary ℤ ℤ P
  let n := (V.rank : ℤ)
  apply LinearEquiv.ext
  intro y
  obtain ⟨z,hy⟩ := cycleValue_surj K n y
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (coords P V.rank z.val)
  obtain ⟨b,hb,eb⟩ := he z a ha.symm
  obtain ⟨c,hc,dc⟩ := hd z a ha.symm
  have eq : b = c := Subtype.ext ((coords _ _).injective (hb.trans hc.symm))
  rw [← hy,eb,dc,eq]


section Bundle
open BCoverGrid BOrientationSpec ThomProductSpec
open P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (i : Chart V) (S : Set X) (h : S ⊆ i.val.baseSet)

abbrev localProd := prod (TopCat.of S) V.rank
abbrev above : Set (punctured V).space := V.proj ⁻¹' S

def productHomeo (h : S ⊆ i.val.baseSet) : (localProd V S).space ≃ₜ above V S :=
  ((Homeomorph.refl S).prodCongr
    (Homeomorph.ulift.trans V.standard.symm.toHomeomorph)).trans
      (i.val.preimageHomeomorph h).symm

def coordFrame (h : S ⊆ i.val.baseSet) (x : S) : (Fin V.rank → ℝ) ≃L[ℝ] V.E x.val :=
  letI := i.property
  V.standard.symm.trans (i.val.continuousLinearEquivAt ℝ x.val (h x.property)).symm

def assemble (h : S ⊆ i.val.baseSet) (z : (localProd V S).space) : V.Total :=
  ⟨z.1.val, coordFrame V i S h z.1 z.2.down⟩

lemma assemble_eq (h : S ⊆ i.val.baseSet) (z : (localProd V S).space) :
    assemble V i S h z = (productHomeo V i S h z).val := by
  let := i.property
  exact (i.val.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) z.1.val
    (h z.1.property) (V.standard.symm z.2.down)).symm

def inclusion (h : S ⊆ i.val.baseSet) : localProd V S ⟶ punctured V where
  map := TopCat.ofHom ⟨assemble V i S h, by
    rw [show assemble V i S h = fun z => (productHomeo V i S h z).val from
      funext (assemble_eq V i S h)]
    exact continuous_subtype_val.comp (productHomeo V i S h).continuous⟩
  mapsTo := fun z hz he => hz ((coordFrame V i S h z.1).injective
    (he.trans (map_zero _).symm))

lemma reflects (h : S ⊆ i.val.baseSet) (z : (localProd V S).space)
    (hz : (inclusion V i S h).map z ∈ (punctured V).subspace) :
    z ∈ (localProd V S).subspace := by
  intro he
  apply hz
  change coordFrame V i S h z.1 z.2.down = 0
  change z.2.down = 0 at he
  rw [he,map_zero]

variable {R : Type u} [CommRing R] (N : System.{u,v} R X)
def embedBase : TopCat.of S ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def modelCoeff (h : S ⊆ i.val.baseSet) :
    pullback (inclusion V i S h).map (pullback (projection V) N) ≅
      pulled (pullback (embedBase S) N) V.rank :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro x y ⟨p⟩
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    rfl)

def modelOn (h : S ⊆ i.val.baseSet) :
    PatchModel (pullback (projection V) N) (above V S)
      (localProd V S) (pulled (pullback (embedBase S) N) V.rank) :=
  chartModel _ (inclusion V i S h) (productHomeo V i S h)
    (assemble_eq V i S h) (reflects V i S h) (modelCoeff V i S N h)

def chartCover : OpenCover (punctured V).space (Chart V) where
  sets j := above V j.val.baseSet
  isOpen j := j.val.open_baseSet.preimage (projection V).hom.continuous
  covers p := ⟨⟨FiberBundle.trivializationAt V.F V.E p.1, inferInstance⟩,
    FiberBundle.mem_baseSet_trivializationAt _ _ _⟩

open Geo0702.CoverComplex.Spec (Tuple intersection)
variable [LinearOrder (Chart V)]
lemma chartVanishes (hr : 0 < V.rank) :
    Vanishes (pullback (projection V) N) (chartCover V) V.rank := by
  apply vanishesOfPatches
  intro p t
  let T : Set X := ⋂ j, (t j).val.baseSet
  have ht : T ⊆ (t 0).val.baseSet := Set.iInter_subset _ 0
  have eq : intersection (chartCover V) t = above V T := by
    ext x
    change x ∈ (⋂ j, (chartCover V).sets (t j)) ↔ V.proj x ∈ ⋂ j, (t j).val.baseSet
    rw [Set.mem_iInter,Set.mem_iInter]
    rfl
  rw [eq]
  exact exactOfModel _ _ _ _ (modelOn V (t 0) T N ht) V.rank hr
    (ThomProduct.vanishing V.rank R _ _)
end Bundle
section Test
open BCoverGrid CoverComparison
open P202Specs.SingularChains (Simplex)
open P202Specs.CohomologyPairs
open Top03Specs.LocalSingular (postcompose)
open Geo0702.CoverComplex.Spec (Tuple intersection delete)
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V)
abbrev relC := RelativeCochain (punctured V) (coeff V O)
abbrev patchC (S : Set (punctured V).space) := relative (coeff V O) (patch (punctured V) S)

def restrictTo (S : Set (punctured V).space) (n : ℕ) :
    relC V O n →ₗ[ℤ] patchC V O S n where
  toFun a := ⟨fun s => a.val s.val, fun _ h => a.property _ h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictTo_surj (S : Set (punctured V).space) (n : ℕ) :
    Function.Surjective (restrictTo V O S n) := by
  classical
  intro a
  let b : Cochain (coeff V O) n := fun s =>
    if h : (patch (punctured V) S).mem s then a.val ⟨s,h⟩ else 0
  have hb : b ∈ vanishing (punctured V) (coeff V O) n := by
    intro s hs
    unfold b
    split
    · exact a.property _ hs
    · rfl
  refine ⟨⟨b,hb⟩,Subtype.ext ?_⟩
  funext s
  exact dite_eq_left s.property

lemma restrictTo_d (S : Set (punctured V).space) (n : ℕ) (b : relC V O n) :
    restrictTo V O S (n+1) (relativeCoboundary (punctured V) (coeff V O) n b) =
      differential (coeff V O) (patch (punctured V) S) n (restrictTo V O S n b) := by
  apply Subtype.ext
  funext s
  change coboundary (coeff V O) n b.val s.val = _
  rw [Compare.coboundary_eval]
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Finset.sum_apply]
  rfl

def fiberTest (x : X) (a : relC V O V.rank) : Prop :=
  let M := (line V O ℤ).obj ⟨x⟩
  let P := fiberPair V x
  let K := relativeCochains ℤ M P
  ∃ b : (K.sc (V.rank : ℤ)).g.hom.ker,
    (∀ s : Simplex P.space V.rank,
      quotientCochainsEquiv ℤ M P V.rank b.val (Submodule.Quotient.mk (Finsupp.single s 1)) =
        a.val (postcompose (fiberIn V x).map s)) ∧
    ∀ z, Chains.relativePairing_value ℤ M P V.rank
      ((cohomologyQuotientEquiv ℤ K V.rank).symm (Submodule.Quotient.mk b)) z =
        image V O ℤ x ((e x).symm z)

def good (S : Set (punctured V).space) (a : patchC V O S V.rank) : Prop :=
  ∀ x : X, (⟨x,0⟩ : V.Total) ∈ S →
    ∃ b d : relC V O V.rank, restrictTo V O S V.rank b = a ∧
      d ∈ boundaries ℤ (punctured V) (coeff V O) V.rank ∧ fiberTest V O e x (b+d)

lemma good_of_normalized (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (ha : normalized V O e (Submodule.Quotient.mk a)) (S : Set (punctured V).space) :
    good V O e S (restrictTo V O S V.rank a.val) := by
  intro x _
  obtain ⟨c,b,hc,hb,hz⟩ := ha x
  have hmem := (Submodule.Quotient.eq _).mp hc
  refine ⟨a.val,c.val-a.val,rfl,hmem,?_⟩
  rw [add_sub_cancel]
  exact ⟨b,hb,hz⟩

lemma boundaryClosed (n : ℕ) (b : relC V O n)
    (hb : b ∈ boundaries ℤ (punctured V) (coeff V O) n) :
    relativeCoboundary (punctured V) (coeff V O) n b = 0 := by
  cases n with
  | zero =>
    change b = 0 at hb
    rw [hb,map_zero]
  | succ n =>
    obtain ⟨c,rfl⟩ := hb
    exact (Compare.pairs (punctured V) (coeff V O) n).1.2.2.2.1 c

lemma normalized_of_good (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (h : ∀ x : X, ∃ S : Set (punctured V).space,
      (⟨x,0⟩ : V.Total) ∈ S ∧ (∀ z : V.E x, (⟨x,z⟩ : V.Total) ∈ S) ∧
        good V O e S (restrictTo V O S V.rank a.val)) :
    normalized V O e (Submodule.Quotient.mk a) := by
  intro x
  obtain ⟨S,hx,hs,hg⟩ := h x
  obtain ⟨b,d,hb,hd,c,hc,hz⟩ := hg x hx
  let y : cycles ℤ (punctured V) (coeff V O) V.rank :=
    ⟨a.val+d,LinearMap.mem_ker.mpr (by
      rw [map_add,LinearMap.mem_ker.mp a.property,boundaryClosed V O _ _ hd, add_zero])⟩
  refine ⟨y,c,(Submodule.Quotient.eq _).mpr ?_,?_,hz⟩
  · change a.val+d-a.val ∈ boundaries ℤ (punctured V) (coeff V O) V.rank
    rwa [add_sub_cancel_left]
  · intro s
    let t := postcompose (fiberIn V x).map s
    have ht : (patch (punctured V) S).mem t := Set.range_subset_iff.mpr (fun _ => hs _)
    have he : b.val t = a.val.val t := congrArg (fun k : patchC V O S V.rank =>
      k.val ⟨t,ht⟩) hb
    exact (hc s).trans (congrArg (fun z => z + d.val t) he)

lemma good_sub (S : Set (punctured V).space) (a b : patchC V O S V.rank)
    (ha : good V O e S a) (d : relC V O V.rank)
    (hd : d ∈ boundaries ℤ (punctured V) (coeff V O) V.rank)
    (hab : a - b = restrictTo V O S V.rank d) : good V O e S b := by
  intro x hx
  obtain ⟨c,f,hc,hf,hg⟩ := ha x hx
  refine ⟨c-d,d+f,by rw [map_sub,hc,← hab,sub_sub_cancel],Submodule.add_mem _ hd hf,?_⟩
  rw [← add_assoc, sub_add_cancel]
  exact hg

lemma good_mono {S T : Set (punctured V).space} (h : S ⊆ T)
    (a : patchC V O T V.rank) (ha : good V O e T a) :
    good V O e S (restriction (coeff V O) (D := patch (punctured V) S)
      (E := patch (punctured V) T) (fun _ hs => hs.trans h) V.rank a) := by
  intro x hx
  obtain ⟨c,d,rfl,hd,hg⟩ := ha x (h hx)
  exact ⟨c,d,rfl,hd,hg⟩
end Test
section Global
open BCoverGrid CoverComparison
open Geo0702.CoverComplex.Spec (Tuple intersection delete)
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) [LinearOrder (Chart V)]

abbrev patchD (S : Set (punctured V).space) :=
  differential (coeff V O) (patch (punctured V) S)

def patchBoundary (S : Set (punctured V).space) (n : ℕ) (c : patchC V O S n) : Prop :=
  ∃ d : relC V O n, d ∈ boundaries ℤ (punctured V) (coeff V O) n ∧
    c = restrictTo V O S n d

def gridBoundary (p n : ℕ) (a : C (coeff V O) (chartCover V) p n) : Prop :=
  ∀ t, patchBoundary V O (intersection (chartCover V) t) n (a t)

lemma boundary_iff (p q : ℕ) (a : C (coeff V O) (chartCover V) p (q+1)) :
    gridBoundary V O p (q+1) a ↔ ∃ b, vertical (coeff V O) (chartCover V) p q b = a := by
  constructor
  · intro h
    have h' (t : Tuple (Chart V) p) :
        ∃ c, patchD V O (intersection (chartCover V) t) q c = a t := by
      obtain ⟨d,⟨c,rfl⟩,hd⟩ := h t
      exact ⟨restrictTo V O _ q c,(restrictTo_d V O _ q c).symm.trans hd.symm⟩
    choose b hb using h'
    exact ⟨b,funext hb⟩
  · rintro ⟨b,rfl⟩ t
    obtain ⟨d,hd⟩ := restrictTo_surj V O (intersection (chartCover V) t) q (b t)
    refine ⟨_,⟨d,rfl⟩,?_⟩
    rw [restrictTo_d,hd]
    rfl

lemma glueRank (n : ℕ) (hn : 0 < n) (hv : Vanishes (coeff V O) (chartCover V) n)
    (a : C (coeff V O) (chartCover V) 0 n)
    (ha : vertical (coeff V O) (chartCover V) 0 n a = 0)
    (hb : gridBoundary V O 1 n (horizontal (coeff V O) (chartCover V) 0 n a)) :
    ∃! x : localH ℤ (punctured V) (coeff V O) n,
      ∃ c : cycles ℤ (punctured V) (coeff V O) n, Submodule.Quotient.mk c = x ∧
        gridBoundary V O 0 n (a - res (coeff V O) (chartCover V) n c.val) := by
  cases n with
  | zero => omega
  | succ q =>
    obtain ⟨b,hb⟩ := (boundary_iff V O 1 q _).mp hb
    have h := uniqueDescent (coeff V O) (chartCover V) q hv a ha b hb
    simp only [Matches,← eq_comm (a := vertical _ _ _ _ _)] at h
    simp only [boundary_iff]
    exact h

def LocalClass (S : Set (punctured V).space) (c : patchC V O S V.rank) : Prop :=
  patchD V O S V.rank c = 0 ∧ good V O e S c

def LocalResult (S : Set (punctured V).space) : Prop :=
  (∃ c, LocalClass V O e S c) ∧
    ∀ a b, LocalClass V O e S a → LocalClass V O e S b →
      patchBoundary V O S V.rank (a-b)

lemma compatible (a : C (coeff V O) (chartCover V) 0 V.rank)
    (ha : ∀ t, LocalClass V O e (intersection (chartCover V) t) (a t))
    (hl : ∀ t : Tuple (Chart V) 1, LocalResult V O e (intersection (chartCover V) t)) :
    gridBoundary V O 1 V.rank (horizontal (coeff V O) (chartCover V) 0 V.rank a) := by
  intro t
  have hr (j : Fin 2) : LocalClass V O e (intersection (chartCover V) t)
      (omitIndex (coeff V O) (chartCover V) V.rank j a t) := by
    let h : intersection (chartCover V) t ⊆ intersection (chartCover V) (delete t j) :=
      fun _ hx => Set.mem_iInter.mpr fun k => Set.mem_iInter.mp hx (j.succAbove k)
    refine ⟨?_,good_mono V O e h _ (ha (delete t j)).2⟩
    have hd := restriction_d (coeff V O)
      (D := patch (punctured V) (intersection (chartCover V) t))
      (E := patch (punctured V) (intersection (chartCover V) (delete t j)))
      (fun _ hs => hs.trans h) V.rank (a (delete t j))
    have hz := (ha (delete t j)).1
    unfold patchD at hz
    rw [hz,map_zero] at hd
    exact hd
  rw [horizontal, LinearMap.sum_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,
    neg_smul,Pi.add_apply]
  exact (hl t).2 _ _ (hr 0) (hr 1)

theorem globalOfLocal (hr : 0 < V.rank)
    (hl : ∀ (i : Chart V) (S : Set X), S ⊆ i.val.baseSet → LocalResult V O e (above V S)) :
    ∃! x, normalized V O e x := by
  classical
  have loc (p) (t : Tuple (Chart V) p) :
      LocalResult V O e (intersection (chartCover V) t) := by
    let T : Set X := ⋂ j, (t j).val.baseSet
    have eq : intersection (chartCover V) t = above V T := by
      ext x
      change x ∈ (⋂ j, (chartCover V).sets (t j)) ↔ V.proj x ∈ ⋂ j, (t j).val.baseSet
      rw [Set.mem_iInter,Set.mem_iInter]
      rfl
    rw [eq]
    exact hl (t 0) T (Set.iInter_subset _ 0)
  choose a ha using fun t => (loc 0 t).1
  have hv := chartVanishes V (line V O ℤ) hr
  obtain ⟨x,⟨c,hc,hd⟩,hu⟩ := glueRank V O V.rank hr hv a
    (funext fun t => (ha t).1) (compatible V O e a ha (loc 1))
  refine ⟨x,?_,?_⟩
  · rw [← hc]
    apply normalized_of_good
    intro y
    let i := BOrientation.center V y
    let t : Tuple (Chart V) 0 := OrderEmbedding.ofStrictMono (fun _ => i)
      (fun j k hj => (hj.ne (Subsingleton.elim (α := Fin 1) j k)).elim)
    have hs (v : V.E y) : (⟨y,v⟩ : V.Total) ∈ intersection (chartCover V) t :=
      Set.mem_iInter.mpr fun _ => BOrientation.mem V y
    obtain ⟨d,hb,he⟩ := hd t
    exact ⟨_,hs 0,hs,good_sub V O e _ _ _ (ha t).2 d hb he⟩
  · intro z hz
    apply hu
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨b,rfl,fun t => (loc 0 t).2 _ _ (ha t)
      ⟨?_,good_of_normalized V O e b hz _⟩⟩
    have ht := res_d (coeff V O) (chartCover V) V.rank b.val
    rw [LinearMap.mem_ker.mp b.property,map_zero] at ht
    exact congrFun ht.symm t

end Global
section Values
attribute [-instance] AddCommGroup.toIntModule
open P202Specs.CohomologyPairs
open P202Specs.SingularChains (Simplex)
open Top03Specs.LocalSingular (postcompose)
open BundleOrientation (coords_project project project_bd)
variable (P : Pair.{w}) (M : ModuleCat.{0} ℤ)
abbrev constC (n) := RelativeCochain P (constant P.space M) n
abbrev chainAt (n : ℕ) := (ordinary ℤ ℤ P).X (n : ℤ)
abbrev kerAt (n : ℕ) := ((ordinary ℤ ℤ P).sc (n : ℤ)).g.hom.ker

def functional (n : ℕ) (a : constC P M n) : chainAt P n →ₗ[ℤ] M :=
  ((( (Compare.constants M n).2.1 P).2.choose).trans (quotientCochainsEquiv ℤ M P n).symm) a

lemma functional_project (n : ℕ) (a : constC P M n) (c : BundleOrientation.Cn ℤ P.space n) :
    functional P M n a (project P c) = Compare.evaluate P.space M n a.val c := by
  let E := ((Compare.constants M n).2.1 P).2.choose
  change E a (coords P n (project P c)) = _
  rw [coords_project]
  exact ((Compare.constants M n).2.1 P).2.choose_spec a c

lemma functional_single (n : ℕ) (a : constC P M n) (s : Simplex P.space n) :
    functional P M n a (project P (Finsupp.single s 1)) = a.val s :=
  (functional_project P M n a _).trans (((Compare.constants M n).1 P.space).2.1 _ _)

lemma functional_d (n : ℕ) (a : constC P M n) (z : chainAt P (n+1)) :
    functional P M (n+1) (relativeCoboundary P (constant P.space M) n a) z =
      functional P M n a ((ordinary ℤ ℤ P).d (n+1 : ℕ) n z) := by
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords P (n+1) z)
  have hz := (coords P (n+1)).injective ((coords_project P _ c).trans hc)
  subst z
  rw [project_bd,functional_project,functional_project]
  exact ((Compare.constants M n).1 P.space).2.2.2 a.val c

lemma value_formula (n : ℕ)
    (b : ((relativeCochains ℤ M P).sc (n : ℤ)).g.hom.ker) (z : kerAt P n) :
    Chains.relativePairing_value ℤ M P n
      ((cohomologyQuotientEquiv ℤ (relativeCochains ℤ M P) n).symm (Submodule.Quotient.mk b))
      (cycleValue (ordinary ℤ ℤ P) n z) =
        (show chainAt P n →ₗ[ℤ] M from b.val) z.val := by
  exact P202.UniversalCoefficientsCohomology.evaluation_formula ℤ M (ordinary ℤ ℤ P) n b z


lemma functional_ext (n : ℕ) {a b : chainAt P n →ₗ[ℤ] M}
    (h : ∀ s : Simplex P.space n, a (project P (Finsupp.single s 1)) =
      b (project P (Finsupp.single s 1))) : a = b := by
  let J : BundleOrientation.Cn ℤ P.space n →ₗ[ℤ] chainAt P n :=
    (P202Specs.RelativeSingularChains.projection
      (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) P).f _ |>.hom.comp
      (P202Specs.SingularChains.ordinaryNonnegativeIso ℤ ℤ P.space n).inv.hom
  have he : a.comp J = b.comp J := by
    apply Finsupp.lhom_ext'
    intro s
    exact LinearMap.ext_ring (h s)
  ext z
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords P n z)
  rw [← (coords P n).injective ((coords_project P _ c).trans hc)]
  exact DFunLike.congr_fun he c

lemma value_iff (n : ℕ) (a : constC P M n) (v : relativeHomology ℤ ℤ P n → M)
    (hv : v 0 = 0) :
    (∃ b : ((relativeCochains ℤ M P).sc (n : ℤ)).g.hom.ker,
      (∀ s : Simplex P.space n, quotientCochainsEquiv ℤ M P n b.val
        (Submodule.Quotient.mk (Finsupp.single s 1)) = a.val s) ∧
      ∀ z, Chains.relativePairing_value ℤ M P n
        ((cohomologyQuotientEquiv ℤ (relativeCochains ℤ M P) n).symm
          (Submodule.Quotient.mk b)) z = v z) ↔
    ∀ z : kerAt P n, functional P M n a z.val = v (cycleValue (ordinary ℤ ℤ P) n z) := by
  have proj (b : (relativeCochains ℤ M P).X (n : ℤ)) (s : Simplex P.space n) :
      quotientCochainsEquiv ℤ M P n b (Submodule.Quotient.mk (Finsupp.single s 1)) =
        (show chainAt P n →ₗ[ℤ] M from b) (project P (Finsupp.single s 1)) := by
    change (show chainAt P n →ₗ[ℤ] M from b) ((coords P n).symm _) = _
    rw [← coords_project,LinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨b,hb,hz⟩ z
    have he : functional P M n a = (show chainAt P n →ₗ[ℤ] M from b.val) :=
      functional_ext P M n (fun s => (functional_single P M n a s).trans
        ((hb s).symm.trans (proj b.val s)))
    rw [he, ← value_formula P M n b z,hz]
  · intro h
    let K := (ordinary ℤ ℤ P).sc (n : ℤ)
    have hh : (show (relativeCochains ℤ M P).X (n : ℤ) from functional P M n a) ∈ ((relativeCochains ℤ M P).sc (n : ℤ)).g.hom.ker := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      change functional P M n a (K.f z) = 0
      have hz : cycleValue (ordinary ℤ ℤ P) n (K.moduleCatToCycles z) = 0 := by
        unfold cycleValue
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (show K.moduleCatToCycles z ∈
          K.moduleCatToCycles.range from ⟨z,rfl⟩),map_zero]
      exact (h (K.moduleCatToCycles z)).trans ((congrArg v hz).trans hv)
    let b : ((relativeCochains ℤ M P).sc (n : ℤ)).g.hom.ker := ⟨functional P M n a,hh⟩
    refine ⟨b,fun s => (proj b.val s).trans (functional_single P M n a s),?_⟩
    intro z
    obtain ⟨c,rfl⟩ := cycleValue_surj (ordinary ℤ ℤ P) n z
    exact (value_formula P M n b c).trans (h c)

end Values

section FiberValue
open Top03Specs.LocalSingular (postcompose)
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) (x : X)
abbrev Mx := (line V O ℤ).obj ⟨x⟩

def readFiber (n : ℕ) : relC V O n →ₗ[ℤ] constC (fiberPair V x) (Mx V O x) n where
  toFun a := ⟨fun s => a.val (postcompose (fiberIn V x).map s), fun _ hs =>
    a.property _ (fun t => (fiberIn V x).mapsTo (hs t))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def alongFiber : pullback (fiberIn V x).map (coeff V O) ⟶
    constant (fiberPair V x).space (Mx V O x) where
  app _ := 𝟙 _
  naturality := by
    rintro a b ⟨p⟩
    rw [Category.comp_id,Category.id_comp]
    have h : (p.map (fiberIn V x).map.hom.continuous).map
        (projection V).hom.continuous = Path.refl x := by ext; rfl
    change (line V O ℤ).map (FundamentalGroupoid.fromPath
      (.mk ((p.map (fiberIn V x).map.hom.continuous).map (projection V).hom.continuous))) = 𝟙 _
    rw [h]
    exact (line V O ℤ).map_id _

lemma readFiber_d (n : ℕ) (a : relC V O n) :
    readFiber V O x (n+1) (relativeCoboundary (punctured V) (coeff V O) n a) =
      relativeCoboundary (fiberPair V x) (constant _ (Mx V O x)) n (readFiber V O x n a) :=
  ((((Compare.pairs (fiberPair V x) (constant _ (Mx V O x)) n).2
    (B := coeff V O) (fiberIn V x)).2 (alongFiber V O x)).1 a).symm

lemma fiberTest_iff (a : relC V O V.rank) :
    fiberTest V O e x a ↔ ∀ z : kerAt (fiberPair V x) V.rank,
      functional (fiberPair V x) (Mx V O x) V.rank (readFiber V O x V.rank a) z.val =
      image V O ℤ x ((e x).symm (cycleValue (ordinary ℤ ℤ (fiberPair V x)) V.rank z)) :=
  value_iff _ _ _ (readFiber V O x V.rank a) (fun z => image V O ℤ x ((e x).symm z))
    (by simp [image])

lemma fiberBoundary (n : ℕ) (a : relC V O n)
    (ha : a ∈ boundaries ℤ (punctured V) (coeff V O) n)
    (z : kerAt (fiberPair V x) n) :
    functional (fiberPair V x) (Mx V O x) n (readFiber V O x n a) z.val = 0 := by
  cases n with
  | zero =>
    change a = 0 at ha
    subst a
    rw [map_zero]
    unfold functional
    rw [map_zero]
    rfl
  | succ n =>
    obtain ⟨b,rfl⟩ := ha
    rw [readFiber_d,functional_d]
    have hz : (ordinary ℤ ℤ (fiberPair V x)).d (n+1 : ℕ) n z.val = 0 := by
      have h := LinearMap.mem_ker.mp z.property
      change (ordinary ℤ ℤ (fiberPair V x)).d (n+1 : ℕ)
        ((ComplexShape.down ℤ).next (n+1 : ℕ)) z.val = 0 at h
      rwa [show (ComplexShape.down ℤ).next ((n+1 : ℕ) : ℤ) = n by
        apply (ComplexShape.down ℤ).next_eq'
        change ((n+1 : ℕ) : ℤ) = (n : ℤ) + 1
        omega] at h
    rw [hz,map_zero]

lemma fiberTest_add (a d : relC V O V.rank)
    (hd : d ∈ boundaries ℤ (punctured V) (coeff V O) V.rank) :
    fiberTest V O e x (a+d) ↔ fiberTest V O e x a := by
  rw [fiberTest_iff,fiberTest_iff]
  apply forall_congr'
  intro z
  have h := fiberBoundary V O x V.rank d hd z
  rw [map_add]
  have add : ∀ u v : constC (fiberPair V x) (Mx V O x) V.rank,
      functional _ _ _ (u+v) z.val = functional _ _ _ u z.val + functional _ _ _ v z.val := by
    intros
    unfold functional
    rw [map_add]
    rfl
  rw [add,h,add_zero]

lemma test_congr (a b : relC V O V.rank)
    (h : readFiber V O x V.rank a = readFiber V O x V.rank b) :
    fiberTest V O e x a ↔ fiberTest V O e x b := by
  rw [fiberTest_iff,fiberTest_iff,h]

lemma normalized_iff (a : cycles ℤ (punctured V) (coeff V O) V.rank) :
    normalized V O e (Submodule.Quotient.mk a) ↔ ∀ y, fiberTest V O e y a.val := by
  constructor
  · intro ha y
    obtain ⟨b,c,hb,hc,hz⟩ := ha y
    have hd := (Submodule.Quotient.eq _).mp hb
    apply (fiberTest_add V O e y a.val (b.val-a.val) hd).mp
    rw [add_sub_cancel]
    exact ⟨c,hc,hz⟩
  · intro ha y
    obtain ⟨b,hb,hz⟩ := ha y
    exact ⟨a,b,rfl,hb,hz⟩

lemma good_iff (S : Set X) (a : relC V O V.rank) :
    good V O e (above V S) (restrictTo V O (above V S) V.rank a) ↔
      ∀ y ∈ S, fiberTest V O e y a := by
  constructor
  · intro ha y hy
    obtain ⟨b,d,hb,hd,hg⟩ := ha y hy
    refine (test_congr V O e y b a ?_).mp ((fiberTest_add V O e y b d hd).mp hg)
    apply Subtype.ext
    funext s
    let t := postcompose (fiberIn V y).map s
    have ht : (BCoverGrid.patch (punctured V) (above V S)).mem t :=
      Set.range_subset_iff.mpr (fun _ => hy)
    exact congrArg (fun k : patchC V O (above V S) V.rank => k.val ⟨t,ht⟩) hb
  · intro ha y hy
    exact ⟨a,0,rfl,Submodule.zero_mem _,by rw [add_zero]; exact ha y hy⟩

end FiberValue
section Maps
open HomologicalComplex
open P202Specs.SingularChains
open BundleOrientation (coords_project project)
open Top03Specs.LocalSingular (postcompose)
attribute [-instance] AddCommGroup.toIntModule
variable {R : Type} [CommRing R] {K D : ChainComplex (ModuleCat.{w} R) ℤ}
def abstractCycle (K : ChainComplex (ModuleCat.{w} R) ℤ) (n : ℤ) (z : (K.sc n).g.hom.ker) :
    K.cycles n := (K.sc n).moduleCatCyclesIso.inv z

lemma abstract_val (n : ℤ) (z : (K.sc n).g.hom.ker) :
    K.iCycles n (abstractCycle K n z) = z.val :=
  ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles z

lemma abstract_class (n : ℤ) (z : (K.sc n).g.hom.ker) :
    K.homologyπ n (abstractCycle K n z) = cycleValue K n z :=
  ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_π z

def kerMap (f : K ⟶ D) (n : ℤ) (z : (K.sc n).g.hom.ker) :
    (D.sc n).g.hom.ker := ⟨f.f n z.val,by
  change D.d n _ (f.f n z.val) = 0
  rw [← ModuleCat.comp_apply,f.comm,ModuleCat.comp_apply]
  exact (congrArg (f.f _ ) (LinearMap.mem_ker.mp z.property)).trans (map_zero _)⟩

lemma kerMap_class (f : K ⟶ D) (n : ℤ) (z : (K.sc n).g.hom.ker) :
    HomologicalComplex.homologyMap f n (cycleValue K n z) = cycleValue D n (kerMap f n z) := by
  rw [← abstract_class, ← abstract_class, ← ModuleCat.comp_apply,
    homologyπ_naturality,ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
  rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,abstract_val,abstract_val]
  rfl

variable {P Q : Pair.{w}}
abbrev chainPush (f : P ⟶ Q) := relativeMap (ordinaryFunctor ℤ ℤ) f

lemma push_project (f : P ⟶ Q) (n : ℕ) (c : BundleOrientation.Cn ℤ P.space n) :
    (chainPush f).f n (project P c) = project Q (Finsupp.mapDomain (postcompose f.map) c) := by
  have h : (ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
      (projection (ordinaryFunctor ℤ ℤ) P).f n ≫ (chainPush f).f n =
      (chainMap ℤ ℤ f.map).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv ≫
      (projection (ordinaryFunctor ℤ ℤ) Q).f n := by
    unfold chainPush
    rw [← HomologicalComplex.comp_f, projection_map, HomologicalComplex.comp_f]
    change _ ≫ (extendMap (chainMap ℤ ℤ f.map) (degreeEmbedding 0)).f _ ≫ _ = _
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)]
    simp [ordinaryNonnegativeIso]
  exact ConcreteCategory.congr_hom h c

lemma push_single (f : P ⟶ Q) (n : ℕ) (s : Simplex P.space n) :
    (chainPush f).f n (project P (Finsupp.single s 1)) =
      project Q (Finsupp.single (postcompose f.map s) 1) := by
  rw [push_project,Finsupp.mapDomain_single]
end Maps

section LiftMaps
open LinearSignSpec P202Specs.LocalOrientation
open P202Specs.SingularChains
open BundleOrientation (coords_project project)
open Top03Specs.LocalSingular (postcompose)
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℝ X) (W : VBundle ℝ Y) (x : X) (y : Y)
    (a : V.E x ≃L[ℝ] W.E y)

def onFiber : fiberPair V x ⟶ fiberPair W y where
  map := TopCat.ofHom ⟨fun z => ULift.up (a z.down),
    continuous_uliftUp.comp (a.continuous.comp continuous_uliftDown)⟩
  mapsTo := fun _ h he => h (a.injective (he.trans a.map_zero.symm))

lemma raise_comm (n : ℕ) (s : Simplex (localPair (V.E x) 0).space n) :
    postcompose (onFiber V W x y a).map (raiseSimplex V x n s) =
    raiseSimplex W y n (postcompose (induced a).map s) := by
  apply (simplexEquiv _ _).injective
  ext t
  rfl

def liftCompatAt (n : ℕ) (e : relativeHomology ℤ ℤ (localPair (V.E x) 0) n ≃ₗ[ℤ]
    relativeHomology ℤ ℤ (fiberPair V x) n) : Prop :=
  ∀ z : kerAt (localPair (V.E x) 0) n, ∀ c : BundleOrientation.Cn ℤ (localPair (V.E x) 0).space n,
    coords _ n z.val = Submodule.Quotient.mk c →
    ∃ b : kerAt (fiberPair V x) n,
      coords _ n b.val = Submodule.Quotient.mk (Finsupp.mapDomain (raiseSimplex V x n) c) ∧
      e (cycleValue _ _ z) = cycleValue _ _ b

lemma liftSquare (n : ℕ) (e d) (he : liftCompatAt V x n e) (hd : liftCompatAt W y n d)
    (z : relativeHomology ℤ ℤ (localPair (V.E x) 0) n) :
    (relativeHomologyFunctor ℤ ℤ n).map (onFiber V W x y a) (e z) =
      d ((relativeHomologyFunctor ℤ ℤ n).map (induced a) z) := by
  obtain ⟨u,rfl⟩ := cycleValue_surj _ _ z
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords (localPair (V.E x) 0) n u.val)
  obtain ⟨b,hb,hb'⟩ := he u c hc.symm
  have hu := (coords _ n).injective ((coords_project _ _ c).trans hc)
  have hbp := (coords _ n).injective ((coords_project _ _ _).trans hb.symm)
  let v := kerMap (chainPush (induced a)) n u
  have hv : coords (localPair (W.E y) 0) n v.val =
      Submodule.Quotient.mk (Finsupp.mapDomain (postcompose (induced a).map) c) := by
    unfold v kerMap
    dsimp only
    rw [← hu,push_project,coords_project]
  obtain ⟨l,hl,hl'⟩ := hd v _ hv
  have eq : kerMap (chainPush (onFiber V W x y a)) n b = l := by
    apply Subtype.ext
    apply (coords (fiberPair W y) n).injective
    unfold kerMap
    dsimp only
    rw [← hbp,push_project,coords_project,hl,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    exact congrArg (fun g => Submodule.Quotient.mk (Finsupp.mapDomain g c))
      (funext (raise_comm V W x y a n))
  rw [hb']
  exact (kerMap_class _ _ b).trans ((congrArg (cycleValue _ _) eq).trans
    (hl'.symm.trans (congrArg d (kerMap_class (chainPush (induced a)) _ u).symm)))
end LiftMaps

section Coordinate
open ThomProductSpec HomologicalComplex
open P202Specs.ThomClass (modelPair)
open Bundles.BFreeSplit
open P202Specs.SingularChains (Simplex)
open BundleOrientation (project)
open Top03Specs.LocalSingular (postcompose)
open LinearSignSpec
attribute [-instance] AddCommGroup.toIntModule
variable {r : ℕ}

def modelGen (d : Split.{w} r) : relativeHomology ℤ ℤ (modelPair.{w} r) r :=
  ((singleObjHomologySelfIso (.down ℤ) (r : ℤ) integers.{w}).inv ≫
    HomologicalComplex.homologyMap d.hom (r : ℤ)) (ULift.up 1)

lemma model_cycle (d : Split.{w} r) (z : kerAt (modelPair.{w} r) r) :
    ThomProduct.val d z.val • modelGen d = cycleValue (fiberChains r) r z := by
  have h := (ThomProduct.identity r d).2 (abstractCycle (fiberChains r) r z)
  rw [abstract_val,abstract_class] at h
  exact h

lemma generatorCycle (d : Split.{w} r) :
    ∃ z : kerAt (modelPair.{w} r) r, ThomProduct.val d z.val = 1 := by
  obtain ⟨z,hz⟩ := cycleValue_surj (fiberChains r) r (modelGen d)
  have h := (model_cycle d z).trans hz
  let g := (singleObjHomologySelfIso (.down ℤ) (r : ℤ) integers.{w}).inv ≫
    HomologicalComplex.homologyMap d.hom (r : ℤ)
  have : IsIso g := (ThomProduct.identity r d).1
  unfold modelGen at h
  rw [← map_zsmul] at h
  have hx := (asIso g).toLinearEquiv.injective h
  refine ⟨z,?_⟩
  have hh := congrArg ULift.down hx
  change ThomProduct.val d z.val • (1 : ℤ) = 1 at hh
  simpa using hh

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) (i : Chart V) (S : Set X) (h : S ⊆ i.val.baseSet)
  (x : S)

def toFiber (h : S ⊆ i.val.baseSet) (x : S) : modelPair V.rank ≅ fiberPair V x.val where
  hom := {
    map := TopCat.ofHom ⟨fun z => ULift.up (coordFrame V i S h x z.down),
      continuous_uliftUp.comp ((coordFrame V i S h x).continuous.comp continuous_uliftDown)⟩
    mapsTo := fun _ hz he => hz ((coordFrame V i S h x).injective (he.trans (map_zero _).symm)) }
  inv := {
    map := TopCat.ofHom ⟨fun z => ULift.up ((coordFrame V i S h x).symm z.down),
      continuous_uliftUp.comp ((coordFrame V i S h x).symm.continuous.comp continuous_uliftDown)⟩
    mapsTo := fun _ hz he => hz ((coordFrame V i S h x).symm.injective (he.trans (map_zero _).symm)) }
  hom_inv_id := by
    apply PairMap.ext
    ext z
    exact congrArg ULift.up ((coordFrame V i S h x).symm_apply_apply z.down)
  inv_hom_id := by
    apply PairMap.ext
    ext z
    exact congrArg ULift.up ((coordFrame V i S h x).apply_symm_apply z.down)

def localGen (h : S ⊆ i.val.baseSet) (d : Split.{w} V.rank) (x : S) : H V x.val :=
  (e x.val).symm ((relativeHomologyFunctor ℤ ℤ V.rank).map
    (toFiber V i S h x).hom (modelGen d))

lemma localGen_map (h : S ⊆ i.val.baseSet) (he : ∀ y, LiftCompatible V y (e y))
    (d : Split.{w} V.rank) (x y : S) :
    (relativeHomologyFunctor ℤ ℤ V.rank).map (induced
      ((coordFrame V i S h x).symm.trans (coordFrame V i S h y))) (localGen V e i S h d x) =
    localGen V e i S h d y := by
  let f := (coordFrame V i S h x).symm.trans (coordFrame V i S h y)
  have hf : (toFiber V i S h x).hom ≫ onFiber V V x.val y.val f =
      (toFiber V i S h y).hom := by
    apply PairMap.ext
    ext z
    exact congrArg (fun t => ULift.up (coordFrame V i S h y t))
      ((coordFrame V i S h x).symm_apply_apply z.down)
  apply (e y.val).injective
  rw [← liftSquare V V x.val y.val f V.rank _ _ (he x.val) (he y.val)]
  unfold localGen
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,hf]

abbrev baseLine := pullback (embedBase S) (line V O ℤ)
def sectionValue (h : S ⊆ i.val.baseSet) (d : Split.{w} V.rank) (x : FundamentalGroupoid S) :
    (baseLine V O S).obj x := image V O ℤ x.as.val (localGen V e i S h d x.as)

lemma parallel (h : S ⊆ i.val.baseSet) (he : ∀ y, LiftCompatible V y (e y))
    (d : Split.{w} V.rank) (x y : FundamentalGroupoid S) (p : x ⟶ y) :
    (baseLine V O S).map p (sectionValue V O e i S h d x) =
      sectionValue V O e i S h d y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨p⟩ := p
  let a := frame V i x.val (h x.property)
  let b := frame V i y.val (h y.property)
  let f := (coordFrame V i S h x).symm.trans (coordFrame V i S h y)
  have hf : (a.trans f).trans b.symm = ContinuousLinearEquiv.refl ℝ (DiskSpec.E V.rank) := by
    apply ContinuousLinearEquiv.ext
    funext z
    have ha : a z = coordFrame V i S h x (EuclideanSpace.equiv _ ℝ z) := rfl
    change b.symm (coordFrame V i S h y ((coordFrame V i S h x).symm (a z))) = z
    rw [ha,ContinuousLinearEquiv.symm_apply_apply]
    exact b.symm_apply_apply z
  have heq := DLinearSign.action ℤ _ _ _ a b f 1 1 _ _
    (BOrientation.oriented V a) (BOrientation.oriented V b)
  rw [hf] at heq
  have hsign : sign (ContinuousLinearEquiv.refl ℝ (DiskSpec.E V.rank)) = 1 := by
    unfold sign
    rw [show (ContinuousLinearEquiv.refl ℝ (DiskSpec.E V.rank)).toLinearEquiv = LinearEquiv.refl ℝ _ from rfl,LinearEquiv.det_refl]
    simp
  rw [hsign,Units.val_one,one_mul,one_mul,one_smul] at heq
  let q := p.map (embedBase S).hom.continuous
  have ho := O.chart i q (h x.property) (h y.property) (fun t => h (p t).property)
    _ _ (BOrientation.oriented V a) (BOrientation.oriented V b)
  have hg := ((BOrientation.fiber V x.val).1 a).choose_spec.1.2
  obtain ⟨k,hk⟩ := hg.2 (localGen V e i S h d x)
  have hx : k • BOrientation.gen V a = localGen V e i S h d x  := (int_smul_eq_zsmul (H V x.val).isModule k _).symm.trans hk
  have hy := localGen_map V e i S h he d x y
  rw [← hx,map_zsmul,heq] at hy
  apply congrArg (BundleOrientation.includeFiber ℤ (O.system.obj ⟨y.val⟩))
    (show O.system.map (FundamentalGroupoid.fromPath (.mk q))
      (O.fiber x.val (localGen V e i S h d x)) = O.fiber y.val (localGen V e i S h d y) from by
      rw [← hx,← hy,map_zsmul,map_zsmul,map_zsmul]
      exact congrArg (fun z : O.system.obj ⟨y.val⟩ => k • z) ho)
end Coordinate
section Product
open ThomProductSpec
open P202Specs.SingularChains (Simplex simplexEquiv)
open P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (postcompose vertex simplexArrow precompose)
variable {X : TopCat.{w}} (L : System.{0,0} ℤ X) {r : ℕ} (d : Split.{w} r)

def zp (x : X) := (simplexEquiv X 0).symm (ContinuousMap.const _ x)

lemma zero_simplex (s : Simplex X 0) : zp (X := X) (vertex s 0) = s := by
  apply (simplexEquiv X 0).injective
  ext t
  change simplexEquiv X 0 s (Convexity.StdSimplex.single 0) = simplexEquiv X 0 s t
  exact congrArg _ (Subsingleton.elim _ _)

def rightN (n : ℕ) (hn : 0+r=n) (a : Cochain L 0) : Cochain (pulled L r) n := fun s =>
  (weight d (interval (postcompose (secondProjection X (Y r)) s) 0 r hn.le) : ℤ) •
    CupCapSpec.readFace a (intervalInclusion 0 0 n (by omega))
      (postcompose (firstProjection X (Y r)) s)

attribute [-instance] AddCommGroup.toIntModule
lemma productN (n : ℕ) (hn : 0+r=n) :
    ∃ E : localH ℤ (base X) L 0 ≃ₗ[ℤ] localH ℤ (prod X r) (pulled L r) n,
      ∀ a : cycles ℤ (base X) L 0, ∃ b : cycles ℤ (prod X r) (pulled L r) n,
        b.val.val = rightN L d n hn a.val.val ∧
        E (Submodule.Quotient.mk a) = Submodule.Quotient.mk b := by
  subst n
  obtain ⟨E,hE⟩ := ThomProduct.product r d ℤ X L 0
  refine ⟨E,fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hE a
  refine ⟨b,?_,he⟩
  rw [hb]
  funext s
  simp only [right,rightN,Int.cast_smul_eq_zsmul]

def atBase (x : X) : Y.{w} r ⟶ productSpace X (Y r) :=
  TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

lemma rightAt (a : Cochain L 0) (x : X) (s : Simplex (Y r) r) :
    rightN L d r (Nat.zero_add r) a (postcompose (atBase x) s) =
      weight d s • a (zp (X := X) x) := by
  unfold rightN
  rw [P202.AlexanderWhitney.interval_self]
  let t := postcompose (firstProjection X (Y r)) (postcompose (atBase x) s)
  let f := intervalInclusion 0 0 r (by omega)
  have ha : simplexArrow f.op t = 𝟙 (FundamentalGroupoid.mk x) := rfl
  have hc : CupCapSpec.readFace a f t = a (zp (X := X) x) := by
    apply (CupCapSpec.along L f t).injective
    rw [CupCapSpec.readFace, LinearEquiv.apply_symm_apply]
    change a (zp (X := X) x) = L.map (simplexArrow f.op t) (a (zp (X := X) x))
    change _ = L.map (𝟙 (FundamentalGroupoid.mk (X := X) x)) (a (zp (X := X) x))
    rw [L.map_id]
    rfl
  exact congrArg (fun v : L.obj ⟨x⟩ => weight d s • v) hc

end Product

section ProductTest
open ThomProductSpec HomologicalComplex
open P202Specs.ThomClass (modelPair)
open Bundles.BFreeSplit
open P202Specs.SingularChains (Simplex)
open BundleOrientation (project)
open Top03Specs.LocalSingular (postcompose vertex)
open BCoverGrid
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) (i : Chart V) (S : Set X) (h : S ⊆ i.val.baseSet)

abbrev cModel (h : S ⊆ i.val.baseSet) := modelOn V i S (line V O ℤ) h

lemma eval_right (h : S ⊆ i.val.baseSet) (d : Split.{w} V.rank)
    (a : Cochain (baseLine V O S) 0) (b : relC V O V.rank)
    (hb : ((cModel V O i S h).equiv V.rank (restrictTo V O (above V S) V.rank b)).val =
      rightN (baseLine V O S) d V.rank (Nat.zero_add _) a)
    (x : S) (z : chainAt (modelPair.{w} V.rank) V.rank) :
    functional (fiberPair V x.val) (Mx V O x.val) V.rank (readFiber V O x.val V.rank b)
        ((chainPush (toFiber V i S h x).hom).f V.rank z) =
      ThomProduct.val d z • a (zp (X := TopCat.of S) x) := by
  let M := Mx V O x.val
  let F := (functional (fiberPair V x.val) M V.rank (readFiber V O x.val V.rank b)).comp
    ((chainPush (toFiber V i S h x).hom).f V.rank).hom
  let G : chainAt (modelPair.{w} V.rank) V.rank →ₗ[ℤ] M :=
    BundleOrientation.asLinear {
      toFun := fun t => ThomProduct.val d t • a (zp (X := TopCat.of S) x)
      map_zero' := by simp [ThomProduct.val]
      map_add' := by
        intro t u
        simp [ThomProduct.val,add_smul] }
  suffices F = G from DFunLike.congr_fun this z
  apply functional_ext
  intro s
  unfold F
  rw [LinearMap.comp_apply, push_single, functional_single]
  change _ = ThomProduct.val d _ • a (zp (X := TopCat.of S) x)
  rw [ThomProduct.weight_proj]
  exact (congrFun hb (postcompose (atBase (X := TopCat.of S) x) s)).trans
    (rightAt (baseLine V O S) d a x s)

lemma image_smul (x : X) (k : ℤ) (z : H V x) :
    image V O ℤ x (k • z) = k • image V O ℤ x z := by
  change BundleOrientation.includeFiber ℤ _ (O.fiber x (k • z)) =
    k • BundleOrientation.includeFiber ℤ _ (O.fiber x z)
  rw [map_zsmul,map_zsmul]

lemma test_right (h : S ⊆ i.val.baseSet) (d : Split.{w} V.rank)
    (a : Cochain (baseLine V O S) 0) (b : relC V O V.rank)
    (hb : ((cModel V O i S h).equiv V.rank (restrictTo V O (above V S) V.rank b)).val =
      rightN (baseLine V O S) d V.rank (Nat.zero_add _) a)
    (x : S) :
    fiberTest V O e x.val b ↔ a (zp (X := TopCat.of S) x) = sectionValue V O e i S h d ⟨x⟩ := by
  let f := toFiber V i S h x
  rw [fiberTest_iff]
  have hc (z : kerAt (modelPair.{w} V.rank) V.rank) :
      image V O ℤ x.val ((e x.val).symm (cycleValue (ordinary ℤ ℤ (fiberPair V x.val))
        V.rank (kerMap (chainPush f.hom) V.rank z))) =
        ThomProduct.val d z.val • sectionValue V O e i S h d ⟨x⟩ := by
    rw [← kerMap_class, ← model_cycle d z, map_zsmul, map_zsmul, image_smul]
    rfl
  constructor
  · intro ht
    obtain ⟨z,hz⟩ := generatorCycle d
    have hh := (eval_right V O i S h d a b hb x z.val).symm.trans
      ((ht (kerMap (chainPush f.hom) V.rank z)).trans (hc z))
    rwa [hz,one_smul,one_smul] at hh
  · intro ha y
    let z := kerMap (chainPush f.inv) V.rank y
    have hy : kerMap (chainPush f.hom) V.rank z = y := by
      apply Subtype.ext
      let T := relativeFunctor (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ)
      have hf : chainPush f.inv ≫ chainPush f.hom = 𝟙 _ := by
        exact (T.map_comp f.inv f.hom).symm.trans ((congrArg T.map f.inv_hom_id).trans (T.map_id _))
      change (chainPush f.hom).f V.rank ((chainPush f.inv).f V.rank y.val) = y.val
      rw [← ModuleCat.comp_apply,← HomologicalComplex.comp_f]
      rw [hf]
      rfl
    rw [← hy,hc,← ha]
    exact eval_right V O i S h d a b hb x z.val

end ProductTest

section Local
open BCoverGrid ThomProductSpec
open Top03Specs.LocalSingular (vertex)
open P202Specs.SingularChains (Simplex)
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) (i : Chart V) (S : Set X) (h : S ⊆ i.val.baseSet)

lemma sectionCycle (h : S ⊆ i.val.baseSet) (he : ∀ y, LiftCompatible V y (e y))
    (d : Split.{w} V.rank) :
    ∃ a : cycles ℤ (base (TopCat.of S)) (baseLine V O S) 0,
      ∀ s, a.val.val s = sectionValue V O e i S h d ⟨vertex s 0⟩ := by
  let L := baseLine V O S
  let v := sectionValue V O e i S h d
  let a : RelativeCochain (base (TopCat.of S)) L 0 :=
    ⟨fun s => v ⟨vertex s 0⟩, fun _ hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩
  refine ⟨⟨a,LinearMap.mem_ker.mpr ?_⟩,fun _ => rfl⟩
  apply Subtype.ext
  funext s
  have ht (j : Fin 2) : (faceTransport L j s).symm (a.val (P202Specs.SingularChains.face j s)) =
      v ⟨vertex s 0⟩ := by
    apply (faceTransport L j s).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (parallel V O e i S h he d _ _ _).symm
  change coboundary L 0 a.val s = 0
  rw [Compare.coboundary_eval,Fin.sum_univ_two]
  simp only [ht]
  simp

lemma modelBoundary (h : S ⊆ i.val.baseSet) (n : ℕ) (b : patchC V O (above V S) n) :
    (cModel V O i S h).equiv n b ∈
        boundaries ℤ (localProd V S) (pulled (baseLine V O S) V.rank) n →
      patchBoundary V O (above V S) n b := by
  intro hb
  cases n with
  | zero =>
    change (cModel V O i S h).equiv 0 b = 0 at hb
    exact ⟨0,Submodule.zero_mem _,by rw [map_zero]; exact
      ((cModel V O i S h).equiv 0).injective (hb.trans (map_zero _).symm)⟩
  | succ n =>
    obtain ⟨c,hc⟩ := hb
    obtain ⟨d,rfl⟩ := ((cModel V O i S h).equiv n).surjective c
    obtain ⟨f,rfl⟩ := restrictTo_surj V O (above V S) n d
    refine ⟨_,⟨f,rfl⟩,?_⟩
    rw [restrictTo_d]
    apply ((cModel V O i S h).equiv _).injective
    rw [PatchModel.commutes]
    exact hc.symm

lemma local_right_iff (h : S ⊆ i.val.baseSet) (d : Split.{w} V.rank)
    (a : Cochain (baseLine V O S) 0) (b : patchC V O (above V S) V.rank)
    (hb : ((cModel V O i S h).equiv V.rank b).val =
      rightN (baseLine V O S) d V.rank (Nat.zero_add _) a) :
    good V O e (above V S) b ↔
      ∀ s, a s = sectionValue V O e i S h d ⟨vertex s 0⟩ := by
  obtain ⟨c,rfl⟩ := restrictTo_surj V O _ _ b
  rw [good_iff]
  constructor
  · intro hc s
    have hh := (test_right V O e i S h d a c hb (vertex s 0)).mp
      (hc (vertex s 0).val (vertex s 0).property)
    rw [← zero_simplex s]
    exact hh
  · intro ha x hx
    exact (test_right V O e i S h d a c hb ⟨x,hx⟩).mpr (ha _)


lemma localResult (h : S ⊆ i.val.baseSet) (he : ∀ y, LiftCompatible V y (e y)) :
    LocalResult V O e (above V S) := by
  let T := above V S
  let m := cModel V O i S h
  let L := baseLine V O S
  let K := pulled L V.rank
  obtain ⟨d⟩ := ThomProduct.splitting.{w} V.rank
  obtain ⟨a,ha⟩ := sectionCycle V O e i S h he d
  obtain ⟨E,hE⟩ := productN L d V.rank (Nat.zero_add _)
  obtain ⟨b,hb,hb'⟩ := hE a
  obtain ⟨c,hc⟩ := (m.equiv V.rank).surjective b.val
  have hex : LocalClass V O e T c := by
    constructor
    · apply (m.equiv _).injective
      unfold patchD
      rw [m.commutes,hc,map_zero]
      exact b.property
    · apply (local_right_iff V O e i S h d a.val.val c _).mpr ha
      exact (congrArg Subtype.val hc).trans hb
  have all (u : patchC V O T V.rank) (hu : LocalClass V O e T u) :
      m.equiv V.rank (u-c) ∈ boundaries ℤ (localProd V S) K V.rank := by
    let v : cycles ℤ (localProd V S) K V.rank :=
      ⟨m.equiv V.rank u, LinearMap.mem_ker.mpr (by
        rw [← m.commutes,show differential (coeff V O) (patch (punctured V) T) V.rank u = 0
          from hu.1,map_zero])⟩
    obtain ⟨w,hw⟩ := E.surjective (Submodule.Quotient.mk v)
    obtain ⟨a',rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨b',hb₁,hb₂⟩ := hE a'
    obtain ⟨c',hc'⟩ := (m.equiv V.rank).surjective b'.val
    have hu' : m.equiv V.rank (u-c') ∈ boundaries ℤ (localProd V S) K V.rank := by
      rw [map_sub,hc']
      have hm := (Submodule.Quotient.eq _).mp (hw.symm.trans hb₂)
      exact hm
    obtain ⟨l,hl,hl'⟩ := modelBoundary V O i S h _ _ hu'
    have hg := good_sub V O e T u c' hu.2 l hl hl'
    have han := (local_right_iff V O e i S h d a'.val.val c'
      ((congrArg Subtype.val hc').trans hb₁)).mp hg
    have haa : a' = a := Subtype.ext (Subtype.ext (funext fun s => (han s).trans (ha s).symm))
    rw [haa] at hw
    have hm := (Submodule.Quotient.eq _).mp (hw.symm.trans hb')
    rw [map_sub,hc]
    exact hm
  refine ⟨⟨c,hex⟩,fun u v hu hv => modelBoundary V O i S h _ _ ?_⟩
  have H := (boundaries ℤ (localProd V S) K V.rank).sub_mem (all u hu) (all v hv)
  rwa [← map_sub,sub_sub_sub_cancel_right] at H

theorem unique : uniqueType.{w} := by
  intro X _ V O hr e he
  classical
  let : LinearOrder (Chart V) := linearOrderOfSTO WellOrderingRel
  exact globalOfLocal V O e hr (fun i S h => localResult V O e i S h he)

end Local
section Natural
open DiskSpec LinearSignSpec P202Specs.LocalOrientation
open BundleOrientation (ext_gen send_gen on_paths)
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℝ X) (O : Orientation V) (W : VBundle ℝ Y) (D : Orientation W)
    (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (hr : V.rank = W.rank)

def changeDegree {n m : ℕ} (eq : n = m) : E n ≃L[ℝ] E m := by
  subst m
  exact ContinuousLinearEquiv.refl _ _

def regrade (P : Pair.{0}) {n m : ℕ} (h : n = m) :
    relativeHomology ℤ ℤ P n ≃ₗ[ℤ] relativeHomology ℤ ℤ P m := by
  subst m
  exact LinearEquiv.refl _ _

lemma regrade_apply (P : Pair.{0}) {n m : ℕ} (h : n = m) (z : relativeHomology ℤ ℤ P n) :
    regrade P h z = cast (congrArg (fun k : ℕ => ↥(relativeHomology ℤ ℤ P k)) h) z := by
  subst m
  rfl

def pointIso (x : X) : localPair (V.E x) 0 ≅ localPair (W.E (f x)) 0 where
  hom := induced (a x)
  inv := induced (a x).symm
  hom_inv_id := by apply PairMap.ext; ext z; exact (a x).symm_apply_apply z
  inv_hom_id := by apply PairMap.ext; ext z; exact (a x).apply_symm_apply z

def forward (hr : V.rank = W.rank) (x : X) : H V x ≃ₗ[ℤ] H W (f x) :=
  ((relativeHomologyFunctor ℤ ℤ V.rank).mapIso (pointIso V W f a x)).toLinearEquiv.trans
    (regrade _ hr)

lemma forward_eq (hr : V.rank = W.rank) (x : X) (z : H V x) :
    forward V W f a hr x z = homologyMap V W f a hr x z :=
  regrade_apply _ hr _

lemma sign_on_frames {n m : ℕ} {A B : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace B] [AddCommGroup B] [Module ℝ B] (eq : n = m)
    (b : E n ≃L[ℝ] A) (c : E m ≃L[ℝ] B) (u : A ≃L[ℝ] B)
    (z : relativeHomology ℤ ℤ (localPair A 0) n)
    (t : relativeHomology ℤ ℤ (localPair B 0) m)
    (hz : Oriented ℤ b 1 z) (ht : Oriented ℤ c 1 t) :
    regrade _ eq ((relativeHomologyFunctor ℤ ℤ n).map (induced u) z) =
      sign ((b.trans u).trans ((changeDegree eq).trans c).symm) • t := by
  subst m
  have H := DLinearSign.action ℤ _ _ _ b c u 1 1 z t hz ht
  rw [Units.val_one,one_mul,one_mul] at H
  exact H

variable (i : Chart V) (j : Chart W)
abbrev common := i.val.baseSet ∩ f ⁻¹' j.val.baseSet

def frameChange (hr : V.rank = W.rank) (x : common V W f i j) : E V.rank ≃L[ℝ] E V.rank :=
  ((frame V i x.val x.property.1).trans (a x.val)).trans
    ((changeDegree hr).trans (frame W j (f x.val) x.property.2)).symm

include h in
lemma continuous_sign (hr : V.rank = W.rank) :
    Continuous (fun x => sign (frameChange V W f a i j hr x)) := by
  rw [← continuousOn_univ]
  apply BOrientation.sign_cont
  rw [continuousOn_clm_apply]
  intro v
  let := i.property
  let := j.property
  let S := common V W f i j
  let c : S → V.Total := fun x => ⟨x.val,frame V i x.val x.property.1 v⟩
  have hc : Continuous c := by
    have H := i.val.continuousOn_symm_prodMk_left (v := model V v)
    refine (H.comp_continuous continuous_subtype_val (fun x : S => x.property.1)).congr ?_
    intro x
    exact i.val.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) x.val x.property.1 _
  have hj := j.val.continuousOn.comp_continuous (h.comp hc)
    (fun x : S => j.val.mem_source.mpr x.property.2)
  exact ((changeDegree hr).symm.continuous.comp
    ((model W).symm.continuous.comp hj.snd)).continuousOn

include h in
lemma orientIso (hr : V.rank = W.rank) :
    ∃ η : O.system ≅ pullback (TopCat.ofHom f) D.system,
      ∀ x z, η.hom.app ⟨x⟩ (O.fiber x z) = D.fiber (f x) (homologyMap V W f a hr x z) := by
  let L := pullback (TopCat.ofHom f) D.system
  let b (x : FundamentalGroupoid X) :=
    ((O.fiber x.as).symm.trans (forward V W f a hr x.as)).trans (D.fiber (f x.as))
  have hb (x z) : b ⟨x⟩ (O.fiber x z) = D.fiber (f x) (forward V W f a hr x z) := by
    simp only [b,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  refine ⟨NatIso.ofComponents (F := O.system) (G := L) (fun x => (b x).toModuleIso) ?_,
    fun x z => (hb x z).trans (congrArg _ (forward_eq V W f a hr x z))⟩
  apply on_paths
  · intro x
    simp
  · intro x y z p q hp hq
    rw [O.system.map_comp,L.map_comp,Category.assoc,hq,← Category.assoc,hp,Category.assoc]
  intro t
  let i := BOrientation.center V t
  let j := BOrientation.center W (f t)
  let S := common V W f i j
  have hs : IsOpen S := i.val.open_baseSet.inter (j.val.open_baseSet.preimage f.continuous)
  have ht : t ∈ S := ⟨BOrientation.mem V _,BOrientation.mem W _⟩
  let g := fun x : S => sign (frameChange V W f a i j hr x)
  have hg : Continuous g := continuous_sign V W f a h i j hr
  let k := g ⟨t,ht⟩
  let U := Subtype.val '' (g ⁻¹' {k})
  have hu : IsOpen U := hs.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage hg)
  have hsub : U ⊆ S := fun _ ⟨x,_,hx⟩ => hx ▸ x.property
  have hk (x : X) (hx : x ∈ U) : g ⟨x,hsub hx⟩ = k := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact hv
  let l (x : X) (hx : x ∈ U) := frame V i x (hsub hx).1
  let m (x : X) (hx : x ∈ U) := frame W j (f x) (hsub hx).2
  have hm (x : X) (hx : x ∈ U) :
      forward V W f a hr x (BOrientation.gen V (l x hx)) =
        k • BOrientation.gen W (m x hx) := by
    rw [← hk x hx]
    exact sign_on_frames hr _ _ (a x) _ _ (BOrientation.oriented V (l x hx))
      (BOrientation.oriented W (m x hx))
  refine ⟨U,hu,⟨⟨t,ht⟩,rfl,rfl⟩,?_⟩
  intro x y p hp
  have hx : x ∈ U := by simpa using hp 0
  have hy : y ∈ U := by simpa using hp 1
  have ho := O.chart i p (hsub hx).1 (hsub hy).1 (fun t => (hsub (hp t)).1)
    _ _ (BOrientation.oriented V (l x hx)) (BOrientation.oriented V (l y hy))
  have hd := D.chart j (p.map f.continuous) (hsub hx).2 (hsub hy).2 (fun t => (hsub (hp t)).2)
    _ _ (BOrientation.oriented W (m x hx)) (BOrientation.oriented W (m y hy))
  apply ModuleCat.hom_ext
  apply ext_gen (send_gen (O.fiber x) (((BOrientation.fiber V x).1 (l x hx)).choose_spec.1.2))
  change b ⟨y⟩ (O.system.map (FundamentalGroupoid.fromPath (.mk p))
    (O.fiber x (BOrientation.gen V (l x hx)))) =
    D.system.map (FundamentalGroupoid.fromPath (.mk (p.map f.continuous)))
      (b ⟨x⟩ (O.fiber x (BOrientation.gen V (l x hx))))
  rw [ho,hb,hb,hm y hy,hm x hx,map_zsmul,map_zsmul,map_zsmul,hd]

def totalIso (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (η : O.system ≅ pullback (TopCat.ofHom f) D.system) :
    coeff V O ≅ pullback (totalMap V W f a h).map (coeff W D) :=
  let g := CategoryTheory.Functor.isoWhiskerRight η
    (ModuleCat.extendScalars (Int.castRingHom ℤ))
  NatIso.ofComponents (fun p => g.app ⟨p.as.1⟩) (by
    rintro x y ⟨p⟩
    exact g.hom.naturality (FundamentalGroupoid.fromPath
      (.mk (p.map (projection V).hom.continuous))))

lemma totalIso_image (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (hr : V.rank = W.rank)
    (η : O.system ≅ pullback (TopCat.ofHom f) D.system)
    (hη : ∀ x z, η.hom.app ⟨x⟩ (O.fiber x z) =
      D.fiber (f x) (homologyMap V W f a hr x z))
    (p : V.Total) (z : H V p.1) :
    (totalIso V O W D f a h η).hom.app ⟨p⟩ (image V O ℤ p.1 z) =
      image W D ℤ (f p.1) (homologyMap V W f a hr p.1 z) :=
  congrArg (BundleOrientation.includeFiber ℤ (D.system.obj ⟨f p.1⟩)) (hη p.1 z)

end Natural
section Pull
open BundleOrientation (project)
open Top03Specs.LocalSingular (postcompose)
open P202Specs.SingularChains (Simplex)
open P202Specs.LocalOrientation
open LinearSignSpec
attribute [-instance] AddCommGroup.toIntModule
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (V : VBundle ℝ X) (O : Orientation V) (W : VBundle ℝ Y) (D : Orientation W)
    (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (η : O.system ≅ pullback (TopCat.ofHom f) D.system)

def backward (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (η : O.system ≅ pullback (TopCat.ofHom f) D.system) (n : ℕ) :=
  relativePull (totalMap V W f a h) (L := coeff V O) (K := coeff W D)
    (totalIso V O W D f a h η).inv n

def atZero (h : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
    (η : O.system ≅ pullback (TopCat.ofHom f) D.system)
    (x : X) : Mx V O x ≅ Mx W D (f x) :=
  (totalIso V O W D f a h η).app ⟨⟨x,0⟩⟩

lemma pull_eval (n : ℕ) (b : relC W D n) (x : X) (z : chainAt (fiberPair V x) n) :
    functional (fiberPair V x) (Mx V O x) n
      (readFiber V O x n (backward V O W D f a h η n b)) z =
    (atZero V O W D f a h η x).inv
      (functional (fiberPair W (f x)) (Mx W D (f x)) n (readFiber W D (f x) n b)
        ((chainPush (onFiber V W x (f x) (a x))).f n z)) := by
  let A := functional (fiberPair V x) (Mx V O x) n
    (readFiber V O x n (backward V O W D f a h η n b))
  let B := (atZero V O W D f a h η x).inv.hom.comp
    ((functional (fiberPair W (f x)) (Mx W D (f x)) n (readFiber W D (f x) n b)).comp
      ((chainPush (onFiber V W x (f x) (a x))).f n).hom)
  suffices A = B from DFunLike.congr_fun this z
  apply functional_ext
  intro s
  unfold A B
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_single,functional_single,functional_single]
  rfl

abbrev smallH (x : X) (n : ℕ) := relativeHomology ℤ ℤ (localPair (V.E x) 0) n
abbrev largeH (x : X) (n : ℕ) := relativeHomology ℤ ℤ (fiberPair V x) n

lemma natural_eval (x : X) (n m : ℕ) (hr : n = m)
    (e : smallH V x n ≃ₗ[ℤ] largeH V x n)
    (d : smallH W (f x) m ≃ₗ[ℤ] largeH W (f x) m)
    (he : liftCompatAt V x n e) (hd : liftCompatAt W (f x) m d)
    (I : smallH V x n → Mx V O x) (J : smallH W (f x) m → Mx W D (f x))
    (hc : ∀ u, (atZero V O W D f a h η x).hom (I u) =
      J (regrade _ hr ((relativeHomologyFunctor ℤ ℤ n).map (induced (a x)) u)))
    (b : relC W D m)
    (hb : ∀ z : kerAt (fiberPair W (f x)) m,
      functional _ _ _ (readFiber W D (f x) m b) z.val =
        J (d.symm (cycleValue _ _ z))) (z : kerAt (fiberPair V x) n) :
    functional _ _ _ (readFiber V O x n (cast (congrArg (relC V O) hr.symm)
      (backward V O W D f a h η m b))) z.val =
        I (e.symm (cycleValue _ _ z)) := by
  subst m
  rw [cast_eq,pull_eval]
  let t := onFiber V W x (f x) (a x)
  change (atZero V O W D f a h η x).inv
    (functional _ _ _ (readFiber W D (f x) n b) (kerMap (chainPush t) n z).val) = _
  rw [hb,← kerMap_class]
  have heq := liftSquare V W x (f x) (a x) n e d he hd
    (e.symm (cycleValue _ _ z))
  rw [LinearEquiv.apply_symm_apply] at heq
  apply (atZero V O W D f a h η x).toLinearEquiv.injective
  rw [Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply,Iso.toLinearEquiv_apply,hc]
  exact congrArg J (d.symm_apply_eq.mpr heq)

lemma pull_closed (n m : ℕ) (hr : n = m) (b : cycles ℤ (punctured W) (coeff W D) m) :
    cast (congrArg (relC V O) hr.symm) (backward V O W D f a h η m b.val) ∈
      cycles ℤ (punctured V) (coeff V O) n := by
  subst m
  rw [cast_eq]
  apply LinearMap.mem_ker.mpr
  unfold backward
  rw [(((Compare.pairs (punctured V) (coeff V O) n).2
    (B := coeff W D) (totalMap V W f a h)).2 (totalIso V O W D f a h η).inv).1,
    LinearMap.mem_ker.mp b.property,map_zero]

theorem natural : naturalType.{w} := by
  intro X Y _ _ V O W D f a h hr _
  obtain ⟨η,hη⟩ := orientIso V O W D f a h hr
  have hθ := totalIso_image V O W D f a h hr η hη
  refine ⟨η,hη,totalIso V O W D f a h η,hθ,?_⟩
  intro e d he hd b hb
  let c : cycles ℤ (punctured V) (coeff V O) V.rank :=
    ⟨_,pull_closed V O W D f a h η _ _ hr b⟩
  refine ⟨c,rfl,(normalized_iff V O e c).mpr ?_⟩
  intro x
  apply (fiberTest_iff V O e x c.val).mpr
  have hy := (normalized_iff W D d b).mp hb (f x)
  refine natural_eval V O W D f a h η x V.rank W.rank hr (e x) (d (f x))
    (he x) (hd (f x)) (image V O ℤ x) (image W D ℤ (f x)) ?_ b.val
    ((fiberTest_iff W D d (f x) b.val).mp hy)
  intro u
  rw [regrade_apply]
  exact hθ ⟨x,0⟩ u

end Pull

section Canonical
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
def canonicalLift : Lift V := fun x => (BundleOrientation.bridge V x).1.choose

lemma canonical_unique (hr : 0 < V.rank) :
    ∃! c, normalized V O (canonicalLift V) c :=
  unique V O hr (canonicalLift V) (fun x => (BundleOrientation.bridge V x).1.choose_spec)

def thomClass (hr : 0 < V.rank) : group V O := (canonical_unique V O hr).exists.choose

lemma normalized_thomClass (hr : 0 < V.rank) (e : Lift V)
    (he : ∀ x, LiftCompatible V x (e x)) : normalized V O e (thomClass V O hr) := by
  have h : e = canonicalLift V := funext (fun x => lift_unique V x (he x)
    (BundleOrientation.bridge V x).1.choose_spec)
  rw [h]
  exact (canonical_unique V O hr).exists.choose_spec
end Canonical
end JointTopology.ThomClass
