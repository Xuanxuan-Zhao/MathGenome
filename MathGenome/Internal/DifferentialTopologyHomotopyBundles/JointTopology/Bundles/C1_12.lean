import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPlane
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineSpaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAxes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass
noncomputable section
namespace JointTopology.Bundles.LineClass
open LineSpaces P202.Cellular Operations FrameEquivalence Frames JointTopology.Homotopy
open CategoryTheory P202Specs.CohomologyPairs
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

theorem linePlanes_conditional : linePlanesType :=
  ⟨Plane.groups, Plane.line, Plane.correspondence, Plane.frames, Plane.right,
    Plane.isos, Plane.pullback⟩

variable {K R X Y Z : Type} [RCLike K] [CommRing R] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {q : ℤ}

lemma homRank (V W : VBundle K X) (v : V.rank = 1) (w : W.rank = 1) :
    (V.hom W).rank = 1 := by
  change Module.finrank K (V.F →L[K] W.F) = 1
  rw [← (LinearMap.toContinuousLinearMap : (V.F →ₗ[K] W.F) ≃ₗ[K] _).finrank_eq,
    Module.finrank_linearMap]
  exact (congrArg₂ (· * ·) v w).trans (one_mul _)

lemma scalarRank : (VBundle.scalar K X).rank = 1 := Module.finrank_self K

/-- Use the orthonormal frame bundle to realize a line as a pullback. -/
lemma reprLine [CWStructure X] (V : VBundle K X) (h : V.rank = 1) :
    ∃ (T : VBundle K (LineSpaces.Infinite K)), Taut T ∧ ∃ f : C(X,LineSpaces.Infinite K),
      Nonempty (V.Iso (T.pullback f)) := by
  let := CWParacompact.base X
  obtain ⟨m⟩ := exists_bundleMetric V ⟨X,fun x => (tr V x).baseSet,
    paracompactNumerable _ (fun x => (tr V x).open_baseSet)
      (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨tr V x,inferInstance,rfl⟩⟩
  obtain ⟨B,_,_,L,_⟩ := (frameEquivalence K).2 V |>.2 m
  have aux (n : ℕ) (hn : n = 1) {E : Type} [TopologicalSpace E]
      (D : Specs.Geo0702.Core.Principal.PrincipalBundle (isometryGroup K n) X E)
      (J : Link (isometryGroup K n).subtype D V (some m)) :
      ∃ (T : VBundle K (LineSpaces.Infinite K)), Taut T ∧ ∃ f : C(X,LineSpaces.Infinite K),
        Nonempty (V.Iso (T.pullback f)) := by
    subst n
    obtain ⟨P,hp,ha,_,u⟩ := Grass.Models.models.{0}.2.2.2.2.2.2.1 K 1 le_rfl
    obtain ⟨f,⟨i⟩⟩ := (u.1 X).2 D
    have C := ((frameEquivalence K).1 1).2
    obtain ⟨T,l,hl,⟨A⟩⟩ := C.1 P
    cases l with
    | none => contradiction
    | some t =>
      obtain ⟨l,hl,_,M,_⟩ := (C.2 rfl A).2.2 f
      obtain ⟨e,_⟩ := (C.2 rfl J).2.1 hl M
      exact ⟨T,⟨P,hp,ha,t,⟨A⟩⟩,f,⟨(e i).toIso⟩⟩
  exact aux _ h B L

lemma pullComp (f : C(X,Y)) (g : C(Y,Z)) (a : H R q Z) :
    pull f (pull g a) = pull (g.comp f) a := by
  let F := ordinaryCohomologyFunctor R R q
  exact congrArg (fun m : F.obj (Opposite.op (TopCat.of Z)) ⟶ F.obj (Opposite.op (TopCat.of X)) =>
    m.hom a) (F.map_comp (TopCat.ofHom g).op (TopCat.ofHom f).op).symm

lemma pullId (a : H R q X) : pull (ContinuousMap.id X) a = a := by
  let F := ordinaryCohomologyFunctor R R q
  exact congrArg (fun m : F.obj (Opposite.op (TopCat.of X)) ⟶ F.obj (Opposite.op (TopCat.of X)) =>
    m.hom a) (F.map_id _)

lemma pullHtpy {f g : C(X,Y)} (h : f.Homotopic g) (a : H R q Y) :
    pull f a = pull g a := by
  obtain ⟨p⟩ := h
  unfold pull
  rw [(P202.CohomologyPairs.homotopy_invariant R R).1
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) p q]

open Filter Topology
/-- Continuity of a family of operators can be tested on local sections. -/
lemma continuousHom (V W : VBundle K X) (b : Z → X) (hb : Continuous b)
    (l : ∀ z, V.E (b z) →L[K] W.E (b z))
    (he : ∀ z : Z, ∀ v : ∀ t, V.E (b t),
      ContinuousAt (fun t => (⟨b t,v t⟩ : V.Total)) z →
      ContinuousAt (fun t => (⟨b t,l t (v t)⟩ : W.Total)) z) :
    Continuous (fun t => (⟨b t,l t⟩ : (V.hom W).Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt,?_⟩
  change ContinuousAt (fun t => (show V.F →L[K] W.F from
    (tr (V.hom W) (b z) ⟨b t,l t⟩).2)) z
  rw [continuousAt_clm_apply]
  intro u
  let e := tr V (b z)
  let d := tr W (b z)
  have h : b z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have k : b z ∈ d.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let v := fun t => e.symm (b t) u
  have hv : ContinuousAt (fun t => (⟨b t,v t⟩ : V.Total)) z := by
    have hc := (e.continuousAt_symm_prodMk_left (v := u) h).comp hb.continuousAt
    apply hc.congr
    filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds h)] with t ht
    exact (e.mk_symm ht _).symm
  have hw := ((FiberBundle.continuousAt_totalSpace W.F _).mp (he z v hv)).2
  apply hw.congr
  filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds h),
    hb.continuousAt (d.open_baseSet.mem_nhds k)] with t ht kt
  have a := homEval V W (b z) (b t) ⟨ht,kt⟩ (l t) (v t)
  have eq : (e ⟨b t,v t⟩).2 = u :=
    (e.continuousLinearEquivAt K (b t) ht).apply_symm_apply u
  rw [show (tr V (b z) ⟨b t,v t⟩).2 = u from eq] at a
  exact a.symm

def conjugate {V W A B : VBundle K X} (i : V.Iso A) (j : W.Iso B) (x : X) :
    (V.hom W).E x ≃ₗ[K] (A.hom B).E x :=
  (LinearMap.toContinuousLinearMap : (V.E x →ₗ[K] W.E x) ≃ₗ[K] _).symm.trans
    (((i.equiv x).arrowCongr (j.equiv x)).trans LinearMap.toContinuousLinearMap)

def reverseIso {V W : VBundle K X} (i : V.Iso W) : W.Iso V :=
  ⟨fun x => (i.equiv x).symm, i.continuous_inv, i.continuous⟩

lemma conjCont {V W A B : VBundle K X} (i : V.Iso A) (j : W.Iso B) :
    Continuous fun p : (V.hom W).Total =>
      (⟨p.1,conjugate i j p.1 p.2⟩ : (A.hom B).Total) := by
  apply continuousHom A B _ (FiberBundle.continuous_proj _ _)
  intro z v hv
  have h := i.continuous_inv.continuousAt.comp hv
  have l : ContinuousAt (fun p : (V.hom W).Total =>
      (⟨p.1,p.2⟩ : (V.hom W).Total)) z := continuousAt_id
  exact j.continuous.continuousAt.comp (ContinuousAt.clm_bundle_apply
    (𝕜 := K) (F₁ := V.F) (F₂ := W.F) (E₁ := V.E) (E₂ := W.E)
    (b := fun p : (V.hom W).Total => p.1) (ϕ := fun p => p.2)
    (v := fun p => (i.equiv p.1).symm (v p)) l h)

def homIso {V W A B : VBundle K X} (i : V.Iso A) (j : W.Iso B) :
    (V.hom W).Iso (A.hom B) :=
  ⟨conjugate i j,conjCont i j,conjCont (reverseIso i) (reverseIso j)⟩

/-- Construct a bundle isomorphism from a fixed invertible matrix in local charts. -/
def chartIso (V W : VBundle K X) (e : ∀ x, V.E x ≃ₗ[K] W.E x)
    (L : V.F ≃ₗ[K] W.F)
    (he : ∀ x (p : V.Total), p.1 ∈ (tr V x).baseSet → p.1 ∈ (tr W x).baseSet →
      (tr W x ⟨p.1,e p.1 p.2⟩).2 = L (tr V x p).2) : V.Iso W where
  equiv := e
  continuous := viaCharts V W _ (fun _ => rfl) L L.toContinuousLinearEquiv.continuous he
  continuous_inv := by
    apply viaCharts W V _ (fun _ => rfl) L.symm L.symm.toContinuousLinearEquiv.continuous
    intro x p hp h
    apply L.injective
    rw [L.apply_symm_apply]
    have a := he x ⟨p.1,(e p.1).symm p.2⟩ h hp
    simp only [LinearEquiv.apply_symm_apply] at a
    exact a.symm

def constIso (V : VBundle K X) (h : V.rank = 1) (x : X) (Y : Type) [TopologicalSpace Y] :
    (V.pullback (ContinuousMap.const Y x)).Iso (VBundle.scalar K Y) := by
  let L := LinearEquiv.ofFinrankEq V.F K (h.trans (Module.finrank_self K).symm)
  exact chartIso (V.pullback (ContinuousMap.const Y x)) (VBundle.scalar K Y) (fun _ => (VectorBundle.continuousLinearEquivAt K V.F V.E x).toLinearEquiv.trans L)
    L (by intros; rfl)

def unitIso (V : VBundle K X) : V.Iso ((VBundle.scalar K X).hom V) := by
  apply chartIso V ((VBundle.scalar K X).hom V) (fun x => ContinuousLinearMap.toSpanSingletonLE K K (V.E x))
    (ContinuousLinearMap.toSpanSingletonLE K K V.F)
  intro x p hp h
  apply ContinuousLinearMap.ext
  intro u
  apply (homEval (VBundle.scalar K X) V x p.1 h
    (ContinuousLinearMap.toSpanSingleton K p.2) u).trans
  let r : K := u
  exact map_smul ((tr V x).continuousLinearEquivAt K p.1 hp) r p.2

def scalarEnd (E : Type) [AddCommGroup E] [Module K E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul K E] [T2Space E] [FiniteDimensional K E]
    (h : Module.finrank K E = 1) : K ≃ₗ[K] (E →L[K] E) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (h.symm ▸ Nat.zero_lt_one : 0 < Module.finrank K E)
  let l := LinearMap.toSpanSingleton K (E →L[K] E) (ContinuousLinearMap.id K E)
  refine LinearEquiv.ofInjectiveOfFinrankEq l ?_ ?_
  · intro a b he
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    exact (smul_left_injective K hv) (congrArg (fun f : E →L[K] E => f v) he)
  · rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[K] E) ≃ₗ[K] _).finrank_eq,
      Module.finrank_linearMap, h, one_mul, Module.finrank_self]

def diagonalIso (V : VBundle K X) (h : V.rank = 1) :
    (VBundle.scalar K X).Iso (V.hom V) := by
  apply chartIso (VBundle.scalar K X) (V.hom V) (fun x => scalarEnd (K := K) (V.E x)
    ((VectorBundle.finrank_eq K V.F V.E x).trans h)) (scalarEnd (K := K) V.F h)
  intro x p _ hp
  change p.1 ∈ (tr V x).baseSet ∩ (tr V x).baseSet at hp
  have hm := hp.1
  let r : K := p.2
  change (show V.F →L[K] V.F from (tr (V.hom V) x ⟨p.1,r • ContinuousLinearMap.id K (V.E p.1)⟩).2) = r • ContinuousLinearMap.id K V.F
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := ((tr V x).continuousLinearEquivAt K p.1 hm).surjective u
  apply (homEval V V x p.1 hp (r • ContinuousLinearMap.id K _) v).trans
  exact map_smul ((tr V x).continuousLinearEquivAt K p.1 hm) r v

def homPull (V W : VBundle K X) (f : C(Y,X)) :
    ((V.hom W).pullback f).Iso ((V.pullback f).hom (W.pullback f)) := by
  apply chartIso ((V.hom W).pullback f) ((V.pullback f).hom (W.pullback f)) (fun _ => LinearEquiv.refl K _) (LinearEquiv.refl K _)
  intro x p _ hp
  change p.1 ∈ (tr (V.pullback f) x).baseSet ∩ (tr (W.pullback f) x).baseSet at hp
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := ((tr V (f x)).continuousLinearEquivAt K (f p.1) hp.1).surjective u
  exact (homEval (V.pullback f) (W.pullback f) x p.1 hp p.2 v).trans
    (homEval V W (f x) (f p.1) ⟨hp.1,hp.2⟩ p.2 v).symm

section Operation
variable {a : H R q (LineSpaces.Infinite K)} {c : Classifier K R q} (hc : Classifies a c)
  [CWStructure X] [CWStructure Y]

include hc in
lemma respects (V W : VBundle K X) (v : V.rank = 1) (w : W.rank = 1) (e : V.Iso W) :
    c V v = c W w := ((hc.2.2 V v).1 W w).mpr ⟨e⟩

include hc in
lemma allPulls (b : H R q X) : ∃ f : C(X,LineSpaces.Infinite K), pull f a = b := by
  obtain ⟨V,v,rfl⟩ := hc.2.1 b
  obtain ⟨T,t,f,i⟩ := reprLine V v
  exact ⟨f,((hc.2.2 V v).2.2 T t f i).symm⟩

def representative (b : H R q X) := (hc.2.1 b).choose

lemma repRank (b : H R q X) : (representative hc b).rank = 1 :=
  (hc.2.1 b).choose_spec.choose

lemma repEq (b : H R q X) : c (representative hc b) (repRank hc b) = b :=
  (hc.2.1 b).choose_spec.choose_spec

/-- The class of Hom on representatives. The next two lemmas prove independence
of representatives and naturality. -/
def diffClass (b d : H R q X) : H R q X :=
  c ((representative hc b).hom (representative hc d)) (homRank _ _ (repRank hc b) (repRank hc d))

lemma diffEq (V W : VBundle K X) (v : V.rank = 1) (w : W.rank = 1) :
    diffClass hc (c V v) (c W w) = c (V.hom W) (homRank V W v w) := by
  have i (A : VBundle K X) (h : A.rank = 1) :=
    ((hc.2.2 _ (repRank hc (c A h))).1 A h).mp (repEq hc (c A h))
  exact respects hc _ _ _ _ (homIso (i V v).some (i W w).some)

lemma diffNat (f : C(Y,X)) (b d : H R q X) :
    pull f (diffClass hc b d) = diffClass hc (pull f b) (pull f d) := by
  obtain ⟨V,v,rfl⟩ := hc.2.1 b
  obtain ⟨W,w,rfl⟩ := hc.2.1 d
  rw [diffEq, ← (hc.2.2 V v).2.1 f, ← (hc.2.2 W w).2.1 f, diffEq,
    ← (hc.2.2 (V.hom W) (homRank V W v w)).2.1 f]
  exact respects hc _ _ _ _ (homPull V W f)

include hc in
lemma scalarZero [Nonempty X] : c (VBundle.scalar K X) scalarRank = 0 := by
  obtain ⟨V,v,h⟩ := hc.2.1 (0 : H R q X)
  let x := Classical.arbitrary X
  let f := ContinuousMap.const X x
  refine (respects hc (V.pullback f) _ v scalarRank (constIso V v x X)).symm.trans ?_
  refine ((hc.2.2 V v).2.1 f).trans ?_
  rw [h]
  exact map_zero _

include hc in
lemma constantZero [Nonempty X] (y : Y) (b : H R q Y) :
    pull (ContinuousMap.const X y) b = 0 := by
  obtain ⟨V,v,rfl⟩ := hc.2.1 b
  rw [← (hc.2.2 V v).2.1]
  exact (respects hc (V.pullback (ContinuousMap.const X y)) _ v scalarRank (constIso V v y X)).trans (scalarZero hc)

lemma diffZero [Nonempty X] (b : H R q X) : diffClass hc 0 b = b := by
  obtain ⟨V,v,rfl⟩ := hc.2.1 b
  rw [← scalarZero hc, diffEq]
  exact (respects hc _ _ v _ (unitIso V)).symm

lemma diffSelf [Nonempty X] (b : H R q X) : diffClass hc b b = 0 := by
  obtain ⟨V,v,rfl⟩ := hc.2.1 b
  rw [diffEq]
  exact (respects hc _ _ scalarRank _ (diagonalIso V v)).symm.trans (scalarZero hc)

/-- In the bundle library the tensor product is Hom from the dual. -/
lemma lawsOfDiff (h : ∀ {Z : Type} [TopologicalSpace Z] [CWStructure Z] (b d : H R q Z),
    diffClass hc b d = d - b) : AdditiveLaws c := by
  intro Z _ _ V v
  have d := homRank V (VBundle.scalar K Z) v scalarRank
  have s : c (VBundle.scalar K Z) scalarRank = 0 := by
    have e := h (c (VBundle.scalar K Z) scalarRank) (c (VBundle.scalar K Z) scalarRank)
    rw [diffEq, sub_self] at e
    exact (respects hc _ _ scalarRank _ (unitIso (VBundle.scalar K Z))).trans e
  have inv : c V.dual d = -c V v := by
    have e := h (c V v) (c (VBundle.scalar K Z) scalarRank)
    rw [diffEq, s, zero_sub] at e
    exact e
  refine ⟨fun W w => ⟨homRank _ _ d w,?_⟩,d,inv⟩
  have e := h (c V.dual d) (c W w)
  rw [diffEq, inv, sub_neg_eq_add, add_comm] at e
  exact e
end Operation

open private JointTopology.Bundles.Comparison.degreeBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9

lemma approximation (X : Type) [TopologicalSpace X] :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CWStructure W) (p : C(W,X)),
      HPi.Spec.weakEquivalence p := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak X
  obtain ⟨_,_,_,_,_,_,W,t,s,_,p,_,_,_,hp⟩ := C2_2.absolute (HCG.K X) 1 (.inl rfl)
  let f : C(HCG.K X,X) := ⟨_,hc⟩
  exact ⟨W,t,s,f.comp p,(HWeakLaws.twoOfThree p f).1 hp hw⟩

lemma liftMap [CWStructure X] (p : C(Y,Z)) (hp : HPi.Spec.weakEquivalence p) (f : C(X,Z)) :
    ∃ g : C(X,Y), (p.comp g).Homotopic f := by
  obtain ⟨F,hF,rep⟩ := HWeakLift.free p hp X
  obtain ⟨u,hu⟩ := hF.2 (Quotient.mk _ f)
  obtain ⟨g,rfl⟩ := Quotient.exists_rep u
  exact ⟨g,Quotient.exact ((rep g).symm.trans hu)⟩

lemma weakBij (p : C(X,Y)) (hp : HPi.Spec.weakEquivalence p) (n : ℕ) :
    Function.Bijective (fun a : H R (n : ℤ) Y => pull p a) :=
  JointTopology.Bundles.Comparison.degreeBij (TopCat.ofHom p) (Comparison.weakChains p hp) R n

abbrev axisL (x : X) : C(X,X × X) := ⟨fun z => (z,x), by fun_prop⟩
abbrev axisR (x : X) : C(X,X × X) := ⟨fun z => (x,z), by fun_prop⟩

def Detect (R : Type) [CommRing R] (q : ℤ) (x : X) : Prop :=
  ∀ b d : H R q (X × X), pull (axisL x) b = pull (axisL x) d →
    pull (axisR x) b = pull (axisR x) d → b = d

lemma pullSub (f : C(X,Y)) (a b : H R q Y) :
    pull f (a - b) = pull f a - pull f b := map_sub _ _ _
lemma pullAdd (f : C(X,Y)) (a b : H R q Y) :
    pull f (a + b) = pull f a + pull f b := map_add _ _ _

section Product
variable {a : H R q (LineSpaces.Infinite K)} {c : Classifier K R q} (hc : Classifies a c)

/-- Take a CW approximation of the ordinary product. The class of Hom on this
approximation descends through the cohomology isomorphism. Every map from a CW
complex lifts up to homotopy, so this class computes the operation on every base. -/
lemma transportedDiff (n : ℕ) (hn : q = (n : ℤ)) :
    ∃ t : H R q (LineSpaces.Infinite K × LineSpaces.Infinite K),
      ∀ {W : Type} [TopologicalSpace W] [CWStructure W] (f : C(W,LineSpaces.Infinite K × LineSpaces.Infinite K)),
        pull f t = diffClass hc (pull (ContinuousMap.fst.comp f) a)
          (pull (ContinuousMap.snd.comp f) a) := by
  subst q
  obtain ⟨W,_,_,p,hp⟩ := approximation (LineSpaces.Infinite K × LineSpaces.Infinite K)
  obtain ⟨t,ht⟩ := (weakBij (R := R) p hp n).2
    (diffClass hc (pull (ContinuousMap.fst.comp p) a) (pull (ContinuousMap.snd.comp p) a))
  refine ⟨t,?_⟩
  intro Z _ _ f
  obtain ⟨g,hg⟩ := liftMap p hp f
  rw [← pullHtpy hg, ← pullComp, show pull p t = _ from ht, diffNat, pullComp, pullComp]
  exact congrArg₂ (diffClass hc) (pullHtpy ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hg) a)
    (pullHtpy ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hg) a)

include hc in
/-- The second axis gives the identity. The diagonal, where the endomorphism
line is trivial, then determines the sign on the first axis. -/
lemma lawsOfAxes [CWStructure (LineSpaces.Infinite K)] (x : LineSpaces.Infinite K)
    (det : Detect R q x) (n : ℕ) (hn : q = (n : ℤ)) : AdditiveLaws c := by
  let : Nonempty (LineSpaces.Infinite K) := ⟨x⟩
  obtain ⟨t,ht⟩ := transportedDiff hc n hn
  let b := diffClass hc a 0
  have eq : t = pull ContinuousMap.fst b + pull ContinuousMap.snd a := by
    apply det
    · rw [ht,pullAdd,pullComp,pullComp]
      change diffClass hc (pull (ContinuousMap.id _) a) (pull (ContinuousMap.const _ x) a) =
        pull (ContinuousMap.id _) b + pull (ContinuousMap.const _ x) a
      rw [pullId,pullId,constantZero hc,add_zero]
    · rw [ht,pullAdd,pullComp,pullComp]
      change diffClass hc (pull (ContinuousMap.const _ x) a) (pull (ContinuousMap.id _) a) =
        pull (ContinuousMap.const _ x) b + pull (ContinuousMap.id _) a
      rw [pullId,constantZero hc,constantZero hc,zero_add,diffZero]
  have neg : b = -a := by
    have e := ht (ContinuousMap.id _ |>.prodMk (ContinuousMap.id _))
    rw [eq,pullAdd,pullComp,pullComp] at e
    change pull (ContinuousMap.id _) b + pull (ContinuousMap.id _) a =
      diffClass hc (pull (ContinuousMap.id _) a) (pull (ContinuousMap.id _) a) at e
    rw [pullId,pullId,diffSelf] at e
    exact eq_neg_of_add_eq_zero_left e
  apply lawsOfDiff hc
  intro W _ _ u v
  obtain ⟨f,rfl⟩ := allPulls hc u
  obtain ⟨g,rfl⟩ := allPulls hc v
  have e := ht (f.prodMk g)
  rw [eq,neg,pullAdd,pullComp,pullComp] at e
  change pull f (-a) + pull g a = diffClass hc (pull f a) (pull g a) at e
  rw [← e,show pull f (-a) = -pull f a from map_neg _ _,add_comm,sub_eq_add_neg]
end Product

section RealAxes
open P202Specs.Topology P202.Topology
abbrev RP := LineSpaces.Infinite ℝ
abbrev F₂ := ZMod 2
abbrev RealModel [CWStructure RP] := HEM.Spec.Model (Multiplicative F₂) 0 RP

lemma vertex [CWStructure X] [Nonempty X] : ∃ x : X, x ∈ skeleton X 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨g,hg,_⟩ := diskIntoSkeleton 0 0 le_rfl (ContinuousMap.const _ x) (by
    intro z
    have hz := z.property
    rw [Metric.mem_sphere, Subsingleton.elim z.val 0, dist_self] at hz
    exact absurd hz zero_ne_one)
  let o : Disk 0 := ⟨0, by simp⟩
  exact ⟨g o,hg ⟨o,rfl⟩⟩

lemma pcOfWeak [PathConnectedSpace Y] (p : C(X,Y)) (hp : HPi.Spec.weakEquivalence p) :
    PathConnectedSpace X := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨u,_⟩ := hp.1.2 (ZerothHomotopy.mk y)
  obtain ⟨x,_⟩ := ZerothHomotopy.mk_surjective u
  refine ⟨⟨x⟩,fun a b => Quotient.exact (show ZerothHomotopy.mk a = ZerothHomotopy.mk b from ?_)⟩
  apply hp.1.1
  exact Quotient.sound (PathConnectedSpace.joined (p a) (p b))

lemma piInject {x : X} {y : Y} (p : PointedMap X Y x y)
    (hp : HPi.Spec.weakEquivalence p.map) : Function.Injective (higherInduced 0 p) := by
  obtain ⟨f,rfl⟩ := p
  exact (hp.2 0 x).1

lemma basedLift [CWStructure X] {x : X} (hx : x ∈ skeleton X 0) {w : Y} {z : Z}
    (p : PointedMap Y Z w z) (hp : HPi.Spec.weakEquivalence p.map) (f : PointedMap X Z x z) :
    ∃ g : PointedMap X Y x w, Nonempty (f.BasedHomotopy (p.comp g)) := by
  obtain ⟨A,hA⟩ := CellularApproximation.exists_vertexSubcomplex x hx
  have hx' : x ∈ A.carrier := hA.symm ▸ Set.mem_singleton x
  obtain ⟨g,hg,⟨H⟩⟩ := HWeakLift.lift p.map hp X A f.map (ContinuousMap.const _ w) (by
    intro a
    have he : a.val = x := Set.mem_singleton_iff.mp (hA ▸ a.property : a.val ∈ ({x} : Set X))
    exact p.point.trans (he.symm ▸ f.point.symm))
  exact ⟨⟨g,hg ⟨x,hx'⟩⟩,⟨⟨H.toHomotopy,fun t a ha => H.eq_fst t (hA.symm ▸ ha)⟩⟩⟩

variable [CWStructure RP] (M : RealModel)

lemma aspherical [CWStructure X] [ConnectedSpace X] {x : X} (hx : x ∈ skeleton X 0)
    (f g : PointedMap X RP x M.point) (he : higherInduced 0 f = higherInduced 0 g) :
    f.map.Homotopic g.map := by
  let := M.connected
  have eq : f.induced = g.induced := by
    ext u
    obtain ⟨v,rfl⟩ := (higherPiOneEquiv x).surjective u
    rw [← higherPiOneNaturality _ _ _ _ f, ← higherPiOneNaturality _ _ _ _ g, he]
  obtain ⟨H⟩ := C3_2.basedUnique hx (fun n => M.vanishes (n+1) (Nat.succ_ne_zero _)) f g eq
  exact ⟨H.toHomotopy⟩

/-- A based self-map of real projective space with nonzero action on π₁
is homotopic to the identity, hence cannot kill the universal class. -/
lemma selfZero (a : H F₂ 1 RP) (ha : a ≠ 0) (f : PointedMap RP RP M.point M.point)
    (hf : pull f.map a = 0) (u : HigherPi 1 RP M.point) : higherInduced 0 f u = 1 := by
  by_contra h
  have hu : u ≠ 1 := fun e => h (by rw [e,map_one])
  have uniq (v w : HigherPi 1 RP M.point) (hv : v ≠ 1) (hw : w ≠ 1) : v = w := by
    have tiny : ∀ b c : Multiplicative (ZMod 2), b ≠ 1 → c ≠ 1 → b = c := by decide
    apply M.label.injective
    exact tiny _ _ (fun e => hv (M.label.injective (e.trans (map_one M.label).symm)))
      (fun e => hw (M.label.injective (e.trans (map_one M.label).symm)))
  have e : higherInduced 0 f = higherInduced 0 (PointedMap.id M.point) := by
    rw [higherInduced_id]
    ext v
    change higherInduced 0 f v = v
    by_cases hv : v = 1
    · rw [hv,map_one]
    rw [uniq v u hv hu]
    exact uniq _ _ h hu
  let := M.connected
  have ht := aspherical M M.vertex f _ e
  exact ha ((pullId a).symm.trans ((pullHtpy ht a).symm.trans hf))

open private JointTopology.Bundles.BAxes.left JointTopology.Bundles.BAxes.right JointTopology.Bundles.BAxes.decomp from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAxes

/-- Work directly with cohomology over the field of two elements. Represent
the difference on a CW approximation by a map to real projective space. Its
action on π₁ vanishes on lifts of both axes, hence on the whole product group. -/
lemma realDetect (a : H F₂ 1 RP) (ha : a ≠ 0) {c : Classifier ℝ F₂ 1} (hc : Classifies a c) :
    Detect F₂ 1 M.point := by
  let := M.connected
  let := cw_pathConnectedSpace (X := RP)
  intro b d h k
  obtain ⟨W,_,_,p,hp⟩ := approximation (RP × RP)
  let := pcOfWeak p hp
  obtain ⟨w,hw⟩ := vertex (X := W)
  let x := M.point
  obtain ⟨P,H,_⟩ := C3_2.moveVertex hw p (PathConnectedSpace.somePath _ (x,x))
  have hP := (HWeakLaws.homotopyInvariant (show p.Homotopic P.map from ⟨H⟩)).mp hp
  apply (weakBij (R := F₂) P.map hP 1).1
  change pull P.map b = pull P.map d
  apply sub_eq_zero.mp
  rw [← pullSub]
  obtain ⟨f,hf⟩ := allPulls hc (pull P.map (b-d))
  obtain ⟨F,hF⟩ := C3_2.basedRepresentative (y := x) hw f
  have eq : pull F.map a = pull P.map (b-d) := (pullHtpy hF a).symm.trans hf
  have kill (i : PointedMap RP (RP × RP) x (x,x)) (hi : pull i.map b = pull i.map d)
      (v : HigherPi 1 RP x) : ∃ u, higherInduced 0 P u = higherInduced 0 i v ∧
        higherInduced 0 F u = 1 := by
    obtain ⟨g,hg⟩ := basedLift M.vertex P hP i
    have he := higherBasedHomotopy 0 _ _ _ _ i (P.comp g) hg
    refine ⟨higherInduced 0 g v,?_,?_⟩
    · rw [he,higherInduced_comp]; rfl
    have z : pull (F.comp g).map a = 0 := by
      change pull (F.map.comp g.map) a = 0
      rw [← pullComp,eq,pullComp]
      change pull (P.comp g).map (b-d) = 0
      rw [← pullHtpy (show i.map.Homotopic (P.comp g).map from ⟨hg.some.toHomotopy⟩),
        pullSub,hi,sub_self]
    have t := selfZero M a ha (F.comp g) z v
    rw [higherInduced_comp] at t
    exact t
  let C : PointedMap W RP w x := ⟨ContinuousMap.const W x,rfl⟩
  have zero : higherInduced 0 F = higherInduced 0 C := by
    ext u
    obtain ⟨v,t,ht⟩ := JointTopology.Bundles.BAxes.decomp 0 x x (higherInduced 0 P u)
    obtain ⟨l,hl,fl⟩ := kill (JointTopology.Bundles.BAxes.left x x) h v
    obtain ⟨r,hr,fr⟩ := kill (JointTopology.Bundles.BAxes.right x x) k t
    have eu : u = l*r := piInject P hP (by rw [map_mul,hl,hr]; exact ht)
    have ec : higherInduced 0 C u = 1 := by
      obtain ⟨z,rfl⟩ := cubeClass_surjective u
      rfl
    rw [ec,eu,map_mul,fl,fr,one_mul]
  rw [← eq,pullHtpy (aspherical M hw F C zero)]
  exact constantZero hc x a
end RealAxes

theorem realLines_conditional (h : realType) : realLinesType := by
  obtain ⟨w,c,hw,hc⟩ := h
  obtain ⟨S,⟨M⟩⟩ := LineSpaces.realEM
  let := S.cw
  have hn : w ≠ 0 := by
    intro e
    apply hw
    rw [e,map_zero]
  exact ⟨w,c,hw,hc,lawsOfAxes hc M.point (realDetect M w hn hc) 1 rfl⟩

theorem complexLines_conditional (h : complexType) : complexLinesType := by
  obtain ⟨a,c,⟨g,hg,ev⟩,hc⟩ := h
  obtain ⟨S,⟨M⟩⟩ := LineSpaces.complexEM
  let := S.cw
  let := M.connected
  let := P202.Topology.cw_pathConnectedSpace (X := LineSpaces.Infinite ℂ)
  have loops : BAxes.Spec.TrivialLoops (LineSpaces.Infinite ℂ) := by
    intro y
    obtain ⟨p⟩ := PathConnectedSpace.joined M.point y
    obtain ⟨E,_,_⟩ := (C1_3.existence.1 _ M.point y p 0).1
    have := M.vanishes 0 (by decide)
    exact E.surjective.subsingleton
  have det : Detect ℤ 2 M.point :=
    BAxes.axesTwo _ _ M.point M.point loops loops ℤ
  have laws : AdditiveLaws c := lawsOfAxes hc M.point det 2 rfl
  refine ⟨a,c,hc,laws,g,hg,ev,?_⟩
  intro _ T ht v
  obtain ⟨d,hd⟩ := (laws (T.pullback (incl ℂ)) v).2
  refine ⟨d,?_⟩
  have he := (hc.2.2 (T.pullback (incl ℂ)) v).2.2 T ht (incl ℂ)
    ⟨⟨fun _ => LinearEquiv.refl ℂ _,continuous_id,continuous_id⟩⟩
  rw [hd,he,map_neg,LinearMap.neg_apply]
  exact (congrArg Neg.neg ev).trans (neg_neg _)

end JointTopology.Bundles.LineClass

theorem _root_.«JointTopology».«Bundles».«LineClass».«complexLines» : _root_.«JointTopology».«Bundles».«LineClass».«complexLinesType» :=
  @_root_.«JointTopology».«Bundles».«LineClass».«complexLines_conditional» (@_root_.«JointTopology».«Bundles».«LineClass».«complex»)
theorem _root_.«JointTopology».«Bundles».«LineClass».«linePlanes» : _root_.«JointTopology».«Bundles».«LineClass».«linePlanesType» :=
  @_root_.«JointTopology».«Bundles».«LineClass».«linePlanes_conditional»
theorem _root_.«JointTopology».«Bundles».«LineClass».«realLines» : _root_.«JointTopology».«Bundles».«LineClass».«realLinesType» :=
  @_root_.«JointTopology».«Bundles».«LineClass».«realLines_conditional» (@_root_.«JointTopology».«Bundles».«LineClass».«real»)
