import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTorsionBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDivisibleBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerre
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.Topology
open P202.Homology.CellularDegrees.PositiveComparison
universe u v w
namespace JointTopology.Homotopy.C5_2
open HInfiniteSerre HInfiniteSerre.LayerComparison HFiberSystem.Spec HFiberWeak.Spec HReplacements.Spec
open private tensorComparison positive onZero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_4
open private rowBijective serreOfHurewicz from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreLayer
open private preserves from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open P202.Topology
open scoped unitInterval

private lemma cycles (S : Type*) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M]
    (X : TopCat.{u}) (n : ℕ) :
    IsZero ((complex S M X).homology (n+1)) ↔
      ∀ x : Chains M X (n+1), boundary S M X n x = 0 →
        ∃ y : Chains M X (n+2), boundary S M X (n+1) y = x := by
  rw [← exactAt_iff_isZero_homology, exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

private lemma sameBoundary (R : Type v) [CommRing R] (X : TopCat.{u}) (n : ℕ)
    (x : Chains R X (n+1)) : boundary R R X n x = boundary ℤ R X n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => rw [map_add, map_add, a, b]
  | single s r => rw [P202.SingularChains.boundary_single, P202.SingularChains.boundary_single]

private lemma ordinary (R : Type v) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    IsZero (C4_4.HSpace R X n) ↔ IsZero ((complex ℤ R X).homology n) :=
  ((complex ℤ R X).extendHomologyIso (degreeEmbedding 0) (j := n) (j' := n)
    (by change (0 : ℤ) + n = n; omega)).isZero_iff

/-- Positive reduced homology can be tested on ordinary chains with the
underlying additive group as coefficients. -/
private lemma reduce (R : Type v) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    IsZero (reducedHomology R R X ((n+1 : ℕ) : ℤ)) ↔
      IsZero ((complex ℤ R X).homology (n+1)) := by
  have := reducedToOrdinary_homology_isIso R R X n
  rw [(asIso (homologyMap (reducedToOrdinary R R X) ((n+1 : ℕ) : ℤ))).isZero_iff]
  refine ((complex R R X).extendHomologyIso (degreeEmbedding 0) (j := n+1)
    (j' := ((n+1 : ℕ) : ℤ)) (by change (0 : ℤ) + ↑(n+1) = _; omega)).isZero_iff.trans ?_
  rw [cycles, cycles]
  simp only [sameBoundary]

private lemma tensor (R : Type v) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    IsZero ((H R n).obj X) ↔ IsZero ((complex ℤ R X).homology n) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} ℤ) (ComplexShape.down ℕ) n).mapIso
    (tensorComparison R X)).isZero_iff

open C1_8.Spec in
private lemma shift {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B] [PathConnectedSpace E]
    (p : C(E,B)) (hp : C1_5.Spec.IsSerreFibration p)
    (triv : ∀ n (e : E), Subsingleton (HPi.Spec.positivePi n E e))
    (e : E) (simple : Subsingleton (HPi.Spec.positivePi 0 B (p e))) :
    PathConnectedSpace (F p e) ∧
      ∀ n, Nonempty (HPi.Spec.positivePi n (F p e) (pt p e) ≃*
        HPi.Spec.positivePi (n+1) B (p e)) := by
  obtain ⟨L,_,_,_,_,mul,sur,_,ker,_,last,_⟩ := C1_8.sequence p hp e
  constructor
  · have h : Function.Surjective (lastMap p e L) := fun a =>
      (last a).mpr (Subsingleton.elim _ _)
    exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk (pt p e)⟩,
      h.subsingleton⟩
  intro n
  let d : HPi.Spec.positivePi (n+1) B (p e) →* HPi.Spec.positivePi n (F p e) (pt p e) :=
    MonoidHom.mk' (delta p e L n) (mul n)
  have hi : ∀ a, d a = 1 → a = 1 := by
    intro a ha
    obtain ⟨z,rfl⟩ := (ker n a).mpr ha
    rw [show z = 1 from @Subsingleton.elim _ (triv (n+1) e) _ _, map_one]
  have inj : Function.Injective d := by
    intro a b hab
    exact div_eq_one.mp (hi (a/b) (by rw [map_div, hab, div_eq_one]))
  have onto : Function.Surjective d := fun a =>
    (sur n a).mpr (@Subsingleton.elim _ (triv n e) _ _)
  exact ⟨(MulEquiv.ofBijective d ⟨inj,onto⟩).symm⟩

private lemma approx (X : Type u) [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [PathConnectedSpace X] :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z) (z : Z) (g : C(Z,X)),
      z ∈ skeleton Z 0 ∧ ConnectedSpace Z ∧ HPi.Spec.weakEquivalence g := by
  obtain ⟨A,t,c,f,v,b,Z,tz,cz,i,g,hi,_,_,hg⟩ := C2_2.absolute X 1 (.inl rfl)
  obtain ⟨a,_⟩ := b.2 (ZerothHomotopy.mk (Classical.arbitrary X))
  have pc : PathConnectedSpace Z := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (i a)⟩,hg.1.1.subsingleton⟩
  refine ⟨Z,tz,cz,i a,g,?_,inferInstance,hg⟩
  have ha : a ∈ skeleton A 0 := by rw [v]; trivial
  rw [show skeleton A 0 = skeletonLT A 1 from skeletonIndexing 0] at ha
  rw [show skeleton Z 0 = skeletonLT Z 1 from skeletonIndexing 0]
  exact preserves hi 1 ha

/-- Transport the connecting isomorphisms to a vertex of a CW approximation. -/
private lemma fiberStep {A : Type v} [Group A] {r : ℕ}
    {B E : Type u} [TopologicalSpace B] [CWStructure B] [CompactlyGeneratedSpace B]
    [TopologicalSpace E] [CompactlyGeneratedSpace E] [PathConnectedSpace E]
    (M : HEM.Spec.Model A (r+1) B)
    (p : C(E,B)) (hp : C1_5.Spec.IsSerreFibration p)
    (triv : ∀ n (e : E), Subsingleton (HPi.Spec.positivePi n E e))
    (e : E) :
    PathConnectedSpace (HFiberWeak.Spec.Fiber p (p e)) ∧
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z)
      (g : C(Z,HFiberWeak.Spec.Fiber p (p e))), HPi.Spec.weakEquivalence g ∧ Nonempty (HEM.Spec.Model A r Z) := by
  have := M.connected
  have := cw_pathConnectedSpace (X := B)
  let path := PathConnectedSpace.somePath (p e) M.point
  obtain ⟨t,_⟩ := higherBasepointTransport 0 B _ _ path
  have simpB : Subsingleton (HPi.Spec.positivePi 0 B (p e)) := by
    have := M.vanishes 0 (by omega)
    exact t.injective.subsingleton
  obtain ⟨pc,sh⟩ := shift p hp triv e simpB
  obtain ⟨hc,hw⟩ := HCGMaps.weak (C1_8.Spec.F p e)
  have pc' : PathConnectedSpace (HFiberWeak.Spec.Fiber p (p e)) :=
    pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk (HCG.forgetK.symm (C1_8.Spec.pt p e))⟩, hw.1.1.subsingleton⟩
  obtain ⟨Z,tz,cz,z,g,hz,conn,w⟩ := approx (HFiberWeak.Spec.Fiber p (p e))
  have lab (n : ℕ) : Nonempty (HPi.Spec.positivePi n Z z ≃*
      HPi.Spec.positivePi (n+1) B M.point) := by
    obtain ⟨a,_⟩ := higherBasepointTransport n (C1_8.Spec.F p e) _ _
      (PathConnectedSpace.somePath (HCG.forgetK (g z)) (C1_8.Spec.pt p e))
    obtain ⟨b⟩ := sh n
    obtain ⟨c,_⟩ := higherBasepointTransport (n+1) B _ _ path
    exact ⟨(MulEquiv.ofBijective _ (w.2 n z)).trans
      ((MulEquiv.ofBijective _ (hw.2 n (g z))).trans (a.trans (b.trans c)))⟩
  obtain ⟨l⟩ := lab r
  refine ⟨pc',Z,tz,cz,g,w,⟨z,hz,conn,l.trans M.label,?_⟩⟩
  intro n hn
  have := M.vanishes (n+1) (by omega)
  exact (lab n).some.injective.subsingleton

private def identityOver (X : Fibration.{u}) : Fibration.{u} where
  E := X.B
  B := X.B
  s := ContinuousMap.id _
  serre := fun _ h _ eq => ⟨h,fun x => (eq x).symm,fun _ _ => rfl⟩

/-- Compare to the identity over the same base. All stalk maps are isomorphisms
by connectedness in degree zero and vanishing in higher degrees. -/
private lemma compare (R : Type v) [CommRing R] (X : Fibration.{u})
    (pc : ∀ b, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b))
    (zero : ∀ b n, IsZero ((H R (n+1)).obj (TopCat.of (HFiberWeak.Spec.Fiber X.s b))))
    (n : ℕ) (totalZero : IsZero (C4_4.HSpace R X.E n)) :
    IsZero (C4_4.HSpace R X.B n) := by
  obtain ⟨r,h⟩ := infiniteSerre.{u,v}
  obtain ⟨D,f,_,nat⟩ := h R
  let Y := identityOver X
  let g : Square X Y := ⟨X.s, ContinuousMap.id _, fun _ => rfl⟩
  obtain ⟨_,natur,cmp⟩ := nat g
  have bij : ∀ i q : ℕ, Function.Bijective ((f g).f 2 i ((i : ℤ)+q)) := by
    intro i q
    obtain ⟨F,a,hF,ha,he⟩ := natur.2.2 q
    have his : ∀ y, IsIso (a.app y) := by
      rintro ⟨y⟩
      rw [ha]
      refine stalkMapIso R q g y ?_ (F y) (hF y)
      intro k _
      have sub : Subsingleton (HFiberWeak.Spec.Fiber Y.s (g.b y)) := by
        refine ⟨fun x z => HCG.forgetK.injective (Subtype.ext ?_)⟩
        exact (show (HCG.forgetK x).val = y from (HCG.forgetK x).property).trans
          (show (HCG.forgetK z).val = y from (HCG.forgetK z).property).symm
      have ne : Nonempty (HFiberWeak.Spec.Fiber Y.s (g.b y)) := ⟨HCG.forgetK.symm ⟨y,rfl⟩⟩
      have := pc y
      cases q with
      | zero =>
        exact onZero R (P := TopCat.of (HFiberWeak.Spec.Fiber X.s y))
          (Q := TopCat.of (HFiberWeak.Spec.Fiber Y.s (g.b y))) (TopCat.ofHom k)
      | succ q =>
        exact (zero y q).isIso (positive R
          (P := TopCat.of (HFiberWeak.Spec.Fiber Y.s (g.b y))) _ (by omega)) _
    exact rowBijective (B := X.B)
      (L := HFiberSystem.Spec.system ((D X).act q))
      (N := HFiberSystem.Spec.system ((D Y).act q))
      r a his i (V := (D X).pages.E 2 i ((i : ℤ)+q)) (W := (D Y).pages.E 2 i ((i : ℤ)+q))
      ((D X).second i q) ((D Y).second i q) ((f g).f 2 i ((i : ℤ)+q)) (he i)
  have := ModuleCat.isZero_iff_subsingleton.mp totalZero
  exact ModuleCat.isZero_iff_subsingleton.mpr (cmp bij n).2.subsingleton

private lemma pointPi (n : ℕ) (x : PUnit.{u+1}) :
    Subsingleton (HPi.Spec.positivePi n PUnit.{u+1} x) := by
  constructor
  intro a b
  obtain ⟨a,rfl⟩ := cubeClass_surjective a
  obtain ⟨b,rfl⟩ := cubeClass_surjective b
  exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

private lemma pathBundle (B : Type u) [TopologicalSpace B] [CWStructure B]
    [PathConnectedSpace B] [CompactlyGeneratedSpace B] (x : B) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactlyGeneratedSpace E)
      (p : C(E,B)) (a : C(E,PUnit.{u+1})), C1_5.Spec.IsSerreFibration p ∧
      Function.Surjective p ∧ HPi.Spec.weakEquivalence a := by
  let f : C(PUnit.{u+1},B) := ContinuousMap.const _ x
  obtain ⟨_,hp,h⟩ := HPathFib.endpoint f
  obtain ⟨hj,ha,left,D,d0,d1,_⟩ := HPathFib.shrink f
  let p : C(mappingPath f,B) := ⟨_,hp⟩
  let a : C(mappingPath f,PUnit.{u+1}) := ⟨_,ha⟩
  let j : C(PUnit.{u+1},mappingPath f) := ⟨_,hj⟩
  refine ⟨mappingPath f, inferInstance, inferInstance, p, a, serreOfHurewicz p h, ?_, ?_⟩
  · intro b
    let z := C4_2.Spec.pack f PUnit.unit (PathConnectedSpace.somePath (f PUnit.unit) b)
    exact ⟨(HCG.forgetK z).val,(HCG.forgetK z).property⟩
  · let hom : (j.comp a).Homotopy (ContinuousMap.id _) :=
      { toFun := fun z => D (HCG.forgetK.symm (z.2,z.1))
        continuous_toFun := D.continuous.comp
          ((HCGMaps.product (mappingPath f) I).comp continuous_swap)
        map_zero_left := d0
        map_one_left := d1 }
    exact weakHomotopyEquivalence_of_deformation a j left hom.symm

private lemma inductiveStep (R : Type v) [CommRing R] {A : Type w} [Group A] {r : ℕ}
    (ih : ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z],
      HEM.Spec.Model A r Z → ∀ n, IsZero ((H R (n+1)).obj (TopCat.of Z)))
    (B : Type u) [TopologicalSpace B] [CWStructure B] (M : HEM.Spec.Model A (r+1) B)
    (n : ℕ) : IsZero ((H R (n+1)).obj (TopCat.of B)) := by
  have := M.connected
  have := cw_pathConnectedSpace (X := B)
  have := C1_6.cwGenerated B
  obtain ⟨E,t,ge,p,a,hp,sur,weak⟩ := pathBundle B M.point
  have : PathConnectedSpace E := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (sur M.point).choose⟩,weak.1.1.subsingleton⟩
  have triv (i : ℕ) (e : E) : Subsingleton (HPi.Spec.positivePi i E e) := by
    have := pointPi i (a e)
    exact (weak.2 i e).1.subsingleton
  let X : Fibration.{u} := { E := TopCat.of E, B := TopCat.of B, s := p, serre := hp }
  apply (tensor R (TopCat.of B) (n+1)).mpr
  apply (ordinary R (TopCat.of B) (n+1)).mp
  apply compare R X _ _ (n+1)
  · apply (ordinary R (TopCat.of E) (n+1)).mpr
    apply (tensor R (TopCat.of E) (n+1)).mp
    have h : IsIso ((H R (n+1)).map (TopCat.ofHom a)) :=
      ((C2_4.weakHomology a weak).2 R (n+1)).1
    exact (asIso ((H R (n+1)).map (TopCat.ofHom a))).isZero_iff.mpr
      (positive R (P := TopCat.of PUnit.{u+1}) (n+1) (by omega))
  · intro b
    obtain ⟨e,rfl⟩ := sur b
    exact (fiberStep M p hp triv e).1
  · intro b i
    obtain ⟨e,rfl⟩ := sur b
    obtain ⟨Z,tz,cz,g,w,⟨L⟩⟩ := (fiberStep M p hp triv e).2
    have := C1_6.cwGenerated Z
    have h : IsIso ((H R (i+1)).map (TopCat.ofHom g)) :=
      ((C2_4.weakHomology g w).2 R (i+1)).1
    exact (asIso ((H R (i+1)).map (TopCat.ofHom g))).isZero_iff.mp (ih Z L i)

private lemma propagate (R : Type v) [CommRing R] (A : Type w) [Group A]
    (start : ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z],
      HEM.Spec.Model A 0 Z → ∀ j, IsZero (reducedHomology R R (TopCat.of Z) j))
    (r : ℕ) (X : Type u) [TopologicalSpace X] [CWStructure X] (M : HEM.Spec.Model A r X)
    (j : ℤ) : IsZero (reducedHomology R R (TopCat.of X) j) := by
  have := M.connected
  have := cw_pathConnectedSpace (X := X)
  let Y := TopCat.of X
  by_cases hj : j < -1
  · exact (P202.SingularChains.reduced_below_minus_one R R Y j hj).2
  by_cases he : j = -1
  · subst j
    exact P202.SingularDegreeZero.nonemptyReducedMinusOne R R Y
  by_cases hz : j = 0
  · subst j
    obtain ⟨e⟩ := P202.SingularDegreeZero.reducedDegreeZero R R Y
    have : Subsingleton (LinearMap.ker (P202Specs.SingularDegreeZero.componentSum R R Y)) :=
      P202.SingularDegreeZero.sumKernel_subsingleton R R (ZerothHomotopy Y)
    exact ModuleCat.isZero_iff_subsingleton.mpr e.injective.subsingleton
  have all (k : ℕ) : ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z],
      HEM.Spec.Model A k Z → ∀ n, IsZero ((H R (n+1)).obj (TopCat.of Z)) := by
    induction k with
    | zero =>
      intro Z _ _ L n
      exact (tensor R _ _).mpr ((reduce R _ n).mp (start Z L _))
    | succ k ih => exact inductiveStep R ih
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = ((n+1 : ℕ) : ℤ) := ⟨j.toNat-1,by omega⟩
  exact (reduce R _ n).mpr ((tensor R _ _).mp (all r X M n))

/-- TOP04-5.2, localization coefficients. The model index is the degree minus one. -/
theorem torsion : torsionSpec.{u,v,w} := by
  intro P R _ _ T _ ht
  exact propagate R (Multiplicative T) (HTorsionBar.acyclic P R T ht)

/-- TOP04-5.2, coefficients in the prime field. -/
theorem divisible : divisibleSpec.{u,v} := by
  intro p D _ hd
  exact propagate (ZMod p.val) (Multiplicative D) (HDivisibleBar.acyclic p D hd)

end JointTopology.Homotopy.C5_2
