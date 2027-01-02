import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentExternal
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresent

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.ChainLES
namespace IndexGeometry.TOP05.EMRepresent
open EMRepresentSpec OrdinarySpec SmashSpec ProductSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {A : Type u} [AddCommGroup A] {X Y Z : BasedSpace.{u}} {n : ℕ}

open EMNormalization (pull_comp suspended_unique suspended_pull ZeroCycles seed value
  point_pull zero_ext value_injective value_pull)
open private evaluate from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentRealization

theorem boundary_of_suspension {ι : Family.{u}} (hs : SuspensionLaw ι) : BoundaryLaw ι := by
  intro A _ h n X Y hX _ f p _ g y hy
  rw [suspended_unique hy ((hs A h n).2 X hX g)]
  exact pull_comp p _ (ι A (n+1))

theorem suspension_of_universal {ι : Family.{u}}
    (h : ∀ (A : Type u) [AddCommGroup A] (s : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
      (n : ℕ), Suspended (ι A n) (ev ι (sigma A s n))) : SuspensionLaw ι := by
  intro A _ s n
  refine ⟨h A s n, fun X hx g => ?_⟩
  unfold ev
  rw [pull_comp]
  exact suspended_pull (h A s n) g hx

open P202Specs.SingularChains P202Specs.HurewiczOne P202.HurewiczOne
open P202Specs.RelativeSingularChains (Pair projection)
open P202.RelativeCupProduct (cycleOfElement iCycles_cycleOfElement)
open RelativeLaws

lemma liftCocycle (P : Pair.{u}) (a : Co P.space n A)
    (ha : pull P.inclusion a = 0) (hd : ProductSpec.d a = 0) :
    ∃ b : (RC P A).cycles (n : ℤ), rVal P A n b = a := by
  obtain ⟨hs,hx⟩ := coordinates P n
  have hker : (relCoord P n).ker ≤ a.ker := by
    intro x h
    obtain ⟨y,rfl⟩ := (hx x).mp h
    exact DFunLike.congr_fun ha y
  let c := (relCoord P n).liftOfSurjective hs ⟨a,hker⟩
  have hc : c.comp (relCoord P n) = a :=
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hker
  have hz : (RC P A).d (n : ℤ) ((n+1 : ℕ) : ℤ) c = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (coordinates P (n+1)).1 x
    change c ((Chains.integralChains P).d _ _ (relCoord P (n+1) z)) = 0
    rw [coordinate_d]
    exact (DFunLike.congr_fun hc _).trans (DFunLike.congr_fun hd z)
  refine ⟨cycleOfElement ℤ _ n c hz, ?_⟩
  change relVal P A n ((RC P A).iCycles _ _) = _
  rw [iCycles_cycleOfElement]
  exact hc

lemma path_value (a : ZeroCycles X A) {x y : X} (p : Path x y) : value a x = value a y := by
  have h := DFunLike.congr_fun (closed (pt X) (n := 0) a) (pathChain (X := X.space) p)
  change rVal (pt X) A 0 a (boundary ℤ ℤ X.space 0 (pathChain (X := X.space) p)) = 0 at h
  rw [pathBoundary,map_sub,sub_eq_zero] at h
  exact h.symm

lemma base_value (a : ZeroCycles X A) : value a X.point = 0 := by
  let x : (pt X).sub := ⟨X.point,rfl⟩
  exact (point_pull (pt X).inclusion (rVal _ A 0 a) x).symm.trans
    (DFunLike.congr_fun (vanishing (pt X) (n := 0) a) _)

lemma zero_injective (P : Pair.{u}) (A : Type u) [AddCommGroup A] :
    Function.Injective (rClass P A 0) := by
  have hd : (Chains.integralChains P).d 0 (-1) = 0 := by
    apply (cancel_epi ((projection sing P).f 0)).mp
    rw [comp_zero]
    erw [(projection sing P).comm, P202.SingularChains.ordinary_boundary_zero, zero_comp]
  have hz : (RC P A).d (-1) 0 = 0 := by
    ext f
    apply LinearMap.ext
    intro x
    change (show (Chains.integralChains P).X (-1) →ₗ[ℤ] A from f)
      ((Chains.integralChains P).d 0 (-1) x) = 0
    rw [hd]
    exact map_zero _
  have hi := (RC P A).isIso_homologyπ (-1) 0 (by simp) hz
  exact (ModuleCat.mono_iff_injective ((RC P A).homologyπ 0)).mp inferInstance

lemma exists_zero_cocycle (f : X → A) (hb : f X.point = 0)
    (hc : ∀ {x y : X}, Path x y → f x = f y) :
    ∃ a : ZeroCycles X A, value a = f := by
  let b : Module.Basis _ ℤ (Chains ℤ X.space 0) := Finsupp.basisSingleOne
  let a : Co X.space 0 A := b.constr ℤ (fun s => f (simplexEquiv X.space 0 s (.single 0)))
  have point (x : X) : a (Finsupp.single (pointSimplex (X := X.space) x) 1) = f x := by
    change b.constr ℤ _ (b (pointSimplex (X := X.space) x)) = _
    rw [Module.Basis.constr_basis, simplexEquiv_point]
    rfl
  have ha : pull (pt X).inclusion a = 0 := by
    apply zero_ext
    intro x
    rw [point_pull,point]
    exact (congrArg f x.property).trans hb
  have hd : ProductSpec.d a = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X.space 1)).ext
    intro s
    let hp := simplexPath s
    have eq : Finsupp.single s (1 : ℤ) = pathChain (X := X.space) hp := by
      simp [pathChain,hp]
    change a (boundary ℤ ℤ X.space 0 (Finsupp.single s 1)) = 0
    rw [eq,pathBoundary,map_sub,point,point,hc hp,sub_self]
  obtain ⟨c,e⟩ := liftCocycle (pt X) a ha hd
  exact ⟨c,funext fun x => (DFunLike.congr_fun e _).trans (point x)⟩

lemma continuous_value (hX : Nonempty (Spaces.basedCells X))
    {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (g : A → D) (a : ZeroCycles X A) : Continuous (fun x => g (value a x)) := by
  obtain ⟨C⟩ := hX
  obtain ⟨T,⟨h,_⟩,_⟩ := cwComparison X C
  exact JointGeometry.EMSpaces.continuous_of_constant_on_paths
    ⟨X,C.val.hausdorff,T,h⟩ _ (fun ⟨p⟩ => congrArg g (path_value a p))

theorem zero_classification (hX : Nonempty (Spaces.basedCells X))
    [DiscreteTopology Y] (e : A ≃ Y) (e0 : e 0 = Y.point)
    (c : ZeroCycles Y A) (hc : ∀ a, value c (e a) = a) :
    Function.Bijective (evaluate (X := X) (Y := Y) (A := A) (n := 0)
      (rClass (pt Y) A 0 c)) := by
  have hev (y : Y) : e (value c y) = y := by
    obtain ⟨a,rfl⟩ := e.surjective y
    rw [hc]
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro f g h
    change hPull (pointed f) A 0 (rClass _ A 0 c) =
      hPull (pointed g) A 0 (rClass _ A 0 c) at h
    rw [rClass_pull,rClass_pull] at h
    have eq := zero_injective (pt X) A h
    apply congrArg (fun b : BasedMap X Y => CofiberSpec.cls b)
    apply BasedMap.ext
    intro x
    have E := congrArg (fun a : ZeroCycles X A => e (value a x)) eq
    dsimp only at E
    rwa [value_pull,value_pull,hev,hev] at E
  · intro z
    obtain ⟨a,rfl⟩ := reps (pt X) A 0 z
    let f : BasedMap X Y :=
      ⟨⟨fun x => e (value a x), continuous_value hX e a⟩, (congrArg e (base_value a)).trans e0⟩
    refine ⟨CofiberSpec.cls f,?_⟩
    change hPull (pointed f) A 0 (rClass _ A 0 c) = _
    rw [rClass_pull]
    apply congrArg (rClass (pt X) A 0)
    apply value_injective
    funext x
    rw [value_pull]
    exact hc _

theorem universal_zero (A : Type u) [AddCommGroup A] :
    ∃ c : ZeroCycles (K A 0) A, (∀ a, value c (seed A a) = a) ∧
      ∀ X : BasedSpace.{u}, Nonempty (Spaces.basedCells X) →
        Function.Bijective (evaluate (X := X) (Y := K A 0) (A := A) (n := 0)
          (rClass (pt (K A 0)) A 0 c)) := by
  have : DiscreteTopology (K A 0) := (Linearize.levelZero A).1
  let e : A ≃ K A 0 := Equiv.ofBijective (seed A) (Linearize.levelZero A).2
  have he : e 0 = (K A 0).point := map_zero (seed A)
  have hb : e.symm (K A 0).point = 0 := e.symm_apply_eq.mpr he.symm
  have hp {x y : K A 0} (p : Path x y) : e.symm x = e.symm y := by
    apply congrArg e.symm
    exact p.source.symm.trans ((PreconnectedSpace.constant inferInstance p.continuous
      (x := 0) (y := 1)).trans p.target)
  obtain ⟨c,hc⟩ := exists_zero_cocycle (X := K A 0) e.symm hb hp
  have h (a : A) : value c (e a) = a := by rw [hc,e.symm_apply_apply]
  exact ⟨c,h,fun _ hx => zero_classification hx e he c h⟩

lemma zero_add (c : ZeroCycles (K A 0) A) (hc : ∀ a, value c (seed A a) = a)
    (f g j : BasedMap X (K A 0))
    (hj : ∀ x, j x = (show LinearizeSpec.SumAt A (LinearizeSpec.S 0).point from f x) +
      (show LinearizeSpec.SumAt A (LinearizeSpec.S 0).point from g x)) :
    pullH j A 0 (rClass _ A 0 c) =
      pullH f A 0 (rClass _ A 0 c) + pullH g A 0 (rClass _ A 0 c) := by
  unfold pullH
  rw [rClass_pull,rClass_pull,rClass_pull]
  refine Eq.trans ?_ (map_add (rClass (pt X) A 0) _ _)
  apply congrArg (rClass (pt X) A 0)
  apply value_injective
  funext x
  have hadd (a b : ZeroCycles X A) : value (a+b) x = value a x + value b x := by
    simp [value]
  rw [hadd,value_pull,value_pull,value_pull,hj]
  have hs : Function.Surjective (seed A) := (Linearize.levelZero A).2.2
  obtain ⟨a,ha⟩ := hs (f x)
  obtain ⟨b,hb⟩ := hs (g x)
  rw [← ha,← hb,← map_add,hc,hc,hc]

end IndexGeometry.TOP05.EMRepresent
end
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMRepresent
open EMRepresentSpec OrdinarySpec SmashSpec ProductSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {A : Type u} [AddCommGroup A] {X Y Z : BasedSpace.{u}} {n : ℕ}
open EMNormalization (pull_comp)
open EMExternal (External)
open EMRealization (Sing)

section Pairing
open OrthogonalSpec LinearizeSpec Topology TopologicalSpace
open SpaceBridge (smashPoint)
open private continuous_kprod_lift_left continuous_kprod_lift_right
  continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {B C : Type u} [AddCommGroup B] [AddCommGroup C] (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
  {p q : ℕ}

abbrev Symbols (A : Type u) [AddCommGroup A] (p : ℕ) := SumAt A (S.{u} p).point

lemma continuous_shapes {I J D : Type u} [TopologicalSpace D]
    {X : I → Type u} {Y : J → Type u} [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)]
    (f : (Σ i, X i) × (Σ j, Y j) → D)
    (h : ∀ i j, Continuous (fun w : X i × Y j => f (⟨i,w.1⟩,⟨j,w.2⟩))) :
    Continuous f := by
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro i
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro j
  exact (h i j).comp continuous_swap

lemma continuous_quotients {U V X Y D : Type u}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [UCompactlyGeneratedSpace.{u} U] [UCompactlyGeneratedSpace.{u} V]
    {a : U → X} {b : V → Y} (ha : IsQuotientMap a) (hb : IsQuotientMap b)
    (f : X × Y → D) (h : Continuous (fun w : U × V => f (a w.1,b w.2))) :
    Continuous[compactlyGenerated.{u} (X × Y),inferInstance] f := by
  apply continuous_kprod_lift_left ha
  apply continuous_kprod_lift_right hb
  exact @Continuous.comp _ _ _ (compactlyGenerated.{u} (U × V)) _ _ id _ h
    continuous_from_kification_id

def pairRow (x : Linearize.T.{u} p) (q : ℕ) :
    A →+ Symbols B q →+ Symbols C (p+q) where
  toFun a := Finsupp.liftAddHom fun y =>
    (symb C (p+q) (EMExternal.join x y.val)).comp (m a).toAddMonoidHom
  map_zero' := by
    ext i b : 2
    simp only [AddMonoidHom.comp_apply,Finsupp.singleAddHom_apply,Finsupp.liftAddHom_apply_single]
    simp
  map_add' a a' := by
    ext i b : 2
    simp only [AddMonoidHom.add_apply, Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_add, LinearMap.add_apply]

def pairSums (p q : ℕ) : Symbols A p →+ Symbols B q →+ Symbols C (p+q) :=
  Finsupp.liftAddHom fun x => pairRow m x.val q

lemma pair_formula (x : Symbols A p) (y : Symbols B q) :
    pairSums m p q x y = x.sum fun i a => y.sum fun j b =>
      symb C (p+q) (EMExternal.join i.val j.val) (m a b) := by
  rw [pairSums,Finsupp.liftAddHom_apply,Finsupp.sum,AddMonoidHom.finsetSum_apply]
  rfl

lemma pair_symbol (x : S.{u} p) (y : S.{u} q) (a : A) (b : B) :
    pairSums m p q (symb A p x a) (symb B q y b) =
      symb C (p+q) (EMExternal.join x y) (m a b) := by
  have l : EMExternal.join (S.{u} p).point y = (S (p+q)).point := by
    change ULift.up (directSum (S.{u} p).point.down y.down) = _
    cases y.down <;> rfl
  have r : EMExternal.join x (S.{u} q).point = (S (p+q)).point := by
    change ULift.up (directSum x.down (S.{u} q).point.down) = _
    cases x.down <;> rfl
  by_cases hx : x = (S p).point
  · subst x
    simp [symb,l]
  by_cases hy : y = (S q).point
  · subst y
    simp [symb,r]
  unfold symb
  rw [Linearize.symbol_ne A _ _ hx, Linearize.symbol_ne B _ _ hy, pairSums,
    Finsupp.liftAddHom_apply_single]
  change Finsupp.liftAddHom _ (Finsupp.single _ b) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

lemma pair_words (w : Words A (Linearize.T p)) (v : Words B (Linearize.T q)) :
    pairSums m p q (evaluate A (S p).point w) (evaluate B (S q).point v) =
      ∑ i, ∑ j, symb C (p+q) (EMExternal.join (w.2 i) (v.2 j)) (m (w.1.2 i) (v.1.2 j)) := by
  unfold evaluate
  rw [map_sum (pairSums m p q),AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => pair_symbol m _ _ _ _

lemma continuous_tuple {D : Type u} [TopologicalSpace D] {ι : Type} [Fintype ι]
    (c : ι → C) (z : D → ι → Linearize.T.{u} n) (hz : ∀ i, Continuous (fun d => z d i)) :
    Continuous (fun d => (show K C n from (∑ i, symb C n (z d i) (c i) : Symbols C n))) := by
  let e := Fintype.equivFin ι
  let w : D → Words C (Linearize.T n) := fun d =>
    ⟨⟨Fintype.card ι,c ∘ e.symm⟩,z d ∘ e.symm⟩
  have hw : Continuous w := continuous_sigmaMk.comp (continuous_pi fun i => hz (e.symm i))
  apply ((Linearize.quotient C n).continuous.comp hw).congr
  intro d
  exact Equiv.sum_comp e.symm (fun i => symb C n (z d i) (c i))

lemma pair_fixed (p q : ℕ) (s : Shape A) (t : Shape B) :
    Continuous (fun w : (Fin s.1 → Linearize.T p) × (Fin t.1 → Linearize.T q) =>
      (show K C (p+q) from pairSums m p q (evaluate A (S p).point ⟨s,w.1⟩)
        (evaluate B (S q).point ⟨t,w.2⟩))) := by
  let D := (Fin s.1 → Linearize.T.{u} p) × (Fin t.1 → Linearize.T.{u} q)
  let c : Fin s.1 × Fin t.1 → C := fun i => m (s.2 i.1) (t.2 i.2)
  let z : D → Fin s.1 × Fin t.1 → Linearize.T (p+q) :=
    fun w i => EMExternal.join (w.1 i.1) (w.2 i.2)
  have hz (i) : Continuous (fun w => z w i) :=
    continuous_uliftUp.comp (Enriched.dsC.comp
      ((continuous_uliftDown.comp ((continuous_apply i.1).comp continuous_fst)).prodMk
       (continuous_uliftDown.comp ((continuous_apply i.2).comp continuous_snd))))
  apply (continuous_tuple c z hz).congr
  intro w
  rw [Fintype.sum_prod_type,pair_words]

def pairRaw (p q : ℕ) (w : K A p × K B q) : K C (p+q) :=
  pairSums m p q w.1 w.2

lemma pair_continuous (p q : ℕ) :
    Continuous[compactlyGenerated.{u} (K A p × K B q),inferInstance] (pairRaw m p q) := by
  apply continuous_quotients (Linearize.quotient A p) (Linearize.quotient B q)
  apply continuous_shapes
  intro s t
  exact pair_fixed m p q s t

lemma pair_base (w : K A p × K B q)
    (h : w.1 = (K A p).point ∨ w.2 = (K B q).point) :
    pairRaw m p q w = (K C (p+q)).point := by
  rcases w with ⟨x,y⟩
  rcases h with h|h
  · change x = _ at h
    subst x
    exact congrArg (fun f : Symbols B q →+ Symbols C (p+q) => f y) (map_zero (pairSums m p q))
  · change y = _ at h
    subst y
    exact map_zero (pairSums m p q x)

def pairing (p q : ℕ) : BasedMap (smash (K A p) (K B q)) (K C (p+q)) := by
  letI : TopologicalSpace (K A p × K B q) := compactlyGenerated.{u} (K A p × K B q)
  let r := collapseRel fun w : K A p × K B q => w.1 = (K A p).point ∨ w.2 = (K B q).point
  have e : ∀ x y, r x y → pairRaw m p q x = pairRaw m p q y :=
    fun x y h => (pair_base m x h.1).trans (pair_base m y h.2).symm
  exact ⟨⟨Quot.lift (pairRaw m p q) e,continuous_quot_lift _ (pair_continuous m p q)⟩,
    pair_base m ((K A p).point,(K B q).point) (Or.inl rfl)⟩

end Pairing

theorem products_of_universal {ι : Family.{u}}
    (h : ∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
       External m (ι A p) (ι B q) (ev ι (pairing m p q))) : Products ι := by
  intro A B C _ _ _ m p q
  refine ⟨pairing m p q, fun x y => pair_formula m x y,?_⟩
  intro X Y _ _ f g
  let s := SmashComparison.sm f g
  obtain ⟨w,μ,hμ,h1,h2⟩ :=
    EMExternal.natural_ext (h A B C m p q) f g s (fun _ _ => rfl)
  refine ⟨(pairing m p q).comp s,w,μ,fun _ _ => rfl,hμ,h1,?_⟩
  unfold ev
  rw [pull_comp]
  exact h2

namespace MooreClassification
open AlgebraicTopology Opposite
open scoped Simplicial
open SingularMoore (SM M)
open LinearizeSpec (star SumAt)
open private below above generator full from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereMoore

abbrev Ground := ModuleCat.{u} ℤ

/-- The coefficient isomorphism in the only nonzero Moore degree. -/
structure Concentrated (V : SM.{u}) (n : ℕ) (A : Type u) [AddCommGroup A] where
  coord : (M.obj V).X n ≅ ModuleCat.of ℤ A
  off : ∀ i, i ≠ n → Subsingleton ((M.obj V).X i)

variable {V : SM.{u}} {k : ℕ}

/-- The sphere generator is sent to its coefficient in A. -/
def sphereCoord {T : SSet.{u}} (p : LinearizeSpec.pt ⟶ T) (x : T _⦋k+1⦌)
    (hx : x ≠ star p _) (hlo : ∀ i, i < k+1 → ∀ y : T _⦋i⦌, y = star p _)
    (hmid : ∀ y : T _⦋k+1⦌, y = star p _ ∨ y = x)
    (hhi : ∀ i, k+1 < i+1 → ∀ y : T _⦋i+1⦌, ∃ j z, T.σ j z = y)
    (A : Type u) [AddCommGroup A] :
    Concentrated (Linearize.Real.moduleSums A p) (k+1) A := by
  let V := Linearize.Real.moduleSums A p
  let d : ∀ i, V.obj i ≃+ SumAt A (star p i) := fun _ => AddEquiv.refl _
  have low (i : ℕ) (hi : i < k+1) : Subsingleton (V.obj (op ⦋i⦌)) :=
    below V i (hlo i hi) (d _)
  have := low k (by omega)
  let a : (M.obj V).X (k+1) ⟶ V.obj (op ⦋k+1⦌) := SingularMoore.forgetN V (k+1)
  let b : ModuleCat.of ℤ A ⟶ V.obj (op ⦋k+1⦌) :=
    ModuleCat.ofHom (LinearizeSpec.symbol A (star p _) x).toIntLinearMap
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr (full V k)
  have : IsIso b := (ConcreteCategory.isIso_iff_bijective b).mpr (generator hx hmid)
  refine ⟨asIso a ≪≫ (asIso b).symm,?_⟩
  intro i hi
  rcases lt_or_gt_of_ne hi with h|h
  · have := low i h
    exact (SingularMoore.forgetN_inj V i).subsingleton
  cases i with
  | zero => omega
  | succ i => exact above V d i (hhi i h) (fun _ _ => rfl)

abbrev MC := Ordinary.L.{u} ⋙ M

abbrev MooreCocycle (T : SSet.{u}) (n : ℕ) (A : Type u) [AddCommGroup A] :=
  {f : (MC.obj T).X n ⟶ ModuleCat.of ℤ A //
    (MC.obj T).d (n+1) n ≫ f = 0}

variable (E : Concentrated V n A)

def extendAt {D : ChainComplex Ground.{u} ℕ} (a : D.X n ⟶ (M.obj V).X n) (i : ℕ) :
    D.X i ⟶ (M.obj V).X i :=
  if h : i = n then h.symm ▸ a else 0

@[simp] lemma extendAt_self {D : ChainComplex Ground.{u} ℕ} (a : D.X n ⟶ (M.obj V).X n) :
    extendAt (D := D) (V := V) (n := n) a n = a := by simp [extendAt]

def encode (T : SSet.{u}) (f : MC.obj T ⟶ M.obj V) :
    MooreCocycle T n A :=
  ⟨f.f n ≫ E.coord.hom, by
    rw [← Category.assoc, ← f.comm]
    have hz : f.f (n+1) = 0 := by
      have := E.off (n+1) (by omega)
      exact ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
    rw [hz,zero_comp,zero_comp]⟩

def decode (T : SSet.{u}) (a : MooreCocycle T n A) :
    MC.obj T ⟶ M.obj V where
  f := extendAt (D := MC.obj T) (V := V) (n := n) (a.val ≫ E.coord.inv)
  comm' i j hij := by
    change j+1 = i at hij
    subst i
    by_cases e : j = n
    · subst j
      rw [extendAt_self,← Category.assoc,a.property,zero_comp]
      simp [extendAt]
    · have := E.off j e
      exact ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _

def chainEquiv (T : SSet.{u}) :
    (MC.obj T ⟶ M.obj V) ≃ MooreCocycle T n A where
  toFun := encode E T
  invFun := decode E T
  left_inv f := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases e : i = n
    · subst i
      simp [decode,encode]
    have := E.off i e
    exact ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
  right_inv a := by
    apply Subtype.ext
    simp [decode,encode]

def dk (T : SSet.{u}) :
    (Ordinary.L.obj T ⟶ V) ≃ (MC.obj T ⟶ M.obj V) :=
  (Abelian.DoldKan.equivalence (A := Ground.{u})).fullyFaithfulFunctor.homEquiv

open Linearize.Chains (underlying)
def basis (T : SSet.{u}) : T ⟶ underlying (Ordinary.L.obj T) where
  app i := ↾fun x => (Finsupp.single x 1 : T.obj i →₀ ℤ)
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Finsupp.mapDomain_single.symm

def restrictFree (T : SSet.{u}) (a : Ordinary.L.obj T ⟶ V) : T ⟶ underlying V :=
  basis T ≫ Functor.whiskerRight a (forget Ground)

def linearizeMap (T : SSet.{u}) (a : T ⟶ underlying V) : Ordinary.L.obj T ⟶ V :=
  Ordinary.L.map a ≫ Linearize.Chains.eval V

lemma linearize_single {T : SSet.{u}} (a : T ⟶ underlying V) (i : SimplexCategoryᵒᵖ)
    (x : T.obj i) (r : ℤ) :
    (linearizeMap T a).app i (Finsupp.single x r) = r • (show V.obj i from a.app i x) := by
  change Finsupp.linearCombination ℤ (id : V.obj i → V.obj i)
    (Finsupp.mapDomain (a.app i) (Finsupp.single x r)) = _
  rw [Finsupp.mapDomain_single,Finsupp.linearCombination_single]
  exact int_smul_eq_zsmul (inferInstance : Module ℤ (V.obj i)) _ _

def freeEquiv (T : SSet.{u}) : (T ⟶ underlying V) ≃ (Ordinary.L.obj T ⟶ V) where
  toFun := linearizeMap T
  invFun := restrictFree T
  left_inv a := by
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    exact (linearize_single a i x 1).trans (one_smul ℤ (show V.obj i from a.app i x))
  right_inv a := by
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro w
    change (linearizeMap T (restrictFree T a)).app i (show T.obj i →₀ ℤ from w) = a.app i w
    induction (show T.obj i →₀ ℤ from w) using Finsupp.induction with
    | zero => simp
    | single_add x r z _ _ ih =>
      rw [map_add,map_add,ih,linearize_single]
      have eq : Finsupp.single x r = r • (Finsupp.single x 1 : T.obj i →₀ ℤ) := by
        rw [Finsupp.smul_single]; simp
      rw [eq,map_zsmul]
      rfl

def classify (T : SSet.{u}) : (T ⟶ underlying V) ≃ MooreCocycle T n A :=
  (freeEquiv T).trans ((dk T).trans (chainEquiv E T))

def universal : MooreCocycle (underlying V) n A := classify E _ (𝟙 _)

lemma classify_natural {T U : SSet.{u}} (g : T ⟶ U) (a : U ⟶ underlying V) :
    (classify E T (g ≫ a)).val =
      (M.map (Ordinary.L.map g)).f n ≫ (classify E U a).val := by
  change (M.map (Ordinary.L.map (g ≫ a) ≫ Linearize.Chains.eval V)).f n ≫ E.coord.hom =
    _ ≫ (M.map (Ordinary.L.map a ≫ Linearize.Chains.eval V)).f n ≫ E.coord.hom
  rw [Ordinary.L.map_comp, Category.assoc, M.map_comp, comp_f, Category.assoc]

lemma universal_pull {T : SSet.{u}} (a : T ⟶ underlying V) :
    (classify E T a).val =
      (M.map (Ordinary.L.map a)).f n ≫ (universal E).val := by
  simpa only [Category.comp_id,universal] using classify_natural E a (𝟙 _)

lemma classify_add {T : SSet.{u}} (a b c : T ⟶ underlying V)
    (h : ∀ i x, c.app i x = (show V.obj i from a.app i x) + (show V.obj i from b.app i x)) :
    (classify E T c).val = (classify E T a).val + (classify E T b).val := by
  have hc : linearizeMap T c = linearizeMap T a + linearizeMap T b := by
    apply (freeEquiv T).symm.injective
    change (freeEquiv T).symm (freeEquiv T c) = _
    rw [Equiv.symm_apply_apply]
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    change c.app i x = (linearizeMap T a).app i (Finsupp.single x 1) +
      (linearizeMap T b).app i (Finsupp.single x 1)
    rw [linearize_single,linearize_single,one_smul,one_smul]
    exact h i x
  change (M.map (linearizeMap T c)).f n ≫ E.coord.hom =
    (M.map (linearizeMap T a)).f n ≫ E.coord.hom + (M.map (linearizeMap T b)).f n ≫ E.coord.hom
  rw [hc]
  have hadd (u v : Ordinary.L.obj T ⟶ V) : (M.map (u+v)).f n =
      (M.map u).f n + (M.map v).f n := by
    apply ConcreteCategory.hom_ext
    intro t
    apply SingularMoore.forgetN_inj
    change SingularMoore.forgetN V n _ = SingularMoore.forgetN V n
      ((M.map u).f n t + (M.map v).f n t)
    rw [map_add,Linearize.Chains.forgetN_map,Linearize.Chains.forgetN_map,Linearize.Chains.forgetN_map]
    rfl
  rw [hadd,Preadditive.add_comp]

open AlgebraicTopology.DoldKan
open MonoidalCategory CartesianMonoidalCategory

def inc (T : SSet.{u}) : MC.obj T ⟶ Ordinary.R.obj T :=
  inclusionOfMooreComplexMap (Ordinary.L.obj T)
def proj (T : SSet.{u}) : Ordinary.R.obj T ⟶ MC.obj T :=
  PInftyToNormalizedMooreComplex (Ordinary.L.obj T)

lemma split (T : SSet.{u}) : inc T ≫ proj T = 𝟙 _ :=
  (splitMonoInclusionOfMooreComplexMap (Ordinary.L.obj T)).id

lemma inc_nat {T U : SSet.{u}} (f : T ⟶ U) :
    MC.map f ≫ inc U = inc T ≫ Ordinary.R.map f := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro z
  exact Linearize.Chains.forgetN_map _ (Ordinary.L.map f) i z

lemma proj_nat {T U : SSet.{u}} (f : T ⟶ U) :
    Ordinary.R.map f ≫ proj U = proj T ≫ MC.map f :=
  PInftyToNormalizedMooreComplex_naturality (Ordinary.L.map f)

lemma homotopy_chain {T U : SSet.{u}} {f g : T ⟶ U} (H : SSet.Homotopy f g) :
    Nonempty (Homotopy (MC.map f) (MC.map g)) := by
  let h := ((H.chainComplexMap Ordinary.coeff.{u}).compLeft
    (inc T ≫ Ordinary.rawIso.inv.app T)).compRight (Ordinary.rawIso.hom.app U ≫ proj U)
  have e (j : T ⟶ U) :
      ((inc T ≫ Ordinary.rawIso.inv.app T) ≫ Ordinary.U.map j) ≫
        (Ordinary.rawIso.hom.app U ≫ proj U) = MC.map j := by
    rw [Category.assoc,Category.assoc, Ordinary.rawIso.hom.naturality_assoc,
      ← Category.assoc (Ordinary.rawIso.inv.app T),Iso.inv_hom_id_app,Category.id_comp,
      ← Category.assoc,← inc_nat,Category.assoc,split,Category.comp_id]
  exact ⟨((Homotopy.ofEq (e f).symm).trans h).trans (Homotopy.ofEq (e g))⟩

def endProjection (T : SSet.{u}) (k : ℕ) :
    (Ordinary.R.obj (T ⊗ Δ[1])).X k ⟶ (Ordinary.R.obj T).X k :=
  ModuleCat.ofHom (Finsupp.linearCombination ℤ
    (fun z : (T ⊗ Δ[1]) _⦋k⦌ => if z.2 0 = 1 then Finsupp.single z.1 (1 : ℤ) else 0))

lemma end_zero (T : SSet.{u}) (k : ℕ) :
    (Ordinary.R.map (SSet.ι₀ (X := T))).f k ≫ endProjection T k = 0 := by
  apply ConcreteCategory.hom_ext
  intro w
  change Finsupp.linearCombination ℤ _ (Finsupp.mapDomain
    ((SSet.ι₀ (X := T)).app (op ⦋k⦌)) (show T _⦋k⦌ →₀ ℤ from w)) = (0 : T _⦋k⦌ →₀ ℤ)
  induction (show T _⦋k⦌ →₀ ℤ from w) using Finsupp.induction with
  | zero => simp
  | single_add x r z _ _ ih =>
    rw [Finsupp.mapDomain_add,map_add,ih,add_zero,Finsupp.mapDomain_single,
      Finsupp.linearCombination_single]
    simp [SSet.ι₀_app_snd_apply]

lemma end_one (T : SSet.{u}) (k : ℕ) :
    (Ordinary.R.map (SSet.ι₁ (X := T))).f k ≫ endProjection T k = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro w
  change Finsupp.linearCombination ℤ _ (Finsupp.mapDomain
    ((SSet.ι₁ (X := T)).app (op ⦋k⦌)) (show T _⦋k⦌ →₀ ℤ from w)) = (show T _⦋k⦌ →₀ ℤ from w)
  induction (show T _⦋k⦌ →₀ ℤ from w) using Finsupp.induction with
  | zero => simp
  | single_add x r z _ _ ih =>
    rw [Finsupp.mapDomain_add,map_add,ih,Finsupp.mapDomain_single,Finsupp.linearCombination_single]
    simp [SSet.ι₁_app_snd_apply, SSet.ι₁_app_fst,Finsupp.smul_single]

def topProjection (T : SSet.{u}) (k : ℕ) :
    (MC.obj (T ⊗ Δ[1])).X k ⟶ (MC.obj T).X k :=
  (inc _).f k ≫ endProjection T k ≫ (proj _).f k

lemma top_zero (T : SSet.{u}) (k : ℕ) :
    (MC.map (SSet.ι₀ (X := T))).f k ≫ topProjection T k = 0 := by
  have h := HomologicalComplex.congr_hom (inc_nat (SSet.ι₀ (X := T))) k
  simp only [comp_f] at h
  rw [topProjection,← Category.assoc,h,Category.assoc,← Category.assoc _ (endProjection T k),
    end_zero,zero_comp,comp_zero]

lemma top_one (T : SSet.{u}) (k : ℕ) :
    (MC.map (SSet.ι₁ (X := T))).f k ≫ topProjection T k = 𝟙 _ := by
  have h := HomologicalComplex.congr_hom (inc_nat (SSet.ι₁ (X := T))) k
  simp only [comp_f] at h
  rw [topProjection,← Category.assoc,h,Category.assoc,← Category.assoc _ (endProjection T k),
    end_one,Category.id_comp,← comp_f,split,id_f]

variable {T : SSet.{u}}

lemma coboundary_of_homotopy (E : Concentrated V (k+1) A) {a b : T ⟶ underlying V}
    (h : SSet.Homotopy a b) :
    ∃ t : (MC.obj T).X k ⟶ ModuleCat.of ℤ A,
      (classify E T a).val = (MC.obj T).d (k+1) k ≫ t + (classify E T b).val := by
  obtain ⟨H⟩ := homotopy_chain h
  refine ⟨H.hom k (k+1) ≫ (universal E).val,?_⟩
  rw [universal_pull,universal_pull]
  have eq := H.comm (k+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at eq
  have e := congrArg (· ≫ (universal E).val) eq
  simp only [Preadditive.add_comp, Category.assoc, (universal E).property, comp_zero, add_zero] at e
  exact e

def cylinder (a : MooreCocycle T (k+1) A) (t : (MC.obj T).X k ⟶ ModuleCat.of ℤ A) :
    MooreCocycle (T ⊗ Δ[1]) (k+1) A :=
  ⟨(MC.map (fst T Δ[1])).f (k+1) ≫ a.val +
    (MC.obj (T ⊗ Δ[1])).d (k+1) k ≫ topProjection T k ≫ t, by
      rw [Preadditive.comp_add,← Category.assoc,← Hom.comm,Category.assoc,a.property,
        comp_zero,← Category.assoc,d_comp_d,zero_comp,add_zero]⟩

lemma cylinder_zero (a : MooreCocycle T (k+1) A)
    (t : (MC.obj T).X k ⟶ ModuleCat.of ℤ A) :
    (MC.map SSet.ι₀).f (k+1) ≫ (cylinder a t).val = a.val := by
  dsimp only [cylinder]
  rw [Preadditive.comp_add,← Category.assoc,← comp_f,← Functor.map_comp,SSet.ι₀_fst,
    MC.map_id,id_f,Category.id_comp,← Category.assoc,Hom.comm,Category.assoc,
    ← Category.assoc _ (topProjection T k),top_zero,zero_comp,comp_zero,add_zero]

lemma cylinder_one (a : MooreCocycle T (k+1) A)
    (t : (MC.obj T).X k ⟶ ModuleCat.of ℤ A) :
    (MC.map SSet.ι₁).f (k+1) ≫ (cylinder a t).val =
      (MC.obj T).d (k+1) k ≫ t + a.val := by
  dsimp only [cylinder]
  rw [Preadditive.comp_add,← Category.assoc,← comp_f,← Functor.map_comp,SSet.ι₁_fst,
    MC.map_id,id_f,Category.id_comp,← Category.assoc,Hom.comm,Category.assoc,
    ← Category.assoc _ (topProjection T k),top_one,Category.id_comp]
  exact add_comm _ _

theorem homotopy_iff (E : Concentrated V (k+1) A) (a b : T ⟶ underlying V) :
    Nonempty (SSet.Homotopy a b) ↔
    ∃ t : (MC.obj T).X k ⟶ ModuleCat.of ℤ A,
      (classify E T a).val = (MC.obj T).d (k+1) k ≫ t + (classify E T b).val := by
  constructor
  · rintro ⟨h⟩
    exact coboundary_of_homotopy E h
  rintro ⟨t,ht⟩
  refine ⟨{ h := (classify E _).symm (cylinder (classify E T a) (-t))
            h₀ := ?_
            h₁ := ?_
            rel := ?_ }⟩
  · apply (classify E T).injective
    apply Subtype.ext
    rw [classify_natural,Equiv.apply_symm_apply]
    exact cylinder_zero _ _
  · apply (classify E T).injective
    apply Subtype.ext
    rw [classify_natural,Equiv.apply_symm_apply]
    refine (cylinder_one _ _).trans ?_
    rw [ht,Preadditive.comp_neg,neg_add_cancel_left]
    rfl
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    rintro ⟨x,_⟩
    exact False.elim x.property

section Singular
open RelativeLaws
open P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair)

abbrev Cyc (X : BasedSpace.{u}) (A : Type u) [AddCommGroup A] (i : ℕ) :=
  (RC (pt X) A).cycles (i : ℤ)

lemma primitive (a : Cyc X A (k+1)) (b : Co X.space k A)
    (h : ProductSpec.d b = rVal (pt X) A (k+1) a) : rClass (pt X) A (k+1) a = 0 := by
  let i := (pt X).inclusion
  let r : X.space ⟶ (pt X).sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  have e : i ≫ r = 𝟙 _ := by
    ext x
    exact (show X.point = x.val from x.property.symm)
  apply relative_primitive (pt X) a (b - pull r (pull i b))
  · change pull i b - pull i (pull r (pull i b)) = 0
    rw [RelativeLaws.pull_comp, e]
    have hi : pull (𝟙 (pt X).sub) (pull i b) = pull i b := by
      unfold pull
      rw [P202.SingularChains.chainMap_id]
      rfl
    rw [hi,sub_self]
  · change ProductSpec.d b - ProductSpec.d (pull r (pull i b)) = _
    rw [d_pull,d_pull,h,vanishing]
    exact sub_zero _

lemma projected_zero {U : TopCat.{u}} [Subsingleton U] (k : ℕ) :
    (proj (TopCat.toSSet.obj U)).f (k+1) = 0 := by
  let W := Ordinary.L.obj (TopCat.toSSet.obj U)
  have hz (x : (M.obj W).X (k+1)) : x = 0 := by
    apply SingularMoore.forgetN_inj
    rw [map_zero]
    let i : Fin (k+1) := 0
    have h : W.δ i.succ ≫ W.σ i = 𝟙 _ := by
      have hs : Subsingleton ((TopCat.toSSet.obj U) _⦋k+1⦌) :=
        (simplexEquiv U (k+1)).injective.subsingleton
      change (finsuppFunctor ℤ ℤ).map _ ≫ (finsuppFunctor ℤ ℤ).map _ = _
      rw [← Functor.map_comp]
      refine Eq.trans ?_ ((finsuppFunctor ℤ ℤ).map_id ((TopCat.toSSet.obj U) _⦋k+1⦌))
      apply Functor.congr_map
      apply ConcreteCategory.hom_ext
      intro z
      exact hs.elim _ _
    have hh := ConcreteCategory.congr_hom h (SingularMoore.forgetN W (k+1) x)
    rw [ConcreteCategory.comp_apply,SingularMoore.face_zero,map_zero] at hh
    exact hh.symm
  apply ConcreteCategory.hom_ext
  intro z
  exact hz _

def raw (a : MooreCocycle (Sing X) n A) : Co X.space n A :=
  ((proj (Sing X)).f n ≫ a.val).hom

lemma raw_closed (a : MooreCocycle (Sing X) n A) : ProductSpec.d (raw a) = 0 := by
  have h : (Ordinary.R.obj (Sing X)).d (n+1) n ≫ (proj (Sing X)).f n ≫ a.val = 0 := by
    rw [← Category.assoc,← Hom.comm,Category.assoc,a.property,comp_zero]
  exact congrArg ModuleCat.Hom.hom h

lemma raw_vanish (a : MooreCocycle (Sing X) (k+1) A) :
    pull (pt X).inclusion (raw a) = 0 := by
  have : Subsingleton (pt X).sub := by
    constructor
    intro x y
    exact Subtype.ext ((show x.val = X.point from x.property).trans
      (show y.val = X.point from y.property).symm)
  let f := TopCat.toSSet.map (pt X).inclusion
  have h : (Ordinary.R.map f).f (k+1) ≫ (proj (Sing X)).f (k+1) ≫ a.val = 0 := by
    rw [← Category.assoc,← comp_f,proj_nat,comp_f,projected_zero,zero_comp,zero_comp]
  exact congrArg ModuleCat.Hom.hom h

def representative (a : MooreCocycle (Sing X) (k+1) A) : Cyc X A (k+1) :=
  (liftCocycle (pt X) (raw a) (raw_vanish a) (raw_closed a)).choose

lemma representative_val (a : MooreCocycle (Sing X) (k+1) A) :
    rVal (pt X) A (k+1) (representative a) = raw a :=
  (liftCocycle (pt X) (raw a) (raw_vanish a) (raw_closed a)).choose_spec

def ordinaryClass (a : MooreCocycle (Sing X) (k+1) A) : H X A (k+1) :=
  rClass (pt X) A (k+1) (representative a)

def normalize (a : Cyc X A n) : MooreCocycle (Sing X) n A :=
  ⟨(inc (Sing X)).f n ≫ ModuleCat.ofHom (rVal (pt X) A n a), by
    rw [← Category.assoc,← Hom.comm,Category.assoc]
    have h : (Ordinary.R.obj (Sing X)).d (n+1) n ≫
        ModuleCat.ofHom (rVal (pt X) A n a) = 0 :=
      ModuleCat.hom_ext (closed (pt X) a)
    rw [h,comp_zero]⟩

lemma normalize_rep (a : MooreCocycle (Sing X) (k+1) A) :
    normalize (representative a) = a := by
  apply Subtype.ext
  dsimp only [normalize]
  rw [representative_val]
  change (inc (Sing X)).f (k+1) ≫ (proj (Sing X)).f (k+1) ≫ a.val = _
  rw [← Category.assoc,← comp_f,split,id_f,Category.id_comp]

lemma ordinary_normalize (a : Cyc X A (k+1)) :
    ordinaryClass (normalize a) = rClass (pt X) A (k+1) a := by
  apply sub_eq_zero.mp
  unfold ordinaryClass
  rw [← map_sub]
  let T := Sing X
  let H : Homotopy (proj T ≫ inc T) (𝟙 (Ordinary.R.obj T)) :=
    (homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := Ordinary.L.obj T)).homotopyInvHomId
  let b : (Ordinary.R.obj T).X (k+1) ⟶ ModuleCat.of ℤ A :=
    ModuleCat.ofHom (rVal (pt X) A (k+1) a)
  have hb : (Ordinary.R.obj T).d (k+2) (k+1) ≫ b = 0 :=
    ModuleCat.hom_ext (closed (pt X) a)
  have e := H.comm (k+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at e
  have e' := congrArg (· ≫ b) e
  simp only [comp_f,id_f,Preadditive.add_comp,Category.assoc,hb,comp_zero,add_zero,Category.id_comp] at e'
  apply primitive _ (H.hom k (k+1) ≫ b).hom
  rw [map_sub,representative_val]
  apply eq_sub_iff_add_eq.mpr
  exact congrArg ModuleCat.Hom.hom e'.symm

lemma ordinary_surjective (X : BasedSpace.{u}) (A : Type u) [AddCommGroup A] (k : ℕ) :
    Function.Surjective (ordinaryClass (X := X) (A := A) (k := k)) := by
  intro y
  obtain ⟨a,rfl⟩ := reps (pt X) A (k+1) y
  exact ⟨normalize a,ordinary_normalize a⟩

lemma ordinary_eq (a b : MooreCocycle (Sing X) (k+1) A) :
    ordinaryClass a = ordinaryClass b ↔
    ∃ t : (MC.obj (Sing X)).X k ⟶ ModuleCat.of ℤ A,
      a.val = (MC.obj (Sing X)).d (k+1) k ≫ t + b.val := by
  unfold ordinaryClass
  rw [← sub_eq_zero,← map_sub]
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := OrdinaryProducts.zero_primitive (pt X) _ h
    rw [map_sub,representative_val,representative_val] at hc
    let d : (Ordinary.R.obj (Sing X)).X k ⟶ ModuleCat.of ℤ A := ModuleCat.ofHom c
    have eq : (proj (Sing X)).f (k+1) ≫ a.val - (proj (Sing X)).f (k+1) ≫ b.val =
        (Ordinary.R.obj (Sing X)).d (k+1) k ≫ d := ModuleCat.hom_ext hc
    refine ⟨(inc (Sing X)).f k ≫ d,?_⟩
    rw [← sub_eq_iff_eq_add,← Category.assoc,← Hom.comm,Category.assoc,← eq,
      ← Preadditive.comp_sub,← Category.assoc,← comp_f,split,id_f,Category.id_comp]
  · rintro ⟨t,h⟩
    apply primitive _ ((proj (Sing X)).f k ≫ t).hom
    rw [map_sub,representative_val,representative_val]
    have e : (Ordinary.R.obj (Sing X)).d (k+1) k ≫ (proj (Sing X)).f k ≫ t =
        (proj (Sing X)).f (k+1) ≫ a.val - (proj (Sing X)).f (k+1) ≫ b.val := by
      rw [← Category.assoc,← Hom.comm,Category.assoc,← Preadditive.comp_sub,sub_eq_iff_eq_add.mpr h]
    exact congrArg ModuleCat.Hom.hom e

lemma ordinary_natural (f : BasedMap X Y)
    (a : MooreCocycle (Sing Y) (k+1) A) (b : MooreCocycle (Sing X) (k+1) A)
    (h : b.val = (MC.map (TopCat.toSSet.map (TopCat.ofHom f.hom))).f (k+1) ≫ a.val) :
    ordinaryClass b = pullH f A (k+1) (ordinaryClass a) := by
  let j : Sing X ⟶ Sing Y := TopCat.toSSet.map (TopCat.ofHom f.hom)
  let c : Cyc X A (k+1) := cyclesMap (relPull (pointed f) A) ((k+1 : ℕ) : ℤ) (representative a)
  have hc : normalize c = b := by
    apply Subtype.ext
    dsimp only [normalize,c]
    rw [rVal_pull,representative_val,h]
    change (inc (Sing X)).f (k+1) ≫ (Ordinary.R.map j).f (k+1) ≫
      (proj (Sing Y)).f (k+1) ≫ a.val = _
    rw [← Category.assoc,← comp_f,← inc_nat,comp_f,Category.assoc,← Category.assoc
      ((inc (Sing Y)).f (k+1)),← comp_f,split,id_f,Category.id_comp]
  rw [← hc,ordinary_normalize]
  exact (rClass_pull (pointed f) (representative a)).symm

def singularEvaluation (E : Concentrated V (k+1) A) (a : Sing X ⟶ underlying V) :
    H X A (k+1) := ordinaryClass (classify E _ a)

theorem singular_surjective (E : Concentrated V (k+1) A) (X : BasedSpace.{u}) :
    Function.Surjective (singularEvaluation (X := X) E) :=
  (ordinary_surjective X A k).comp (classify E _).surjective

theorem singular_eq (E : Concentrated V (k+1) A) (a b : Sing X ⟶ underlying V) :
    singularEvaluation E a = singularEvaluation E b ↔ Nonempty (SSet.Homotopy a b) := by
  rw [singularEvaluation,singularEvaluation,ordinary_eq,homotopy_iff E]

end Singular

theorem singular_natural (E : Concentrated V (k+1) A) (f : BasedMap X Y)
    (a : Sing Y ⟶ underlying V) :
    singularEvaluation E (X := X) (TopCat.toSSet.map (TopCat.ofHom f.hom) ≫ a) =
      pullH f A (k+1) (singularEvaluation E a) :=
  ordinary_natural f _ _ (classify_natural E _ a)

theorem singular_add (E : Concentrated V (k+1) A) (a b c : Sing X ⟶ underlying V)
    (h : ∀ i x, c.app i x = (show V.obj i from a.app i x) + (show V.obj i from b.app i x)) :
    singularEvaluation E c = singularEvaluation E a + singularEvaluation E b := by
  let u := representative (classify E _ a)
  let v := representative (classify E _ b)
  have e : normalize (u+v) = classify E _ c := by
    apply Subtype.ext
    rw [classify_add E a b c h]
    have hu := normalize_rep (classify E _ a)
    have hv := normalize_rep (classify E _ b)
    change _ = (classify E _ a).val + (classify E _ b).val
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg Subtype.val hu) (congrArg Subtype.val hv))
    dsimp only [normalize]
    rw [map_add]
    rfl
  unfold singularEvaluation
  rw [← e,ordinary_normalize,map_add]
  rfl

open LinearizeSpec (S realization)
open Linearize (sphereHomeo sphereStep orientedCube)
open scoped unitInterval

theorem positive_model (A : Type u) [AddCommGroup A] (k : ℕ) :
    ∃ (T : SSet.{u}) (p : LinearizeSpec.pt ⟶ T)
      (E : Concentrated (Linearize.Real.moduleSums A p) (k+1) A)
      (e : Linearize.Real.realizedSpace A p ≃ₜ K A (k+1)),
      Subsingleton ((Linearize.Real.moduleSums A p).obj (op ⦋0⦌)) ∧
      e (Linearize.Real.realizedSpace A p).point = (K A (k+1)).point ∧
      (∀ x y : Linearize.Real.Carrier A p, e (x+y) =
        (show LinearizeSpec.SumAt A (LinearizeSpec.S (k+1)).point from e x) +
        (show LinearizeSpec.SumAt A (LinearizeSpec.S (k+1)).point from e y)) ∧
      ∀ (b : A) (t : Fin (k+1) → I),
        e.symm (Linearize.characteristic b (k+1) t) =
        Linearize.Real.sheet A p (op ⦋k+1⦌) (Linearize.Simplex.chart (k+1) t)
          (SingularMoore.forgetN _ (k+1) (E.coord.inv b)) := by
  obtain ⟨T,p,x,hx,_,hlo,hmid,hhi,h,hp,hc⟩ :=
    OrientedSphereModel.model sphereHomeo.{u} (fun j => (sphereStep j).point_eq)
      orientedCube (fun _ => rfl) (fun _ _ => rfl)
      k (Linearize.Simplex.chart (k+1)) Linearize.Simplex.chart_boundary
  let E := sphereCoord p x hx hlo hmid hhi A
  refine ⟨T,p,E,EMLetters.modelHomeo A p h hp,?_,?_,?_,?_⟩
  · exact below (Linearize.Real.moduleSums A p) 0 (hlo 0 (by omega)) (AddEquiv.refl _)
  · exact ((Linearize.linearMap A h h.continuous hp).comp (Linearize.Real.fromReal A p)).point_eq
  · intro u v
    exact map_add ((LinearizeSpec.push A (realization T p).point (S (k+1)).point h).comp
      (Linearize.Real.addEquiv A p).symm.toAddMonoidHom) u v
  intro b t
  refine (Linearize.characteristic_model A p h hp x hc b t).trans ?_
  apply congrArg (Linearize.Real.sheet A p _ _)
  let V := Linearize.Real.moduleSums A p
  let a := SingularMoore.forgetN V (k+1)
  have : Subsingleton (V.obj (op ⦋k⦌)) :=
    below V k (hlo k (by omega)) (AddEquiv.refl _)
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr (full V k)
  let v := LinearizeSpec.symbol A (star p _) x b
  exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id a) v).symm

lemma mooreProjective (T : SSet.{u}) (n : ℕ) : Projective ((MC.obj T).X n) := by
  have := Ordinary.rawProjective T n
  have h : Retract ((MC.obj T).X n) ((Ordinary.R.obj T).X n) :=
    ⟨(inc T).f n,(proj T).f n,by rw [← comp_f,split,id_f]⟩
  exact h.projective

theorem unit_extension (E : Concentrated V (k+1) A) {T : SSet.{u}} (a : T ⟶ underlying V) :
    ∃ b : TopCat.toSSet.obj (SSet.toTop.obj T) ⟶ underlying V,
      Nonempty (SSet.Homotopy (sSetTopAdj.unit.app T ≫ b) a) := by
  let j := sSetTopAdj.unit.app T
  have src := mooreProjective ((𝟭 SSet).obj T)
  have tgt := mooreProjective ((SSet.toTop ⋙ TopCat.toSSet).obj T)
  obtain ⟨e,he⟩ := (ChainComplex.quasiIso_iff_of_projective (MC.map j)).mp
    (KTheoryFoundations.SimplicialHomology.quasiIso_unit_integral T)
  let z := classify E ((𝟭 SSet).obj T) a
  let c : MooreCocycle ((SSet.toTop ⋙ TopCat.toSSet).obj T) (k+1) A :=
    ⟨e.inv.f (k+1) ≫ z.val,by rw [← Category.assoc,← Hom.comm,Category.assoc,z.property,comp_zero]⟩
  refine ⟨(classify E ((SSet.toTop ⋙ TopCat.toSSet).obj T)).symm c,(homotopy_iff E _ _).mpr ?_⟩
  let H := e.homotopyHomInvId
  refine ⟨H.hom k (k+1) ≫ z.val,?_⟩
  rw [classify_natural,Equiv.apply_symm_apply]
  change (MC.map j).f (k+1) ≫ e.inv.f (k+1) ≫ z.val = _
  rw [← he,← Category.assoc,← comp_f]
  have eq := H.comm (k+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at eq
  have h := congrArg (· ≫ z.val) eq
  simp only [Preadditive.add_comp, Category.assoc, z.property, comp_zero, add_zero,
    id_f, Category.id_comp] at h
  exact h

def RealizesClass (E : Concentrated V (k+1) A) (Y : BasedSpace.{u})
    (e : SSet.toTop.obj (underlying V) ≃ₜ Y) (y : H Y A (k+1)) : Prop :=
  ∃ b : Sing Y ⟶ underlying V, singularEvaluation E b = y ∧
    Nonempty (SSet.Homotopy (sSetTopAdj.unit.app (underlying V) ≫
      TopCat.toSSet.map (TopCat.ofHom (⟨e,e.continuous⟩ : C(SSet.toTop.obj (underlying V),Y.space))) ≫ b) (𝟙 (underlying V)))

theorem realizesClass_exists (E : Concentrated V (k+1) A) (Y : BasedSpace.{u})
    (e : SSet.toTop.obj (underlying V) ≃ₜ Y) :
    ∃ y, RealizesClass E Y e y := by
  obtain ⟨b,h⟩ := unit_extension E (𝟙 (underlying V))
  let f : SSet.toTop.obj (underlying V) ⟶ Y.space := TopCat.ofHom (⟨e,e.continuous⟩ : C(SSet.toTop.obj (underlying V),Y.space))
  let g : Y.space ⟶ SSet.toTop.obj (underlying V) := TopCat.ofHom ⟨e.symm,e.symm.continuous⟩
  have fg : f ≫ g = 𝟙 _ := by ext x; exact e.symm_apply_apply x
  refine ⟨_, TopCat.toSSet.map g ≫ b, rfl, ?_⟩
  change Nonempty (SSet.Homotopy (_ ≫ TopCat.toSSet.map f ≫ TopCat.toSSet.map g ≫ b) _)
  rw [← Category.assoc (TopCat.toSSet.map f), ← Functor.map_comp,fg,TopCat.toSSet.map_id,Category.id_comp]
  exact h

open scoped unitInterval Simplicial

def Positive (y : H (K A (k+1)) A (k+1)) : Prop :=
  ∃ (T : SSet.{u}) (p : LinearizeSpec.pt ⟶ T)
    (E : Concentrated (Linearize.Real.moduleSums A p) (k+1) A)
    (e : Linearize.Real.realizedSpace A p ≃ₜ K A (k+1)),
    RealizesClass E _ e y ∧
    Subsingleton ((Linearize.Real.moduleSums A p).obj (op ⦋0⦌)) ∧
      e (Linearize.Real.realizedSpace A p).point = (K A (k+1)).point ∧
      (∀ x y : Linearize.Real.Carrier A p, e (x+y) =
        (show LinearizeSpec.SumAt A (LinearizeSpec.S (k+1)).point from e x) +
        (show LinearizeSpec.SumAt A (LinearizeSpec.S (k+1)).point from e y)) ∧
    ∀ (b : A) (t : Fin (k+1) → I),
      e.symm (Linearize.characteristic b (k+1) t) =
      Linearize.Real.sheet A p (op ⦋k+1⦌) (Linearize.Simplex.chart (k+1) t)
        (SingularMoore.forgetN _ (k+1) (E.coord.inv b))

theorem positive_exists (A : Type u) [AddCommGroup A] (k : ℕ) :
    ∃ y : H (K A (k+1)) A (k+1), Positive y := by
  obtain ⟨T,p,E,e,hv,hp,hc⟩ := positive_model A k
  obtain ⟨y,hy⟩ := realizesClass_exists E (K A (k+1)) e
  exact ⟨y,T,p,E,e,hy,hv,hp,hc⟩

def candidate (A : Type u) [AddCommGroup A] (n : ℕ) : H (K A n) A n :=
  match n with
  | 0 => rClass (pt (K A 0)) A 0 (universal_zero A).choose
  | k+1 => (positive_exists A k).choose

theorem candidate_positive (A : Type u) [AddCommGroup A] (k : ℕ) :
    Positive (A := A) (k := k) (candidate A (k+1)) :=
  (positive_exists A k).choose_spec

theorem candidate_normalized : Normalized candidate.{u} :=
  fun A _ => ⟨(universal_zero A).choose,rfl,(universal_zero A).choose_spec.1⟩

/-- The discrete level evaluates zero-cocycles. In positive degree, transfer
the normalized Moore classification across the pointed additive realization. -/
theorem candidate_represents : Represents candidate.{u} := by
  intro A _ n X hX
  cases n with
  | zero =>
    obtain ⟨hc,hbij⟩ := (universal_zero A).choose_spec
    refine ⟨Equiv.ofBijective _ (hbij X hX),fun _ => rfl,?_,?_⟩
    · exact zero_add (universal_zero A).choose hc
    · intro Y a f
      exact pull_comp a f (candidate A 0)
  | succ k =>
    obtain ⟨T,p,E,e,⟨b,hb,hr⟩,hv,hp,ha,_⟩ := candidate_positive A k
    let V := Linearize.Real.moduleSums A p
    have h := EMRealization.transfer A k V hv e
      ((congrArg e (Linearize.Real.sheet_zero A p (op ⦋0⦌) Classical.ofNonempty)).trans hp)
      (fun i x y t => (congrArg e (Linearize.Real.sheet_add A p i t x y)).trans (ha _ _))
      (fun U => singularEvaluation (X := U) E)
      (singular_surjective E) (fun f a => singular_natural E f a)
      (fun _ a c d => singular_add E a c d) (fun _ => singular_eq E) b hr X hX
    dsimp only at h
    rw [hb] at h
    exact h

end MooreClassification

/-- Choose the normalization once for the whole coefficient family.
The structure maps and bilinear pairings act on this same family. -/
theorem classification : EMRepresentSpec.classification.{u} := by
  obtain ⟨ι,h0,hr,hc,hs⟩ := EMNormalization.normalize MooreClassification.candidate
    MooreClassification.candidate_normalized MooreClassification.candidate_represents
  have h := suspension_of_universal (ι := ι) hs
  refine ⟨ι,h0,hr,hc,h,boundary_of_suspension h,products_of_universal ?_⟩
  intro A B C _ _ _ m p q
  exact EMExternal.universal ι h0 hr hc h A B C m p q (pairing m p q)
    (fun x y => pair_formula m x y)

end IndexGeometry.TOP05.EMRepresent
