import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCapPull
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EquivariantPrismChains
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
namespace IndexGeometry.TOP08.ThickCap
open LocalSpec DualCells FlagComparison ContinuousMap P202Specs.SingularChains
open scoped unitInterval
universe v
namespace Pull
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {L : System.{0,v} X} {M : System.{0,v} Y} {T : System.{0,v} Z}
  {n k : ℕ} {f : C(Y,X)} {g : C(Z,Y)}

lemma vac (a : Co L n) : vanishes L ∅ a := fun _ h => (h (base n)).elim

/-- Fibre identifications compatible with transport to each face. -/
structure Lift (f : C(Y,X)) (L : System.{0,v} X) (M : System.{0,v} Y) where
  e : ∀ y, L.F (f y) ≃+ M.F y
  comm : ∀ {n} (s : S Y (n+1)) (i : Fin (n+2)) a,
    (edge M s i).symm (e _ a) = e _ ((edge L (mapped f s) i).symm a)

def Lift.act (u : Lift f L M) (a : Co L n) : Co M n := fun s => u.e _ (a (mapped f s))

def Lift.comp (u : Lift f L M) (w : Lift g M T) : Lift (f.comp g) L T where
  e z := (u.e (g z)).trans (w.e z)
  comm s i a := by
    exact (w.comm s i _).trans (congrArg (w.e (pt s)) (u.comm (mapped g s) i a))

lemma Lift.delta (u : Lift f L M) (a : Co L n) :
    δ M (u.act a) = u.act (δ L a) := by
  funext s
  unfold δ act
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrArg ((-1 : ℤ)^i.val • ·) (u.comm s i _)).trans (map_zsmul _ _ _).symm

lemma Lift.closed (u : Lift f L M) {a : Co L n} (h : cocycle L ∅ a) :
    cocycle M ∅ (u.act a) := by
  refine ⟨vac _, ?_⟩
  rw [u.delta,h.2]
  exact funext fun _ => map_zero _

lemma Lift.ex (u : Lift f L M) {a : Co L n} (h : exactCo L ∅ a) :
    exactCo M ∅ (u.act a) := by
  cases n with
  | zero =>
    change a = 0 at h
    rw [h]
    exact funext fun _ => map_zero _
  | succ n =>
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨_,vac _,u.delta b⟩

def Good (u : Lift f L M) : Prop :=
  ∀ {n : ℕ}, (∀ a : Co L n, cocycle L ∅ a → exactCo M ∅ (u.act a) → exactCo L ∅ a) ∧
    ∀ b : Co M n, cocycle M ∅ b → ∃ a : Co L n, cocycle L ∅ a ∧ exactCo M ∅ (b - u.act a)

def Lift.inv (u : Lift (.id X) L L) : Lift (.id X) L L where
  e x := (u.e x).symm
  comm s i a := by
    apply (u.e (pt s)).injective
    exact ((u.comm s i _).symm.trans (congrArg (edge L s i).symm
      ((u.e (pt (face i s))).apply_symm_apply a))).trans ((u.e (pt s)).apply_symm_apply _).symm

lemma idGood (u : Lift (.id X) L L) : Good u := by
  intro n
  constructor
  · intro a _ h
    have h' := u.inv.ex h
    rwa [show u.inv.act (u.act a) = a from funext fun s => (u.e _).symm_apply_apply _] at h'
  · intro b hb
    refine ⟨_,u.inv.closed hb,?_⟩
    rw [show u.act (u.inv.act b) = b from funext fun s => (u.e _).apply_symm_apply _,sub_self]
    cases n with
    | zero => exact rfl
    | succ n => exact ⟨0,vac _,by funext s; simp [δ]⟩

lemma diff {a b : Co L n} (h : exactCo L ∅ a) (j : exactCo L ∅ b) :
    exactCo L ∅ (a-b) := by
  cases n with
  | zero =>
    change a = 0 at h
    change b = 0 at j
    rw [h,j,sub_self]
    rfl
  | succ n =>
    obtain ⟨c,_,rfl⟩ := h
    obtain ⟨d,_,rfl⟩ := j
    exact ⟨_,vac _,delta_sub c d⟩

lemma sumExact {a b : Co L n} (h : exactCo L ∅ a) (j : exactCo L ∅ b) :
    exactCo L ∅ (a+b) := by
  have q := diff h (diff (diff h h) j)
  rwa [sub_self,zero_sub,sub_neg_eq_add] at q

lemma goodCongr {f' : C(Y,X)} {u : Lift f L M} {w : Lift f' L M} (h : Good u)
    (e : ∀ {n} (a : Co L n), cocycle L ∅ a → exactCo M ∅ (u.act a - w.act a)) :
    Good w := by
  intro n
  constructor
  · intro a ha hw
    apply (h (n := n)).1 a ha
    simpa only [sub_add_cancel] using sumExact (e a ha) hw
  · intro b hb
    obtain ⟨a,ha,t⟩ := (h (n := n)).2 b hb
    refine ⟨a,ha,?_⟩
    simpa only [sub_add_sub_cancel] using sumExact t (e a ha)

def track {g : C(Y,X)} (H : f.Homotopy g) (L : System.{0,v} X) :
    Lift f L (pull g L) where
  e y := L.transport (.mk (H.evalAt y))
  comm := by
    intro n s i a
    let p := (PathConnectedSpace.somePath (base (n+1)) (faceInclusion i (base n))).map
      (DualCells.eval s).continuous
    let x := pt s
    let y := pt (face i s)
    let F := Path.Homotopic.Quotient.mk (p.map f.continuous)
    let G := Path.Homotopic.Quotient.mk (p.map g.continuous)
    let A := Path.Homotopic.Quotient.mk (H.evalAt x)
    let B := Path.Homotopic.Quotient.mk (H.evalAt y)
    have eq : F.trans B = A.trans G :=
      Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
    change (L.transport G).symm (L.transport B a) =
      L.transport A ((L.transport F).symm a)
    apply (L.transport G).injective
    erw [AddEquiv.apply_symm_apply, ← L.comp, ← eq, L.comp, AddEquiv.apply_symm_apply]
    rfl

abbrev proj (X : Type) [TopologicalSpace X] : C(I × X,X) := .snd
def atTime (t : I) (X : Type) [TopologicalSpace X] : C(X,I × X) :=
  ⟨fun x => (t,x), continuous_const.prodMk continuous_id⟩
def cyl (f : C(Y,X)) : C(I × Y,I × X) := (ContinuousMap.id I).prodMap f

def atLift (t : I) (L : System.{0,v} X) : Lift (atTime t X) (pull (proj X) L) L where
  e _ := AddEquiv.refl _
  comm _ _ _ := rfl

open KTheoryFoundations.EquivariantPrismChains
open private singularPrismLinear singularPrismLinear_apply from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EquivariantPrismChains

abbrev sweep (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X n →ₗ[ℤ] ZChain (I × X) (n+1) := singularPrismLinear (TopCat.of X) n

lemma sweep_nat (f : C(Y,X)) (c : ZChain Y n) :
    pushZ (cyl f) _ (sweep Y n c) = sweep X n (pushZ f n c) := by
  unfold sweep
  rw [singularPrismLinear_apply,singularPrismLinear_apply]
  exact singularPrism_natural (TopCat.ofHom f) n c

lemma sweep_bd (c : ZChain X (n+1)) :
    integralD (I × X) _ (sweep X (n+1) c) =
      pushZ (atTime 1 X) _ c - pushZ (atTime 0 X) _ c - sweep X n (integralD X n c) := by
  unfold sweep
  rw [singularPrismLinear_apply,singularPrismLinear_apply]
  exact singularPrism_boundary (TopCat.of X) n c

lemma sweep_bd_zero (c : ZChain X 0) :
    integralD (I × X) _ (sweep X 0 c) =
      pushZ (atTime 1 X) _ c - pushZ (atTime 0 X) _ c := by
  unfold sweep
  rw [singularPrismLinear_apply]
  exact singularPrism_boundary_zero (TopCat.of X) c

/-- Trivialize over the parameter simplex, ignoring the time coordinate. -/
def test (L : System.{0,v} X) (s : S X n) (a : Co (pull (proj X) L) k) :
    ZChain (I × D n) k →ₗ[ℤ] L.F (pt s) :=
  Finsupp.linearCombination ℤ fun t =>
    (move L s (base n) (pt t).2).symm (a (mapped (cyl (DualCells.eval s)) t))

lemma test_unit (s : S X n) (a : Co (pull (proj X) L) k) (t : S (I × D n) k) :
    test L s a (unitChain t) =
      (move L s (base n) (pt t).2).symm (a (mapped (cyl (DualCells.eval s)) t)) := by
  rw [test,unitChain,Finsupp.linearCombination_single,one_smul]

lemma test_end (s : S X n) (a : Co (pull (proj X) L) n) (t : I) :
    test L s a (pushZ (atTime t (D n)) _ (unitChain (standard n))) =
      (atLift t L).act a s := by
  rw [pushZ_unit,test_unit]
  exact move_self L s (base n) _

lemma test_bd (s : S X n) {a : Co (pull (proj X) L) k}
    (ha : δ (pull (proj X) L) a = 0) (z : ZChain (I × D n) (k+1)) :
    test L s a (integralD _ k z) = 0 := by
  refine evaluate_zero ((test L s a).comp (integralD _ k)) z ?_
  intro t _
  rw [LinearMap.comp_apply,unitChain,integralD_one,map_sum]
  let r := mapped (cyl (DualCells.eval s)) t
  have E := congrFun ha r
  change (∑ i : Fin (k+2), (-1 : ℤ)^i.val •
    (edge (pull (proj X) L) r i).symm (a (face i r))) = 0 at E
  have G := congrArg (move L s (base n) (pt t).2).symm E
  erw [map_zero,map_sum] at G
  refine Eq.trans (Finset.sum_congr rfl ?_) G
  intro i _
  erw [map_zsmul,map_zsmul,test_unit]
  have H := move_comp L s ((proj (D n)).comp (DualCells.eval t)) (base n)
    (base _) (faceInclusion i (base k))
  exact congrArg (_ • ·) (congrArg (fun e : L.F (pt s) ≃+ L.F (pt (face i r)).2 =>
      e.symm (a (face i r))) H.symm)

lemma test_face (s : S X (n+1)) (i : Fin (n+2)) (a : Co (pull (proj X) L) k)
    (z : ZChain (I × D n) k) :
    (edge L s i).symm (test L (face i s) a z) =
      test L s a (pushZ (cyl (faceInclusion i)) k z) := by
  rw [basis_expansion z,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,pushZ_unit,test_unit,test_unit]
  have H := move_comp L s (faceInclusion i) (base _) (base _) (pt t).2
  let r := mapped (cyl (DualCells.eval (face i s))) t
  exact congrArg (_ • ·) (congrArg (fun e : L.F (pt s) ≃+ L.F (pt r).2 =>
      e.symm (a r)) H)

def primitive (a : Co (pull (proj X) L) (n+1)) : Co L n := fun s =>
  test L s a (sweep (D n) n (unitChain (standard n)))

lemma primitive_delta (a : Co (pull (proj X) L) (n+1)) (s : S X (n+1)) :
    δ L (primitive a) s = test L s a (sweep (D (n+1)) n
      (integralD _ n (unitChain (standard (n+1))))) := by
  rw [δ,unitChain,integralD_one,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul,primitive,test_face,sweep_nat,pushZ_unit]
  rfl

theorem ends {a : Co (pull (proj X) L) n} (h : cocycle (pull (proj X) L) ∅ a) :
    exactCo L ∅ ((atLift 1 L).act a - (atLift 0 L).act a) := by
  cases n with
  | zero =>
    rw [exactCo]
    funext s
    have E := test_bd s h.2 (sweep (D 0) 0 (unitChain (standard 0)))
    rw [sweep_bd_zero,map_sub,test_end,test_end] at E
    exact E
  | succ n =>
    refine ⟨primitive a,vac _,?_⟩
    funext s
    have E := test_bd s h.2 (sweep (D (n+1)) (n+1) (unitChain (standard (n+1))))
    rw [sweep_bd,map_sub,map_sub,test_end,test_end] at E
    exact (primitive_delta a s).trans (sub_eq_zero.mp E).symm

lemma Lift.sub (u : Lift f L M) (a b : Co L n) :
    u.act (a-b) = u.act a - u.act b := funext fun _ => map_sub _ _ _

lemma combine {a b c : Co L n} (h : exactCo L ∅ (a-b)) (j : exactCo L ∅ (b-c)) :
    exactCo L ∅ (a-c) := by
  simpa only [sub_add_sub_cancel] using sumExact h j

lemma goodComp {u : Lift f L M} {w : Lift g M T} (hu : Good u) (hw : Good w) :
    Good (u.comp w) := by
  intro n
  constructor
  · intro a ha h
    exact (hu (n := n)).1 a ha ((hw (n := n)).1 _ (u.closed ha) h)
  · intro c hc
    obtain ⟨b,hb,t⟩ := (hw (n := n)).2 c hc
    obtain ⟨a,ha,s⟩ := (hu (n := n)).2 b hb
    have e := w.ex s
    rw [w.sub] at e
    exact ⟨a,ha,combine t e⟩

/-- Changing the fibre identifications amounts to a coefficient automorphism. -/
def changeLift (u w : Lift f L M) : Lift (.id Y) M M where
  e y := (u.e y).symm.trans (w.e y)
  comm s i a := by
    refine (w.comm s i ((u.e _).symm a)).trans (congrArg (w.e (pt s)) ?_)
    apply (u.e (pt s)).injective
    exact ((u.comm s i _).symm.trans (congrArg (edge M s i).symm
      ((u.e (pt (face i s))).apply_symm_apply a))).trans ((u.e (pt s)).apply_symm_apply _).symm

lemma goodChange {u : Lift f L M} (hu : Good u) (w : Lift f L M) : Good w := by
  refine goodCongr (u := u.comp (changeLift u w)) (goodComp hu (idGood _)) ?_
  intro n a ha
  have e : (u.comp (changeLift u w)).act a = w.act a :=
    funext fun s => congrArg (w.e (pt s)) ((u.e _).symm_apply_apply _)
  rw [e,sub_self]
  cases n with
  | zero => rfl
  | succ n => exact ⟨0,vac _,by funext s; simp [δ]⟩

lemma goodIdEq {f : C(X,X)} (e : f = .id X) (u : Lift f L L) : Good u := by
  subst f
  exact idGood u

/-- Move from the current cylinder time to time one. -/
def toEnd {f : C(X,X)} (H : f.Homotopy (.id X)) :
    H.toContinuousMap.Homotopy (proj X) where
  toFun z := H (max z.1 z.2.1,z.2.2)
  continuous_toFun := H.continuous.comp
    ((continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  map_zero_left z := by
    change H (max (0 : I) z.1,z.2) = H z
    rw [max_eq_right (show (0 : I) ≤ z.1 from z.1.property.1)]
  map_one_left z := by
    change H (max (1 : I) z.1,z.2) = z.2
    rw [max_eq_left (show z.1 ≤ (1 : I) from z.1.property.2)]
    exact H.map_one_left _

lemma homGood {f : C(X,X)} (H : f.Homotopy (.id X)) (u : Lift f L L) : Good u := by
  let w := track (toEnd H) L
  have e₁ : H.toContinuousMap.comp (atTime 1 X) = .id X :=
    ContinuousMap.ext fun x => H.map_one_left x
  have e₀ : H.toContinuousMap.comp (atTime 0 X) = f :=
    ContinuousMap.ext fun x => H.map_zero_left x
  have g₁ : Good (w.comp (atLift 1 L)) := goodIdEq e₁ (w.comp (atLift 1 L))
  have g₀ : Good (w.comp (atLift 0 L)) :=
    goodCongr (w := w.comp (atLift 0 L)) g₁
      (fun a ha => ends (w.closed ha))
  revert u
  rw [← e₀]
  exact goodChange g₀

/-- The two homotopies need no coherence condition. Each composite induces
an automorphism, which suffices for the two separate halves of bijectivity. -/
theorem equivGood (r : HomotopyEquiv Y X) (u : Lift r.toFun L (pull r.toFun L)) :
    Good u := by
  obtain ⟨H⟩ := r.right_inv
  obtain ⟨K⟩ := r.left_inv
  let w : Lift r.invFun (pull r.toFun L) L :=
    { e := (track H L).e
      comm := fun s i a => (track H L).comm s i a }
  intro n
  constructor
  · intro a ha h
    exact (homGood H (u.comp w) (n := n)).1 a ha (w.ex h)
  · intro b hb
    obtain ⟨c,hc,e⟩ := (homGood K (w.comp u) (n := n)).2 b hb
    exact ⟨_,w.closed hc,e⟩

def sign (A : Type v) [AddCommGroup A] (d : ℕ) : A ≃+ A where
  toFun a := (-1 : ℤ)^d • a
  invFun a := (-1 : ℤ)^d • a
  left_inv a := by rcases neg_one_pow_eq_or ℤ d with h|h <;> simp [h]
  right_inv a := by rcases neg_one_pow_eq_or ℤ d with h|h <;> simp [h]
  map_add' _ _ := smul_add _ _ _

def signed (f : C(Y,X)) (L : System.{0,v} X) (d : ℕ) : Lift f L (pull f L) where
  e y := sign (L.F (f y)) d
  comm s i a := map_zsmul (edge L (mapped f s) i).symm _ a

end Pull

theorem pullProof : pullComparison.{v} := by
  intro N X _ _ r L k p
  let u := Pull.signed r.toFun L (k*p)
  obtain ⟨inj,sur⟩ := Pull.equivGood r u (n := p)
  exact ⟨fun a ha => ⟨u.closed ha, inj a ha, fun h => u.ex h⟩, sur⟩

end IndexGeometry.TOP08.ThickCap
