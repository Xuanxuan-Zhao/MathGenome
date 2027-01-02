import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Counit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Equiv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismE2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsRelativeLaws
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismProducts

noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Filtered.Complex.add
set_option maxHeartbeats 1500000
variable {B : Type} [TopologicalSpace B] {b : B}

lemma origin_constant (x : Co b) (hx : x ∈ Cycle b 0 0) :
    ∃ c, ∀ u, x 0 0 u = c := by
  have H : TopCat.Homotopy
      (RowHomotopy.constMap (X := TopCat.of (Rows b 0)) (rowPoint b 0)) (𝟙 _) :=
    contraction b 0
  obtain ⟨c,hc⟩ := RowHomotopy.zero_value H (fun s => x 0 0 (ofRow s)) (by
    intro s
    simp only [of_face]
    have h : D b x ∈ pieces b false 2 1 := hx.2
    have e : D b x 1 0 (ofRow s) = 0 := by
      by_contra hn
      have hh : (2 : ℤ) ≤ ↑(1 : ℕ) := (h _ _ _ hn).2
      omega
    change dh x 1 0 _ + dv x 1 0 _ = 0 at e
    simpa only [dh,dv,add_zero] using e)
  exact ⟨c,fun u => by simpa only [of_to] using hc (toRow u)⟩

lemma origin_null {x : Co b} (hx : x ∈ (total b false).N 0 0 2) : x = 0 := by
  obtain ⟨a,ha,y,hy,rfl⟩ := (total b false).memN.mp hx
  have h := (total b false).bounded (by decide : (0 : ℤ) < 0+1) a ha.1
  have g : y ∈ (total b false).F 0 (0-1) := by
    rw [← (total b false).full (by decide : (0:ℤ)-2+1 ≤ 0)]
    exact hy.1
  rw [h,(total b false).bounded (by decide : (0:ℤ)-1 < 0) y g,map_zero,zero_add]

def originMap (b : B) : Page b 0 0 →+ ZMod 2 :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk'
    (fun x : Cycle b 0 0 => (show Co b from x.val) 0 0 (baseCell b 0 0))
    (fun _ _ => rfl)) (by
      intro x hx
      exact congrArg (fun y : Co b => y 0 0 (baseCell b 0 0)) (origin_null hx))

lemma origin_unit (b : B) : originMap b (one₂ b) = 1 := by
  rw [one₂,class_eq (laws b).identity.1]
  change one b 0 0 (baseCell b 0 0) = 1
  simp [one]

lemma origin_bij (b : B) : Function.Bijective (originMap b) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x,hx,rfl⟩ := reprPage z
    rw [class_eq hx]
    change x 0 0 (baseCell b 0 0) = 0 → _
    intro h
    obtain ⟨c,hc⟩ := origin_constant x hx
    rw [hc] at h
    have he : x = 0 := by
      funext p q u
      change x p q u = 0
      by_contra hn
      have ht : (p : ℤ) + q = 0 := (hx.1 p q u hn).1
      obtain rfl : p = 0 := by omega
      obtain rfl : q = 0 := by omega
      exact hn ((hc u).trans h)
    exact (total b false).mk_zero.mpr (he.symm ▸ AddSubgroup.zero_mem _)
  · intro c
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) c with rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨one₂ b,origin_unit b⟩

def origin (b : B) : Page b 0 0 ≃+ ZMod 2 := AddEquiv.ofBijective _ (origin_bij b)

lemma Basis.nonzero {J T : Type} [AddCommGroup T] {z : J → T} (hz : Basis z) (j : J) :
    z j ≠ 0 := by
  intro he
  have h : Finsupp.single j (1 : ZMod 2) = 0 := hz.1 (by simp [he])
  exact one_ne_zero (Finsupp.single_eq_zero.mp h)

lemma Basis.inj {J T : Type} [AddCommGroup T] {z : J → T} (hz : Basis z) :
    Function.Injective z := by
  intro i j h
  apply Finsupp.single_left_injective (one_ne_zero : (1 : ZMod 2) ≠ 0)
  apply hz.1
  simp [h]

lemma mixed_negative (n : ℕ) (p q : ℤ) (hq : q < 0) : Mixed n p q := by
  intro J _ z hz
  have hs (i : ℤ) : Subsingleton (E n i q) :=
    (total (base n) false).outside 2 i q (.inr hq)
  have : IsEmpty J := ⟨fun j => hz.nonzero j ((hs 0).elim _ _)⟩
  refine ⟨AddEquiv.ofBijective (0 : E n p q →+ (J →₀ E n p 0))
    ⟨fun _ _ _ => (hs p).elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩,?_⟩
  exact fun j => isEmptyElim j

lemma mixed_zero (n : ℕ) (p : ℤ) : Mixed n p 0 := by
  intro J _ z hz
  let b := base n
  have hu : originMap b (one₂ b) = 1 := origin_unit _
  have he (j : J) : z j = one₂ b := by
    apply (origin_bij b).1
    rw [hu]
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (originMap b (z j)) with h|h
    · exact (hz.nonzero j ((map_eq_zero_iff _ (origin_bij b).1).mp h)).elim
    exact h
  have : Subsingleton J := ⟨fun i j => hz.inj ((he i).trans (he j).symm)⟩
  have hj : Nonempty J := by
    by_contra! h
    obtain ⟨a,ha⟩ := hz.2 (one₂ b)
    rw [Subsingleton.elim a 0] at ha
    have h0 : (0 : E n 0 0) = one₂ b := by simpa using ha
    rw [← h0,map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨j⟩ := hj
  let e : (J →₀ E n p 0) ≃+ E n p 0 :=
    { Finsupp.uniqueEquiv j with map_add' := fun _ _ => rfl }
  refine ⟨e.symm,fun i a => ?_⟩
  rw [Subsingleton.elim i j,he]
  change mul₂ (unit₂ b) ⟨p,0,a⟩ = Graded.mk p 0 ((Finsupp.single j a) j)
  rw [Finsupp.single_eq_same]
  exact ((laws b).units _).1

open scoped unitInterval
open P202Specs.SingularChains (Simplex simplexEquiv)
variable {p q : ℕ}

local instance deltaT2 (m : ℕ) : T2Space (Δ m) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).t2Space

abbrev Sections (b : B) (s : C(Δ p,B)) :=
  {f : C(Δ p × I,B) // (∀ x, f (x,0) = b) ∧ ∀ x, f (x,1) = s x}

def target (u : Cell b p q) : C(Δ p,B) :=
  ⟨fun x => u.eval (x,.single 0,1), by fun_prop⟩

def fromSection {s : C(Δ p,B)} (v : Simplex (TopCat.of (Sections b s)) q) :
    Cell b p q where
  eval := ⟨fun z => (simplexEquiv _ _ v z.2.1).val (z.1,z.2.2),by
    apply Continuous.eval <;> fun_prop⟩
  start x y := (simplexEquiv _ _ v y).property.1 x
  finish x y z := ((simplexEquiv _ _ v y).property.2 x).trans
    ((simplexEquiv _ _ v z).property.2 x).symm

lemma target_fromSection {s : C(Δ p,B)} (v : Simplex (TopCat.of (Sections b s)) q) :
    target (fromSection v) = s :=
  ContinuousMap.ext fun x => (simplexEquiv _ _ v (.single 0)).property.2 x

def toSection (u : Cell b p q) {s : C(Δ p,B)} (h : target u = s) :
    Simplex (TopCat.of (Sections b s)) q :=
  let g : C(Δ q × Δ p × I,B) := ⟨fun z => u.eval (z.2.1,z.1,z.2.2),by fun_prop⟩
  (simplexEquiv _ _).symm ⟨fun y => ⟨g.curry y,fun x => u.start x y,
    fun x => (u.finish x y (.single 0)).trans (DFunLike.congr_fun h x)⟩,
    g.curry.continuous.subtype_mk _⟩

lemma from_toSection (u : Cell b p q) {s : C(Δ p,B)} (h : target u = s) :
    fromSection (toSection u h) = u := by
  apply Cell.ext
  intro x y t
  change (simplexEquiv _ _ (toSection u h) y).val (x,t) = _
  simp only [toSection,Equiv.apply_symm_apply]
  rfl

lemma to_fromSection {s : C(Δ p,B)} (v : Simplex (TopCat.of (Sections b s)) q) :
    toSection (fromSection v) (target_fromSection v) = v := by
  apply (simplexEquiv _ _).injective
  simp only [toSection,Equiv.apply_symm_apply]
  rfl

lemma fromSection_face {s : C(Δ p,B)} (v : Simplex (TopCat.of (Sections b s)) (q+1))
    (i : Fin (q+2)) :
    fromSection (P202Specs.SingularChains.face i v) = vface i (fromSection v) := by
  apply Cell.ext
  intro x y t
  change (simplexEquiv _ _ (P202Specs.SingularChains.face i v) y).val (x,t) = _
  rw [P202.SingularChains.simplexEquiv_face]
  rfl

lemma leading_closed {x : Co b} (hx : x ∈ Cycle b p q) (u : Cell b p (q+1)) :
    ∑ i, x p q (vface i u) = 0 := by
  have lo : x ∈ pieces b false p (p+q) := hx.1
  have hi : D b x ∈ pieces b false (p+2) (p+q+1) := hx.2
  have h : D b x p (q+1) u = 0 := by
    by_contra hn
    have he : (p : ℤ)+2 ≤ p := (hi _ _ _ hn).2
    omega
  have e : dh x p (q+1) u = 0 := by
    cases p with
    | zero => rfl
    | succ r =>
      apply Finset.sum_eq_zero
      intro i _
      by_contra hn
      have he : (↑(r+1 : ℕ) : ℤ) ≤ r := (lo r _ (hface i u) hn).2
      omega
  change dh x p (q+1) u + dv x p (q+1) u = 0 at h
  rw [e, zero_add] at h
  exact h

lemma section_closed {x : Co b} (hx : x ∈ Cycle b p q) {s : C(Δ p,B)}
    (v : Simplex (TopCat.of (Sections b s)) (q+1)) :
    ∑ i, x p q (fromSection (P202Specs.SingularChains.face i v)) = 0 := by
  simp only [fromSection_face]
  exact leading_closed hx _

lemma vertical_face {n j : ℕ} (h : SpectrumProof)
    (s : Simplex (EMRepresentSpec.K (ZMod 2) n).space (j+1)) (i : Fin (j+2)) :
    vertical h (P202Specs.SingularChains.face i s) = vface i (vertical h s) := by
  apply Cell.ext
  intro x y t
  simp only [vertical,P202.SingularChains.simplexEquiv_face,ContinuousMap.coe_mk]
  rfl

lemma vertical_closed {n j : ℕ} (h : SpectrumProof)
    {x : Co (base n)} (hx : x ∈ (total (base n) false).Z j 0 2)
    (s : Simplex (EMRepresentSpec.K (ZMod 2) n).space (j+1)) :
    ∑ i, x 0 j (vertical h (P202Specs.SingularChains.face i s)) = 0 := by
  simp only [vertical_face]
  have hc : x ∈ Cycle (base n) (↑(0 : ℕ)) j := by simpa [Cycle] using hx
  exact leading_closed hc _

lemma endpoint_face (u : Cell b (p+1) q) (i : Fin (p+2)) :
    endpoint (hface i u) = P202Specs.SingularChains.face i (endpoint u) := by
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_face]
  simp only [endpoint,Equiv.apply_symm_apply]
  rfl

lemma endpoint_vertical (u : Cell b p (q+1)) (i : Fin (q+2)) :
    endpoint (vface i u) = endpoint u := by
  apply (simplexEquiv _ _).injective
  simp only [endpoint,Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun x => u.finish x _ _

def liftBase (b : B) (f : Simplex (TopCat.of B) p → ZMod 2) : Co b :=
  atCell p 0 fun u => f (endpoint u)

lemma lift_mem (b : B) (f : Simplex (TopCat.of B) p → ZMod 2) :
    liftBase b f ∈ pieces b false p p := by
  intro i j u hn
  by_cases h : i ≠ p ∨ j ≠ 0
  · exact (hn (congrFun (at_else _ h) u)).elim
  push Not at h
  simp [h]

lemma lift_D (b : B) (f : Simplex (TopCat.of B) p → ZMod 2) :
    D b (liftBase b f) = liftBase b (p := p+1)
      (fun s => ∑ i, f (P202Specs.SingularChains.face i s)) := by
  funext i j u
  change dh _ i j u + dv _ i j u = _
  have hv : dv (liftBase b f) i j u = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      by_cases h : i ≠ p ∨ j ≠ 0
      · exact Finset.sum_eq_zero fun k _ => congrFun (at_else _ h) (vface k u)
      push Not at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [dv,liftBase,at_same,endpoint_vertical,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,cancel]
  rw [hv,add_zero]
  cases i with
  | zero =>
    exact (congrFun (at_else _ (Or.inl (Nat.zero_ne_add_one p))) u).symm
  | succ i =>
    by_cases h : i ≠ p ∨ j ≠ 0
    · have g : i+1 ≠ p+1 ∨ j ≠ 0 := by omega
      unfold liftBase; rw [at_else _ g]
      exact Finset.sum_eq_zero fun k _ => congrFun (at_else _ h) (hface k u)
    push Not at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [dh,liftBase,at_same,endpoint_face]

lemma rel_closed {P : P202Specs.RelativeSingularChains.Pair.{0}}
    (a : (ProductSpec.RC P (ZMod 2)).cycles (p : ℤ)) (s : Simplex P.space (p+1)) :
    ∑ i, ProductSpec.rVal P _ p a (Finsupp.single (P202Specs.SingularChains.face i s) 1) = 0 := by
  have h := DFunLike.congr_fun (RelativeLaws.closed P a) (Finsupp.single s 1)
  have e := congrArg (ProductSpec.rVal P _ p a) (P202.SingularChains.boundary_single ℤ ℤ P.space p s 1)
  refine Eq.trans ?_ ((Eq.symm e).trans h)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,RowHomotopy.sign]

lemma horizontal_closed {n j : ℕ} (a : Rel (n+1) j) :
    D (base n) (horizontal a) = 0 := by
  let f : Simplex (EMRepresentSpec.K (ZMod 2) (n+1)).space j → ZMod 2 :=
    fun s => ProductSpec.rVal _ _ j a (Finsupp.single s 1)
  change D (base n) (liftBase (base n) f) = 0
  rw [lift_D]
  have e : (fun s : Simplex (EMRepresentSpec.K (ZMod 2) (n+1)).space (j+1) =>
      ∑ i, f (P202Specs.SingularChains.face i s)) = 0 := funext (rel_closed a)
  refine Eq.trans (congrArg (liftBase (base n) (p := j+1)) e) ?_
  funext i k u
  by_cases h : i ≠ j+1 ∨ k ≠ 0
  · exact congrFun (at_else _ h) u
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  simp [liftBase]

lemma horizontal_cycle {n j : ℕ} (a : Rel (n+1) j) :
    horizontal a ∈ Cycle (base n) j 0 := by
  rw [Cycle,Filtered.Complex.memZ,add_zero]
  refine ⟨lift_mem (B := (EMRepresentSpec.K (ZMod 2) (n+1)).space) (base n) (p := j) (fun s => ProductSpec.rVal _ _ j a (Finsupp.single s 1)),?_⟩
  change D (base n) (horizontal a) ∈ pieces _ false _ _
  rw [horizontal_closed]
  exact AddSubgroup.zero_mem _


lemma leading_cup {r s : ℕ} {x y : Co b}
    (hx : x ∈ pieces b false p (p+q)) (hy : y ∈ pieces b false r (r+s))
    (u : Cell b (p+r) (q+s)) :
    cup x y _ _ u =
      x p q (rect u (seg 0 p _ (by omega)) (seg 0 q _ (by omega))) *
      y r s (rect u (seg p r _ le_rfl) (seg q s _ le_rfl)) := by
  let i : Fin (p+r+1) := ⟨p,by omega⟩
  let j : Fin (q+s+1) := ⟨q,by omega⟩
  have unique (a : Fin (p+r+1)) (c : Fin (q+s+1))
      (h : x _ _ (rect u (front a) (front c)) *
        y _ _ (rect u (back a) (back c)) ≠ 0) : a = i ∧ c = j := by
    have h₁ := hx _ _ _ (left_ne_zero_of_mul h)
    have h₂ := hy _ _ _ (right_ne_zero_of_mul h)
    simp only [Bool.false_eq_true,ite_false] at h₁ h₂
    constructor <;> apply Fin.ext <;> dsimp [i,j] <;> omega
  unfold cup
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · congr 1
      apply eval_eq <;> simp [i,j,back,seg,SimplexCategory.mkHom]
    · exact fun c _ hc => Classical.byContradiction fun h => hc (unique i c h).2
  · exact fun a _ ha => Finset.sum_eq_zero fun c _ => Classical.byContradiction fun h => ha (unique a c h).1

open P202Specs.AlexanderWhitney (interval)

lemma endpoint_rect {a m : ℕ} (u : Cell b p q) (h : a+m ≤ p) (g : SMap 0 q) :
    endpoint (rect u (seg a m p h) g) =
      interval (endpoint u) a m h := by
  apply (simplexEquiv _ _).injective
  change simplexEquiv _ _ _ = (simplexEquiv _ _ (endpoint u)).comp (realize (seg a m p h))
  simp only [endpoint,Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun x => u.finish _ _ _

lemma lift_product (b : B) (f : ProductSpec.Co (TopCat.of B) p (ZMod 2))
    (g : ProductSpec.Co (TopCat.of B) q (ZMod 2)) :
    cup (liftBase b (p := p) fun t => f (Finsupp.single t 1))
      (liftBase b (p := q) fun t => g (Finsupp.single t 1)) =
    liftBase b (p := p+q) fun t =>
      ProductSpec.cup (LinearMap.mul ℤ (ZMod 2)) rfl f g (Finsupp.single t 1) := by
  let x := liftBase b (p := p) fun t => f (Finsupp.single t 1)
  let y := liftBase b (p := q) fun t => g (Finsupp.single t 1)
  have hx : x ∈ pieces b false p p := lift_mem _ _
  have hy : y ∈ pieces b false q q := lift_mem _ _
  funext i j u
  by_cases he : i ≠ p+q ∨ j ≠ 0
  · refine Eq.trans ?_ (congrFun (at_else _ he) u).symm
    change cup x y i j u = 0
    by_contra hn
    obtain ⟨ht,hp⟩ := cup_mem hx hy i j u hn
    change (p : ℤ)+q ≤ i at hp
    omega
  push Not at he
  obtain ⟨rfl,rfl⟩ := he
  have hc := leading_cup (q := 0) (s := 0) (by simpa using hx : x ∈ pieces b false p (p+↑(0:ℕ)))
    (by simpa using hy : y ∈ pieces b false q (q+↑(0:ℕ))) u
  refine Eq.trans hc ?_
  simp only [x,y,liftBase,at_same,RelativeLaws.cup_single,endpoint_rect]
  rfl

lemma horizontal_product {n : ℕ} {c : OddPowerSpec.Cups 2 (UniversalHomologySpec.space 2 (n+1))}
    (hc : OddPowerSpec.IsCup c) (a : Rel (n+1) p) (d : Rel (n+1) q) :
    ∃ z : Rel (n+1) (p+q),
      ProductSpec.rClass _ _ _ z = c p q (ProductSpec.rClass _ _ _ a) (ProductSpec.rClass _ _ _ d) ∧
      cup (horizontal a) (horizontal d) = horizontal z := by
  obtain ⟨z,hz,e⟩ := hc p q a d
  refine ⟨z,e,?_⟩
  unfold horizontal
  rw [hz]
  exact lift_product (base n) _ _

lemma vertical_rect {n a m : ℕ} (h : SpectrumProof)
    (s : Simplex (EMRepresentSpec.K (ZMod 2) n).space p) (e : a+m ≤ p) :
    rect (vertical h s) (seg 0 0 0 le_rfl) (seg a m p e) =
      vertical h (interval s a m e) := rfl

lemma vertical_product {n : ℕ} (h : SpectrumProof) {x y : Co (base n)}
    (hx : x ∈ Cycle (base n) 0 p) (hy : y ∈ Cycle (base n) 0 q)
    (s : Simplex (EMRepresentSpec.K (ZMod 2) n).space (p+q)) :
    cup x y 0 (p+q) (vertical h s) =
      x 0 p (vertical h (interval s 0 p (by omega))) *
      y 0 q (vertical h (interval s p q le_rfl)) := by
  exact leading_cup (p := 0) (r := 0) (q := p) (s := q) hx.1 hy.1 (vertical h s)

namespace Sections
variable {s : C(Δ p,B)} {T : Type} [TopologicalSpace T]

def path (u : Sections b s) (x : Δ p) : Path b (s x) :=
  ⟨⟨fun t => u.val (x,t),by fun_prop⟩,u.property.1 x,u.property.2 x⟩

def family (f : ∀ z : T × Δ p, Path b (s z.2)) (hf : Continuous ↿f) :
    C(T,Sections b s) :=
  let g : C(T × Δ p × I,B) := ⟨fun z => f (z.1,z.2.1) z.2.2,
    hf.comp (show Continuous fun z : T × Δ p × I => ((z.1,z.2.1),z.2.2) by fun_prop)⟩
  ⟨fun z => ⟨g.curry z,fun x => (f (z,x)).source,fun x => (f (z,x)).target⟩,
    g.curry.continuous.subtype_mk _⟩

lemma ext {u v : Sections b s} (h : ∀ x t, path u x t = path v x t) : u = v :=
  Subtype.ext (ContinuousMap.ext fun z => h z.1 z.2)

def evaluate (b : B) (s : C(Δ p,B)) (x : Δ p) : C(Sections b s,Path b (s x)) :=
  ⟨fun u => path u x,Path.continuous_uncurry_iff.mp (by
    change Continuous fun z : Sections b s × I => z.1.val (x,z.2)
    apply Continuous.eval <;> fun_prop)⟩

def ray (s : C(Δ p,B)) (x : Δ p) : Path (s (.single 0)) (s x) :=
  ⟨⟨fun t => s (stretch p (t,x)),by fun_prop⟩,by simp [stretch],by simp [stretch]⟩

def extend (b : B) (s : C(Δ p,B)) : C(Path b (s (.single 0)), Sections b s) :=
  family (fun z => z.1.trans (ray s z.2))
    (Path.trans_continuous_family (fun z : Path b (s (.single 0)) × Δ p => z.1) (by
      change Continuous fun z : (Path b (s (.single 0)) × Δ p) × I => z.1.1 z.2
      apply Continuous.eval <;> fun_prop) (fun z => ray s z.2) (by
      change Continuous fun z : (Path b (s (.single 0)) × Δ p) × I =>
        s (stretch p (z.2,z.1.2))
      fun_prop))

def rest (s : C(Δ p,B)) (r : I) (x : Δ p) :
    Path (s (stretch p (r,x))) (s x) :=
  ⟨⟨fun t => s (stretch p (max r t,x)),by fun_prop⟩,
    by dsimp only [ContinuousMap.coe_mk]; rw [max_eq_left (show (0 : I) ≤ r from r.property.1)], by dsimp only [ContinuousMap.coe_mk]; rw [max_eq_right (show r ≤ (1 : I) from r.property.2)]; simp [stretch]⟩

def slide (b : B) (s : C(Δ p,B)) : C(I × Sections b s,Sections b s) :=
  family (fun z => (path z.1.2 (stretch p (z.1.1,z.2))).trans (rest s z.1.1 z.2))
    (Path.trans_continuous_family
      (fun z : (I × Sections b s) × Δ p => path z.1.2 (stretch p (z.1.1,z.2))) (by
        change Continuous fun z : ((I × Sections b s) × Δ p) × I =>
          z.1.1.2.val (stretch p (z.1.1.1,z.1.2),z.2)
        apply Continuous.eval <;> fun_prop)
      (fun z => rest s z.1.1 z.2) (by
        change Continuous fun z : ((I × Sections b s) × Δ p) × I =>
          s (stretch p (max z.1.1.1 z.2,z.1.2))
        fun_prop))

lemma stretch0 (x : Δ p) : stretch p (0,x) = .single 0 := by simp [stretch]
lemma stretch1 (x : Δ p) : stretch p (1,x) = x := by simp [stretch]
lemma zero_max (t : I) : max (0 : I) t = t := max_eq_right t.property.1
lemma one_max (t : I) : max (1 : I) t = 1 := max_eq_left t.property.2

lemma slide_zero (u : Sections b s) : slide b s (0,u) =
    extend b s (path u (.single 0)) := by
  apply ext
  intro x t
  change (path u (stretch p (0,x))).trans (rest s 0 x) t =
    (path u (.single 0)).trans (ray s x) t
  simp only [Path.trans_apply]
  split
  · rw [stretch0]
  · simp only [rest,ray,Path.coe_mk_mk,zero_max]

lemma slide_one (u : Sections b s) (x : Δ p) :
    path (slide b s (1,u)) x = (path u x).trans (Path.refl _) := by
  apply Path.ext
  funext t
  change (path u (stretch p (1,x))).trans (rest s 1 x) t =
    (path u x).trans (Path.refl _) t
  simp only [Path.trans_apply]
  split
  · rw [stretch1]
  · simp only [rest,Path.coe_mk_mk,one_max,stretch1,Path.refl_apply]

def speed := Path.Homotopy.transRefl Path.id

def shorten {a c : B} (r : I) (u : Path a c) : Path a c :=
  ⟨⟨fun t => u (speed (r,t)),u.continuous.comp (speed.continuous.comp
    (continuous_const.prodMk continuous_id))⟩,
    by change u (speed (r,0)) = a; rw [Path.Homotopy.source,Path.source],
    by change u (speed (r,1)) = c; rw [Path.Homotopy.target,Path.target]⟩

lemma shorten_zero {a c : B} (u : Path a c) : shorten 0 u = u.trans (Path.refl c) := by
  apply Path.ext
  funext t
  change u (speed.eval 0 t) = _
  rw [Path.Homotopy.eval_zero,Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · exact u.target

lemma shorten_one {a c : B} (u : Path a c) : shorten 1 u = u := by
  apply Path.ext
  funext t
  change u (speed.eval 1 t) = _
  rw [Path.Homotopy.eval_one]
  rfl

def speedSections (b : B) (s : C(Δ p,B)) : C(I × Sections b s,Sections b s) :=
  family (fun z => shorten z.1.1 (path z.1.2 z.2)) (by
    change Continuous fun z : ((I × Sections b s) × Δ p) × I =>
      z.1.1.2.val (z.1.2,speed (z.1.1.1,z.2))
    exact Continuous.eval (by fun_prop) (continuous_fst.snd.prodMk
      (speed.continuous.comp (by fun_prop))))

lemma ray_vertex (s : C(Δ p,B)) : ray s (.single 0) = Path.refl _ := by
  apply Path.ext
  funext t
  change s (stretch p (t,.single 0)) = s (.single 0)
  simp [stretch]

def vertexEquiv (b : B) (s : C(Δ p,B)) :
    ContinuousMap.HomotopyEquiv (Sections b s) (Path b (s (.single 0))) where
  toFun := evaluate b s (.single 0)
  invFun := extend b s
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.trans (f₁ := ⟨fun u => slide b s (1,u), by fun_prop⟩)
      ⟨slide b s,slide_zero,fun _ => rfl⟩ ⟨speedSections b s,?_,?_⟩⟩
    · intro u
      apply ext
      intro x t
      change shorten 0 (path u x) t = path (slide b s (1,u)) x t
      rw [shorten_zero,slide_one]
    · intro u
      apply ext
      intro x t
      exact congrArg (fun l : Path b (s x) => l t) (shorten_one (path u x))
  right_inv := by
    refine ⟨⟨⟨fun z => shorten z.1 z.2,?_⟩,?_,?_⟩⟩
    · apply Path.continuous_uncurry_iff.mp
      change Continuous fun z : (I × Path b (s (.single 0))) × I =>
        z.1.2 (speed (z.1.1,z.2))
      exact Continuous.eval continuous_fst.snd (speed.continuous.comp (by fun_prop))
    · intro u
      change shorten 0 u = u.trans (ray s (.single 0))
      rw [shorten_zero,ray_vertex]
    · exact shorten_one

variable {a c d : B}

def append (a : B) (v : Path b c) : C(Path a b,Path a c) :=
  ⟨fun u => u.trans v, continuous_id.path_trans continuous_const⟩

lemma append_homotopic (a : B) {v w : Path b c} (h : v.Homotopic w) :
    (append a v).Homotopic (append a w) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun z => z.2.trans (H.eval z.1),continuous_snd.path_trans ?_⟩,?_,?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    exact H.continuous.comp (show Continuous fun z : (I × Path a b) × I =>
      (z.1.1,z.2) by fun_prop)
  · intro u
    change u.trans (H.eval 0) = _
    rw [Path.Homotopy.eval_zero]
    rfl
  · intro u
    change u.trans (H.eval 1) = _
    rw [Path.Homotopy.eval_one]
    rfl

open Path.Homotopy in
def assocSpeed := reparam Path.id
  (fun t => ⟨transAssocReparamAux t,transAssocReparamAux_mem_I t⟩) (by fun_prop)
  (Subtype.ext transAssocReparamAux_zero) (Subtype.ext transAssocReparamAux_one)

lemma append_assoc (a : B) (v : Path b c) (w : Path c d) :
    ((append a w).comp (append a v)).Homotopic (append a (v.trans w)) := by
  refine ⟨⟨⟨fun z => (Path.Homotopy.transAssoc z.2 v w).eval z.1,?_⟩,?_,?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I × Path a b) × I =>
      (z.1.2.trans (v.trans w)) (assocSpeed.symm (z.1.1,z.2))
    exact Continuous.eval (continuous_fst.snd.path_trans continuous_const)
      (assocSpeed.symm.continuous.comp (by fun_prop))
  · intro u
    exact Path.Homotopy.eval_zero _
  · intro u
    exact Path.Homotopy.eval_one _

lemma append_refl (a b : B) :
    (append a (Path.refl b)).Homotopic (ContinuousMap.id _) := by
  refine ⟨⟨⟨fun z => shorten z.1 z.2,?_⟩,shorten_zero,shorten_one⟩⟩
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : (I × Path a b) × I => z.1.2 (speed (z.1.1,z.2))
  exact Continuous.eval continuous_fst.snd (speed.continuous.comp (by fun_prop))

def transport (a : B) (v : Path b c) :
    ContinuousMap.HomotopyEquiv (Path a b) (Path a c) where
  toFun := append a v
  invFun := append a v.symm
  left_inv := (append_assoc a v v.symm).trans ((append_homotopic a
    ⟨(Path.Homotopy.reflTransSymm v).symm⟩).trans (append_refl a b))
  right_inv := (append_assoc a v.symm v).trans ((append_homotopic a
    ⟨(Path.Homotopy.reflSymmTrans v).symm⟩).trans (append_refl a c))

def loopsAt (b : B) (s : C(Δ p,B)) (x : Δ p) (v : Path (s x) b) :
    C(Sections b s,Path b b) := (append b v).comp (evaluate b s x)

lemma loopsAt_homotopic [SimplyConnectedSpace B] (x : Δ p) (v : Path (s x) b)
    (w : Path (s (.single 0)) b) :
    (loopsAt b s x v).Homotopic (loopsAt b s (.single 0) w) := by
  have h : ((loopsAt b s x v).comp (extend b s)).Homotopic (append b w) :=
    (append_assoc b (ray s x) v).trans
      (append_homotopic b (SimplyConnectedSpace.paths_homotopic _ _))
  have e := (vertexEquiv b s).left_inv
  exact ((ContinuousMap.Homotopic.refl (loopsAt b s x v)).comp e.symm).trans
    (h.comp (ContinuousMap.Homotopic.refl (evaluate b s (.single 0))))

def restrict (b : B) (s : C(Δ p,B)) (g : C(Δ q,Δ p)) :
    C(Sections b s,Sections b (s.comp g)) :=
  family (fun z => path z.1 (g z.2)) (by
    change Continuous fun z : (Sections b s × Δ q) × I => z.1.1.val (g z.1.2,z.2)
    apply Continuous.eval <;> fun_prop)

lemma restrict_loops [SimplyConnectedSpace B] (g : C(Δ q,Δ p))
    (v : Path (s (g (.single 0))) b) (w : Path (s (.single 0)) b) :
    ((loopsAt b (s.comp g) (.single 0) v).comp (restrict b s g)).Homotopic
      (loopsAt b s (.single 0) w) :=
  loopsAt_homotopic (s := s) (g (.single 0)) v w

def loopEquiv (b : B) (s : C(Δ p,B)) (w : Path (s (.single 0)) b) :
    ContinuousMap.HomotopyEquiv (Sections b s) (Path b b) :=
  (vertexEquiv b s).trans (transport b w)

lemma loopEquiv_apply (w : Path (s (.single 0)) b) (u : Sections b s) :
    loopEquiv b s w u = loopsAt b s (.single 0) w u := rfl

end Sections

def restrictSimplex {r : ℕ} {s : C(Δ p,B)} (g : C(Δ r,Δ p))
    (v : Simplex (TopCat.of (Sections b s)) q) :
    Simplex (TopCat.of (Sections b (s.comp g))) q :=
  (simplexEquiv _ _).symm ((Sections.restrict b s g).comp (simplexEquiv _ _ v))

lemma fromSection_hface {s : C(Δ (p+1),B)}
    (v : Simplex (TopCat.of (Sections b s)) q) (i : Fin (p+2)) :
    fromSection (restrictSimplex (face i) v) = hface i (fromSection v) := by
  apply Cell.ext
  intro x y t
  change (simplexEquiv _ _ (restrictSimplex (face i) v) y).val (x,t) = _
  rw [restrictSimplex,Equiv.apply_symm_apply]
  rfl

lemma section_next {x : Co b} (hx : x ∈ Cycle b p q)
    {s : C(Δ (p+1),B)} (v : Simplex (TopCat.of (Sections b s)) q) :
    ∑ i : Fin (p+2), x p q (fromSection (restrictSimplex (face i) v)) =
      dv x (p+1) q (fromSection v) := by
  simp only [fromSection_hface]
  have hi : D b x ∈ pieces b false (p+2) (p+q+1) := hx.2
  have e : D b x (p+1) q (fromSection v) = 0 := by
    by_contra hn
    have h : (p : ℤ)+2 ≤ ↑(p+1 : ℕ) := (hi _ _ _ hn).2
    omega
  change dh x (p+1) q _ + dv x (p+1) q _ = 0 at e
  exact add_right_cancel (e.trans (cancel _).symm)


/-- Keep the homogeneous part above a horizontal cutoff. -/
def truncate (x : Co b) (i t : ℤ) : Co b :=
  fun m n u => if i ≤ (m : ℤ) ∧ (m : ℤ)+n = t then x m n u else 0

lemma truncate_mem (x : Co b) (i t : ℤ) : truncate x i t ∈ pieces b false i t := by
  intro m n u hn
  unfold truncate at hn
  split at hn
  · exact ⟨by omega,by simp; omega⟩
  exact (hn rfl).elim

lemma truncate_D (x : Co b) {i t : ℤ} {m n : ℕ}
    (hi : i < m) (ht : (m : ℤ)+n = t+1) (u : Cell b m n) :
    D b (truncate x i t) m n u = D b x m n u := by
  change dh _ _ _ _ + dv _ _ _ _ = dh _ _ _ _ + dv _ _ _ _
  congr 1
  · cases m with
    | zero => rfl
    | succ m =>
      apply Finset.sum_congr rfl
      intro j _
      exact ite_eq_left ⟨by omega,by omega⟩
  · cases n with
    | zero => rfl
    | succ n =>
      apply Finset.sum_congr rfl
      intro j _
      exact ite_eq_left ⟨by omega,by omega⟩

lemma cutoff_zero {x : Co b} {i t : ℤ} (hx : x ∈ pieces b false i t)
    {m n : ℕ} (h : (m : ℤ) < i) (u : Cell b m n) : x m n u = 0 :=
  Classical.byContradiction fun hn => h.not_ge (hx m n u hn).2

lemma leading_D {x : Co b} {t : ℤ} (hx : x ∈ pieces b false p t)
    (u : Cell b p q) : D b x p q u = dv x p q u := by
  change dh x _ _ _ + dv x _ _ _ = _
  have h : dh x p q u = 0 := by
    cases p with
    | zero => rfl
    | succ m => exact Finset.sum_eq_zero fun j _ => cutoff_zero hx (by omega) (hface j u)
  rw [h,zero_add]

lemma sharpen {x : Co b} (hx : x ∈ pieces b false p (p+q))
    (h : ∀ u, x p q u = 0) : x ∈ pieces b false (p+1) (p+q) := by
  intro i j u hn
  have ht := (hx i j u hn).1
  have hi : (p : ℤ) ≤ i := (hx i j u hn).2
  refine ⟨ht,?_⟩
  change (p : ℤ)+1 ≤ i
  by_contra he
  obtain rfl : i = p := by omega
  obtain rfl : j = q := by omega
  exact hn (h u)

/-- A vertically closed family lifts exactly when its horizontal coboundary
is vertically exact. The next column of x records a chosen primitive. -/
lemma lift_cycle (x : Co b)
    (hv : ∀ u, dv x p (q+1) u = 0) (hd : ∀ u, D b x (p+1) q u = 0) :
    ∃ y ∈ Cycle b p q, y p q = x p q := by
  let y := truncate x p (p+q)
  have hy : y ∈ pieces b false p (p+q) := truncate_mem _ _ _
  have he : y p q = x p q := funext fun u => ite_eq_left ⟨le_rfl,rfl⟩
  refine ⟨y,⟨hy,?_⟩,he⟩
  have h₀ : D b y ∈ pieces b false p (p+↑(q+1 : ℕ)) := by
    rw [show (p : ℤ)+↑(q+1 : ℕ) = p+q+1 by omega]
    exact preserved false _ _ _ hy
  have h₁ := sharpen h₀ (fun u => by
    rw [leading_D hy,dv,he]
    exact hv u)
  have h₂ : D b y ∈ pieces b false (↑(p+1 : ℕ)) (↑(p+1 : ℕ)+q) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using h₁
  have h₃ := sharpen h₂ (fun u => (truncate_D x (by omega) (by omega) u).trans (hd u))
  change D b y ∈ pieces b false (p+2) (p+q+1)
  convert h₃ using 2 <;> omega

lemma leading_null {x : Co b} (hx : x ∈ Cycle b p q) :
    x ∈ (total b false).N (p+q) p 2 ↔
      ∃ y : Co b, y ∈ pieces b false (p-1) (p+q-1) ∧
        D b y ∈ pieces b false p (p+q) ∧ ∀ u, D b y p q u = x p q u := by
  let A := total b false
  rw [A.memN,show (p : ℤ)-2+1 = p-1 by omega]
  constructor
  · rintro ⟨a,ha,y,hy,rfl⟩
    rw [A.memZ,sub_add_cancel] at hy
    refine ⟨y,hy.1,hy.2,fun u => ?_⟩
    change D b y p q u = a p q u + D b y p q u
    rw [cutoff_zero ha.1 (by omega),zero_add]
  · rintro ⟨y,hy,hdy,he⟩
    refine ⟨x-D b y,?_,y,?_,sub_add_cancel _ _⟩
    · rw [A.memZ]
      refine ⟨sharpen (AddSubgroup.sub_mem _ hx.1 hdy)
        (fun u => sub_eq_zero.mpr (he u).symm),?_⟩
      change D b (x-D b y) ∈ pieces b false (p+2) (p+q+1)
      rw [map_sub,square,sub_zero]
      exact hx.2
    · rw [A.memZ,sub_add_cancel]
      exact ⟨hy,hdy⟩

lemma vertical_boundary {n j : ℕ} (h : SpectrumProof)
    {x : Co (base n)} (hx : x ∈ Cycle (base n) 0 (↑(j+1 : ℕ)))
    (hz : class₂ 0 (↑(j+1 : ℕ)) x = 0) :
    ∃ f : Simplex (EMRepresentSpec.K (ZMod 2) n).space j → ZMod 2,
      ∀ s, x 0 (j+1) (vertical h s) = ∑ i, f (P202Specs.SingularChains.face i s) := by
  rw [class_eq hx,(total (base n) false).mk_zero] at hz
  obtain ⟨y,_,_,he⟩ := (leading_null (p := 0) (q := j+1) hx).mp hz
  refine ⟨fun t => y 0 j (vertical h t),fun s => ?_⟩
  rw [← he]
  simp only [vertical_face]
  change (0 : ZMod 2) + dv y 0 (j+1) _ = _
  rw [zero_add]
  rfl

lemma column_null_iff {x : Co b} (hx : x ∈ Cycle b 0 (↑(q+1 : ℕ))) :
    class₂ 0 (↑(q+1 : ℕ)) x = 0 ↔
      ∃ f : Cell b 0 q → ZMod 2, ∀ u, x 0 (q+1) u = ∑ i, f (vface i u) := by
  rw [class_eq hx,(total b false).mk_zero]
  refine (leading_null (p := 0) (q := q+1) hx).trans ?_
  constructor
  · rintro ⟨y,_,_,he⟩
    refine ⟨y 0 q,fun u => ?_⟩
    rw [← he]
    exact zero_add _
  · rintro ⟨f,hf⟩
    let y := atCell 0 q f
    have hy : y ∈ pieces b false 0 q := by
      rw [full_same]
      exact at_mem f (by omega) (by omega)
    refine ⟨y,?_,?_,fun u => ?_⟩
    · have ht : (↑(0 : ℕ) : ℤ)+↑(q+1 : ℕ)-1 = q := by omega
      rw [ht]
      exact (total b false).anti (by decide : (↑(0 : ℕ) : ℤ)-1 ≤ 0) hy
    · simpa using preserved false _ _ _ hy
    · rw [hf]
      change (0 : ZMod 2) + dv y 0 (q+1) _ = _
      simp only [zero_add,dv,y,at_same]

namespace Singular
variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

abbrev Fn (B : Type) [TopologicalSpace B] (V : Type) (p : ℕ) := C(Δ p,B) → V

def delta (B : Type) [TopologicalSpace B] (V : Type) [AddCommGroup V] (p : ℕ) :
    Fn B V p →+ Fn B V (p+1) :=
  AddMonoidHom.mk' (fun f s => ∑ i, f (s.comp (face i))) (by
    intro x y
    funext s
    simp only [Pi.add_apply,Finset.sum_add_distrib])

abbrev Z (B : Type) [TopologicalSpace B] (V : Type) [AddCommGroup V] (p : ℕ) :=
  (delta B V p).ker

def boundaries (B : Type) [TopologicalSpace B] (V : Type) [AddCommGroup V] :
    (p : ℕ) → AddSubgroup (Fn B V p)
  | 0 => ⊥
  | p+1 => (delta B V p).range

abbrev H (B : Type) [TopologicalSpace B] (V : Type) [AddCommGroup V] (p : ℕ) :=
  (Z B V p) ⧸ ((boundaries B V p).comap (Z B V p).subtype)

def cl (B : Type) [TopologicalSpace B] (V : Type) [AddCommGroup V] (p : ℕ) :
    Z B V p →+ H B V p := QuotientAddGroup.mk' _

lemma cl_zero (x : Z B V p) : cl B V p x = 0 ↔ x.val ∈ boundaries B V p :=
  QuotientAddGroup.eq_zero_iff _

lemma reps (x : H B V p) : ∃ f : Z B V p, cl B V p f = x :=
  QuotientAddGroup.mk'_surjective _ x

def pullZ (g : C(B,T)) : Z T V p →+ Z B V p := by
  refine AddMonoidHom.mk' (fun x => ⟨fun s => x.val (g.comp s),?_⟩) (fun _ _ => rfl)
  exact funext fun s => congrFun (show delta T V p x.val = 0 from x.property) (g.comp s)

lemma pull_boundary (g : C(B,T)) (x : Z T V p) (hx : x.val ∈ boundaries T V p) :
    (pullZ g x).val ∈ boundaries B V p := by
  cases p with
  | zero =>
    have he : x.val = 0 := hx
    exact (show (pullZ g x).val = 0 from funext fun s => congrFun he (g.comp s))
  | succ p =>
    obtain ⟨f,hf⟩ := (show ∃ f, delta T V p f = x.val from hx)
    exact ⟨fun s => f (g.comp s),funext fun s => congrFun hf (g.comp s)⟩

def pull (g : C(B,T)) (V : Type) [AddCommGroup V] (p : ℕ) : H T V p →+ H B V p :=
  QuotientAddGroup.lift _ ((cl B V p).comp (pullZ g)) fun x hx =>
    (cl_zero _).mpr (pull_boundary g x hx)

lemma pull_cl (g : C(B,T)) (x : Z T V p) :
    pull g V p (cl T V p x) = cl B V p (pullZ g x) := rfl

lemma pull_comp (g : C(B,T)) (h : C(T,U)) (x : H U V p) :
    pull (h.comp g) V p x = pull g V p (pull h V p x) := by
  obtain ⟨f,rfl⟩ := reps x
  rfl

lemma pull_id (x : H B V p) : pull (ContinuousMap.id B) V p x = x := by
  obtain ⟨f,rfl⟩ := reps x
  rfl

def mapZ (g : V →+ W) : Z B V p →+ Z B W p := by
  refine AddMonoidHom.mk' (fun x => ⟨fun s => g (x.val s),?_⟩)
    (fun x y => Subtype.ext (funext fun s => map_add g _ _))
  change delta B W p _ = 0
  funext s
  change ∑ i, g (x.val (s.comp (face i))) = 0
  rw [← map_sum]
  exact (congrArg g (congrFun (show delta B V p x.val = 0 from x.property) s)).trans (map_zero _)

lemma map_boundary (g : V →+ W) (x : Z B V p) (hx : x.val ∈ boundaries B V p) :
    (mapZ g x).val ∈ boundaries B W p := by
  cases p with
  | zero =>
    have he : x.val = 0 := hx
    exact (show (mapZ g x).val = 0 from funext fun s =>
      (congrArg g (congrFun he s)).trans (map_zero _))
  | succ p =>
    obtain ⟨f,hf⟩ := (show ∃ f, delta B V p f = x.val from hx)
    refine ⟨fun s => g (f s),funext fun s => ?_⟩
    change ∑ i, g (f (s.comp (face i))) = g (x.val s)
    rw [← map_sum]
    exact congrArg g (congrFun hf s)

def map (g : V →+ W) (B : Type) [TopologicalSpace B] (p : ℕ) : H B V p →+ H B W p :=
  QuotientAddGroup.lift _ ((cl B W p).comp (mapZ g)) fun x hx =>
    (cl_zero _).mpr (map_boundary g x hx)

lemma map_cl (g : V →+ W) (x : Z B V p) :
    map g B p (cl B V p x) = cl B W p (mapZ g x) := rfl

end Singular

abbrev Block (b : B) (p q : ℕ) := Cell b p q → ZMod 2

def vdiff (b : B) (p q : ℕ) : Block b p q →+ Block b p (q+1) :=
  AddMonoidHom.mk' (fun f u => ∑ i, f (vface i u)) (by
    intro f g
    funext u
    simp only [Pi.add_apply,Finset.sum_add_distrib])

abbrev Vert (b : B) (p q : ℕ) := (vdiff b p q).ker

def vb (b : B) (p : ℕ) : (q : ℕ) → AddSubgroup (Block b p q)
  | 0 => ⊥
  | q+1 => (vdiff b p q).range

def step (b : B) (p q : ℕ) : Vert b p q →+ Vert b (p+1) q := by
  refine AddMonoidHom.mk' (fun f => ⟨fun u => ∑ i, f.val (hface i u),?_⟩) ?_
  · change vdiff b (p+1) q _ = 0
    funext u
    change ∑ j, ∑ i, f.val (hface i (vface j u)) = 0
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ =>
      congrFun (show vdiff b p q f.val = 0 from f.property) (hface i u)
  · intro f g
    apply Subtype.ext
    funext u
    change (∑ i, (f.val (hface i u) + g.val (hface i u))) = (∑ i, f.val (hface i u)) + ∑ i, g.val (hface i u)
    exact Finset.sum_add_distrib

def lead (b : B) (p q : ℕ) : Cycle b p q →+ Vert b p q :=
  AddMonoidHom.mk' (fun x => ⟨(show Co b from x.val) p q,funext (leading_closed x.property)⟩)
    (fun _ _ => rfl)

lemma step_boundary (x : Cycle b p q) : (step b p q (lead b p q x)).val ∈ vb b (p+1) q := by
  let f : Co b := x.val
  have eq (u : Cell b (p+1) q) :
      dv f (p+1) q u = (step b p q (lead b p q x)).val u := by
    have e := cutoff_zero (show D b f ∈ pieces b false (p+2) (p+q+1) from x.property.2)
      (by omega) u
    change dh f (p+1) q u + dv f (p+1) q u = 0 at e
    exact add_left_cancel (e.trans (cancel _).symm)
  cases q with
  | zero => exact (show (step b p 0 (lead b p 0 x)).val = 0 from (funext eq).symm)
  | succ q => exact ⟨f (p+1) q,funext eq⟩

/-- Trivialization of the vertical cohomology, including the map on faces. -/
structure Coeff (b : B) (q : ℕ) (V : Type) [AddCommGroup V] where
  proj : ∀ p, Vert b p q →+ Singular.Fn B V p
  surj : ∀ p, Function.Surjective (proj p)
  ker : ∀ p f, proj p f = 0 ↔ f.val ∈ vb b p q
  natural : ∀ p f, proj (p+1) (step b p q f) = Singular.delta B V p (proj p f)

lemma dv_mem (x : Co b) : dv x p q ∈ vb b p q := by
  cases q with
  | zero => exact (show dv x p 0 = 0 from rfl)
  | succ q => exact ⟨x p q,rfl⟩

lemma combine (g : Vert b p q) {f : Block b (p+1) q} (hf : f ∈ vb b (p+1) q) :
    ∃ y : Co b, y ∈ pieces b false p (p+q) ∧ y p q = g.val ∧ dv y (p+1) q = f := by
  have ex : ∃ t : Co b, t p q = g.val ∧ dv t (p+1) q = f := by
    cases q with
    | zero => exact ⟨atCell p 0 g.val,at_same _ _ _,(show f = 0 from hf).symm⟩
    | succ q =>
      obtain ⟨l,hl⟩ := (show ∃ l, vdiff b (p+1) q l = f from hf)
      refine ⟨atCell p (q+1) g.val + atCell (p+1) q l,?_,?_⟩
      · simp only [Pi.add_apply,at_same,at_else l (Or.inl (Ne.symm (Nat.succ_ne_self p))),add_zero]
      · funext u
        rw [dv]
        simp only [Pi.add_apply,at_same,at_else g.val (Or.inl (Nat.succ_ne_self p)),Pi.zero_apply,zero_add]
        exact congrFun hl u
  obtain ⟨t,ht,hd⟩ := ex
  refine ⟨truncate t p (p+q),truncate_mem _ _ _,?_,?_⟩
  · exact (show truncate t p (p+q) p q = t p q from funext fun _ =>
      ite_eq_left ⟨le_rfl,rfl⟩).trans ht
  · refine Eq.trans ?_ hd
    funext u
    cases q with
    | zero => rfl
    | succ q =>
      apply Finset.sum_congr rfl
      intro i _
      exact ite_eq_left ⟨by omega,by omega⟩

lemma fill_step (f : Vert b p q) (hf : (step b p q f).val ∈ vb b (p+1) q) :
    ∃ x : Cycle b p q, lead b p q x = f := by
  obtain ⟨y,_,hy,hd⟩ := combine f hf
  have hv (u : Cell b p (q+1)) : dv y p (q+1) u = 0 := by
    rw [dv,hy]
    exact congrFun (show vdiff b p q f.val = 0 from f.property) u
  obtain ⟨x,hx,e⟩ := lift_cycle y hv (by
    intro u
    change dh y (p+1) q u + dv y (p+1) q u = 0
    rw [dh,hy,hd]
    exact cancel _)
  exact ⟨⟨x,hx⟩,Subtype.ext (e.trans hy)⟩

lemma null_succ (x : Cycle b (↑(p+1 : ℕ)) q) :
    x.val ∈ (total b false).N (↑(p+1 : ℕ)+q) (↑(p+1 : ℕ)) 2 ↔
      ∃ g : Vert b p q, (lead b (p+1) q x).val - (step b p q g).val ∈ vb b (p+1) q := by
  refine (leading_null (p := p+1) (q := q) (x := x.val) x.property).trans ?_
  rw [show (↑(p+1 : ℕ) : ℤ)-1 = p by omega,
    show (↑(p+1 : ℕ) : ℤ)+q-1 = p+q by omega]
  constructor
  · rintro ⟨y,hy,hd,he⟩
    have hv : vdiff b p q (y p q) = 0 := by
      funext u
      exact (leading_D hy u).symm.trans (cutoff_zero hd (by omega) u)
    let g : Vert b p q := ⟨y p q,hv⟩
    refine ⟨g,?_⟩
    have h : (lead b (p+1) q x).val - (step b p q g).val = dv y (p+1) q := by
      funext u
      exact (congrArg (fun z => z - dh y (p+1) q u) (he u).symm).trans
        (add_sub_cancel_left (dh y (p+1) q u) (dv y (p+1) q u))
    rw [h]
    exact dv_mem _
  · rintro ⟨g,hg⟩
    obtain ⟨y,hy,he,hd⟩ := combine g hg
    refine ⟨y,hy,?_,?_⟩
    · have h : D b y ∈ pieces b false p (p+↑(q+1 : ℕ)) := by
        rw [show (p : ℤ)+↑(q+1 : ℕ) = p+q+1 by omega]
        exact preserved false _ _ _ hy
      have hz := sharpen h (fun u => by
        rw [leading_D hy,dv,he]
        exact congrFun (show vdiff b p q g.val = 0 from g.property) u)
      convert hz using 2 <;> omega
    · intro u
      change dh y (p+1) q u + dv y (p+1) q u = _
      rw [dh,he,hd]
      exact add_sub_cancel _ _

lemma null_zero (x : Cycle b (↑(0 : ℕ)) q) :
    x.val ∈ (total b false).N (↑(0 : ℕ)+q) (↑(0 : ℕ)) 2 ↔
      (lead b 0 q x).val ∈ vb b 0 q := by
  cases q with
  | zero =>
    constructor
    · intro h
      have he := origin_null (x := x.val) h
      exact (show (lead b 0 0 x).val = 0 from congrArg (fun f : Co b => f 0 0) he)
    · intro h
      have he : (lead b 0 0 x).val = 0 := h
      exact (total b false).higher ⟨sharpen (p := 0) (q := 0) (x := x.val)
        x.property.1 (congrFun he),x.property.2⟩
  | succ q =>
    have hh := column_null_iff (x := x.val) (q := q) x.property
    rw [class_eq (p := 0) x.property,(total b false).mk_zero] at hh
    refine hh.trans ?_
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨f,(funext hf).symm⟩
    · rintro ⟨f,hf⟩
      exact ⟨f,fun u => (congrFun hf u).symm⟩

namespace Coeff
open Singular
variable {V : Type} [AddCommGroup V] (L : Coeff b q V)

def cycles (p : ℕ) : Cycle b p q →+ Singular.Z B V p :=
  ((L.proj p).comp (lead b p q)).codRestrict _ fun x => by
    change delta B V p (L.proj p (lead b p q x)) = 0
    rw [← L.natural]
    exact (L.ker _ _).mpr (step_boundary x)

lemma onto (p : ℕ) : Function.Surjective (L.cycles p) := by
  intro z
  obtain ⟨f,hf⟩ := L.surj p z.val
  have he : (step b p q f).val ∈ vb b (p+1) q := by
    rw [← L.ker,L.natural,hf]
    exact z.property
  obtain ⟨x,hx⟩ := fill_step f he
  exact ⟨x,Subtype.ext ((congrArg (L.proj p) hx).trans hf)⟩

lemma null (x : Cycle b p q) :
    cl B V p (L.cycles p x) = 0 ↔ x.val ∈ (total b false).N (p+q) p 2 := by
  rw [cl_zero]
  cases p with
  | zero => exact (L.ker 0 (lead b 0 q x)).trans (null_zero x).symm
  | succ p =>
    refine Iff.trans ?_ (null_succ x).symm
    change (∃ f, delta B V p f = L.proj (p+1) (lead b (p+1) q x)) ↔ _
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨g,rfl⟩ := L.surj p f
      refine ⟨g,(L.ker _ (lead b (p+1) q x - step b p q g)).mp ?_⟩
      rw [map_sub,L.natural,hf,sub_self]
    · rintro ⟨g,hg⟩
      have h := (L.ker _ (lead b (p+1) q x - step b p q g)).mpr hg
      rw [map_sub,L.natural,sub_eq_zero] at h
      exact ⟨_,h.symm⟩

def compare (p : ℕ) : Page b p q →+ H B V p :=
  QuotientAddGroup.lift _ ((cl B V p).comp (L.cycles p)) (fun x h => (L.null x).mpr h)

lemma compare_class {x : Co b} (hx : x ∈ Cycle b p q) :
    L.compare p (class₂ p q x) = cl B V p (L.cycles p ⟨x,hx⟩) := by
  rw [class_eq hx]
  rfl

lemma bijective (p : ℕ) : Function.Bijective (L.compare p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x,hx,rfl⟩ := reprPage z
    rw [L.compare_class hx,L.null,class_eq hx,(total b false).mk_zero]
    exact id
  · intro z
    obtain ⟨f,rfl⟩ := Singular.reps z
    obtain ⟨x,rfl⟩ := L.onto p f
    exact ⟨class₂ p q x.val,L.compare_class x.property⟩

def iso (p : ℕ) : Page b p q ≃+ H B V p :=
  AddEquiv.ofBijective _ (L.bijective p)

end Coeff
set_option maxHeartbeats 350000

namespace Singular
open P202Specs.SingularChains (chainMap boundary Chains)
open P202.SingularChains (simplexEquiv_face chainMap_single simplexEquiv_postcomp)
open RowHomotopy (F boundary_value closed_value)
variable {T : Type} [TopologicalSpace T]

def values (a : Z B F p) (s : Simplex (TopCat.of B) p) := a.val (simplexEquiv _ _ s)

lemma values_closed (a : Z B F p) (s : Simplex (TopCat.of B) (p+1)) :
    ∑ i, values a (P202Specs.SingularChains.face i s) = 0 := by
  exact congrFun (show delta B F p a.val = 0 from a.property) (simplexEquiv _ _ s)

lemma values_push (g : C(B,T)) (a : Z T F p) (s : Simplex (TopCat.of B) p) :
    (Finsupp.lift F F _ (values a))
      (((chainMap F F (TopCat.ofHom g)).f p).hom (Finsupp.single s 1)) =
    values (pullZ g a) s := by
  rw [chainMap_single]
  simp only [Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul,values]
  rfl

lemma hom_formula {f g : C(B,T)} (h : f.Homotopy g) (a : Z T F p)
    (s : Simplex (TopCat.of B) p) :
    let P := P202.PrismHomotopy.chainPrism F F
      (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from h)
    values (pullZ g a - pullZ f a) s =
      Finsupp.lift F F _ (values a) ((dNext p P.hom).hom (Finsupp.single s 1)) := by
  intro P
  let L := Finsupp.lift F F _ (values a)
  let z := Finsupp.single s (1 : F)
  have eq := P.comm p
  rw [prevD_eq _ (j' := p+1) (by rfl)] at eq
  have e := congrArg (fun k => L (ModuleCat.Hom.hom k z)) eq
  change L (((chainMap F F (TopCat.ofHom g)).f p).hom z) =
    L (((dNext p P.hom).hom z + P202Specs.SingularChains.boundary F F (TopCat.of T) p ((P.hom p (p+1)).hom z)) +
       ((chainMap F F (TopCat.ofHom f)).f p).hom z) at e
  unfold L z at e
  rw [map_add,map_add,closed_value _ (values_closed a),add_zero,values_push,values_push] at e
  exact sub_eq_of_eq_add e

lemma homotopic {f g : C(B,T)} (h : f.Homotopic g) (x : H T F p) :
    pull f F p x = pull g F p x := by
  obtain ⟨h⟩ := h
  obtain ⟨a,rfl⟩ := reps x
  rw [pull_cl,pull_cl,eq_comm,← sub_eq_zero,← map_sub,cl_zero]
  let P := P202.PrismHomotopy.chainPrism F F
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from h)
  cases p with
  | zero =>
    apply (show (pullZ g a - pullZ f a).val = 0 → _ from fun e => e)
    funext t
    obtain ⟨s,rfl⟩ := (simplexEquiv (TopCat.of B) 0).surjective t
    have e := hom_formula h a s
    dsimp only at e
    rw [dNext_eq_zero _ 0 (by simp)] at e
    simp at e
    exact e
  | succ p =>
    let L : Chains F (TopCat.of B) p →ₗ[F] F :=
      (Finsupp.lift F F _ (values a)).comp (P.hom p (p+1)).hom
    refine ⟨fun t => L (Finsupp.single ((simplexEquiv (TopCat.of B) p).symm t) 1),?_⟩
    funext t
    obtain ⟨s,rfl⟩ := (simplexEquiv (TopCat.of B) (p+1)).surjective t
    have e := hom_formula h a s
    dsimp only at e
    rw [dNext_eq _ (i' := p) (by rfl)] at e
    refine Eq.trans ?_ e.symm
    change (∑ i, L (Finsupp.single ((simplexEquiv (TopCat.of B) p).symm
      ((simplexEquiv _ _ s).comp (face i))) 1)) = L (P202Specs.SingularChains.boundary F F (TopCat.of B) p (Finsupp.single s 1))
    rw [boundary_value]
    apply Finset.sum_congr rfl
    intro i _
    have e : (simplexEquiv _ _ s).comp (face i) = simplexEquiv _ _ (P202Specs.SingularChains.face i s) := (simplexEquiv_face i s).symm
    rw [e,Equiv.symm_apply_apply]
end Singular

open Singular (Fn delta)
open RowHomotopy (F)

def cellOf {s : C(Δ p,B)} (v : C(Δ q,Sections b s)) : Cell b p q :=
  fromSection ((simplexEquiv _ _).symm v)

lemma target_cellOf {s : C(Δ p,B)} (v : C(Δ q,Sections b s)) :
    target (cellOf v) = s := target_fromSection _

lemma cellOf_eval {s : C(Δ p,B)} (v : C(Δ q,Sections b s)) (x : Δ p) (y : Δ q) (t : I) :
    (cellOf v).eval (x,y,t) = (v y).val (x,t) := by
  change (simplexEquiv _ _ ((simplexEquiv (TopCat.of (Sections b s)) q).symm v) y).val (x,t) = _
  rw [Equiv.apply_symm_apply]

lemma cellOf_v {s : C(Δ p,B)} (v : C(Δ (q+1),Sections b s)) (i : Fin (q+2)) :
    cellOf (v.comp (face i)) = vface i (cellOf v) := by
  apply Cell.ext
  intro x y t
  change _ = (cellOf v).eval (x,face i y,t)
  rw [cellOf_eval,cellOf_eval]
  rfl

lemma cellOf_h {s : C(Δ (p+1),B)} (v : C(Δ q,Sections b s)) (i : Fin (p+2)) :
    cellOf ((Sections.restrict b s (face i)).comp v) = hface i (cellOf v) := by
  apply Cell.ext
  intro x y t
  change _ = (cellOf v).eval (face i x,y,t)
  rw [cellOf_eval,cellOf_eval]
  rfl

lemma cellOf_surj (u : Cell b p q) : ∃ v : C(Δ q,Sections b (target u)), cellOf v = u := by
  refine ⟨simplexEquiv _ _ (toSection u rfl),?_⟩
  rw [cellOf,Equiv.symm_apply_apply,from_toSection]

lemma assemble (f : ∀ s : C(Δ p,B), Fn (Sections b s) F q) :
    ∃ g : Block b p q, ∀ s (v : C(Δ q,Sections b s)), g (cellOf v) = f s v := by
  refine ⟨fun u => f (target u) (simplexEquiv _ _ (toSection u rfl)),?_⟩
  have aux (u : Cell b p q) (s : C(Δ p,B)) (h : target u = s) :
      f (target u) (simplexEquiv _ _ (toSection u rfl)) =
        f s (simplexEquiv _ _ (toSection u h)) := by subst s; rfl
  intro s v
  refine (aux _ s (target_cellOf v)).trans ?_
  unfold cellOf
  rw [to_fromSection,Equiv.apply_symm_apply]

def sectionZ (s : C(Δ p,B)) (q : ℕ) : Vert b p q →+ Singular.Z (Sections b s) F q := by
  refine AddMonoidHom.mk' (fun f => ⟨fun v => f.val (cellOf v),?_⟩) (fun _ _ => rfl)
  change delta _ _ _ _ = 0
  funext v
  change ∑ i, f.val (cellOf (v.comp (face i))) = 0
  simp only [cellOf_v]
  exact congrFun (show vdiff b p q f.val = 0 from f.property) (cellOf v)

lemma assembleZ (f : ∀ s : C(Δ p,B), Singular.Z (Sections b s) F q) :
    ∃ g : Vert b p q, ∀ s, sectionZ s q g = f s := by
  obtain ⟨g,hg⟩ := assemble (b := b) (q := q) (fun s => (f s).val)
  have h : vdiff b p q g = 0 := by
    funext u
    obtain ⟨v,e⟩ := cellOf_surj u
    rw [← e]
    change ∑ i, g (vface i (cellOf v)) = 0
    simp only [← cellOf_v,hg]
    exact congrFun (show delta _ _ _ (f (target u)).val = 0 from (f _).property) v
  exact ⟨⟨g,h⟩, fun s => Subtype.ext (funext (hg s))⟩

lemma section_kernel (f : Vert b p q) :
    (∀ s, Singular.cl _ _ _ (sectionZ s q f) = 0) ↔ f.val ∈ vb b p q := by
  simp only [Singular.cl_zero]
  cases q with
  | zero =>
    change (∀ s, (sectionZ s 0 f).val = 0) ↔ f.val = 0
    constructor
    · intro h
      funext u
      obtain ⟨v,e⟩ := cellOf_surj u
      rw [← e]
      exact congrFun (h _) v
    · intro h s
      exact funext fun v => congrFun h (cellOf v)
  | succ q =>
    change (∀ s, ∃ g, delta (Sections b s) F q g = (sectionZ s (q+1) f).val) ↔
      ∃ g, vdiff b p q g = f.val
    constructor
    · intro h
      choose g hg using h
      obtain ⟨l,hl⟩ := assemble g
      refine ⟨l,?_⟩
      funext u
      obtain ⟨v,e⟩ := cellOf_surj u
      rw [← e]
      change ∑ i, l (vface i (cellOf v)) = _
      simp only [← cellOf_v,hl]
      exact congrFun (hg _) v
    · rintro ⟨g,hg⟩ s
      refine ⟨fun v => g (cellOf v),?_⟩
      funext v
      change ∑ i, g (cellOf (v.comp (face i))) = _
      simp only [cellOf_v]
      exact congrFun hg (cellOf v)

namespace Singular
variable {T : Type} [TopologicalSpace T]

def equiv (e : ContinuousMap.HomotopyEquiv B T) (p : ℕ) : H T F p ≃+ H B F p where
  toFun := pull e.toFun F p
  invFun := pull e.invFun F p
  left_inv x := by
    rw [← pull_comp,homotopic e.right_inv,pull_id]
  right_inv x := by
    rw [← pull_comp,homotopic e.left_inv,pull_id]
  map_add' := map_add _

end Singular

lemma section_step (s : C(Δ (p+1),B)) (f : Vert b p q) :
    sectionZ s q (step b p q f) =
    ∑ i : Fin (p+2), Singular.pullZ (Sections.restrict b s (face i))
      (sectionZ (s.comp (face i)) q f) := by
  apply Subtype.ext
  change _ = ((Singular.Z (Sections b s) F q).subtype _)
  rw [map_sum]
  funext v
  rw [Finset.sum_apply]
  change (∑ i, f.val (hface i (cellOf v))) =
    ∑ i, f.val (cellOf ((Sections.restrict b s (face i)).comp v))
  simp only [cellOf_h]

section
variable [SimplyConnectedSpace B]

def localIso (b : B) (s : C(Δ p,B)) (q : ℕ) :
    Singular.H (Path b b) F q ≃+ Singular.H (Sections b s) F q :=
  Singular.equiv (Sections.loopEquiv b s (PathConnectedSpace.somePath _ _)) q

lemma localIso_natural {r : ℕ} (b : B) (s : C(Δ p,B)) (g : C(Δ r,Δ p))
    (z : Singular.H (Path b b) F q) :
    Singular.pull (Sections.restrict b s g) F q (localIso b (s.comp g) q z) =
      localIso b s q z := by
  let v := PathConnectedSpace.somePath (s (g (.single 0))) b
  let w := PathConnectedSpace.somePath (s (.single 0)) b
  exact (Singular.pull_comp _ _ z).symm.trans
    (Singular.homotopic (Sections.restrict_loops (s := s) g v w) z)

def fiberValue (b : B) (p q : ℕ) :
    Vert b p q →+ Fn B (Singular.H (Path b b) F q) p :=
  AddMonoidHom.mk' (fun f s => (localIso b s q).symm
    (Singular.cl _ _ _ (sectionZ s q f))) (by
      intro x y
      funext s
      rw [map_add,map_add,map_add]
      rfl)

def loopCoeff (b : B) (q : ℕ) : Coeff b q (Singular.H (Path b b) F q) where
  proj p := fiberValue b p q
  surj p z := by
    choose f hf using fun s => Singular.reps (localIso b s q (z s))
    obtain ⟨g,hg⟩ := assembleZ f
    refine ⟨g,funext fun s => ?_⟩
    change (localIso b s q).symm (Singular.cl _ _ _ (sectionZ s q g)) = _
    rw [hg,hf,AddEquiv.symm_apply_apply]
  ker p f := by
    rw [← section_kernel,funext_iff]
    exact forall_congr' fun s => map_eq_zero_iff (localIso b s q).symm
      (localIso b s q).symm.injective
  natural p f := by
    funext s
    apply (localIso b s q).injective
    change localIso b s q ((localIso b s q).symm
      (Singular.cl _ _ _ (sectionZ s q (step b p q f)))) =
      localIso b s q (∑ i, fiberValue b p q f (s.comp (face i)))
    rw [AddEquiv.apply_symm_apply,section_step,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Singular.pull_cl,← localIso_natural b s (face i)]
    exact congrArg _ ((localIso b (s.comp (face i)) q).apply_symm_apply _).symm

end
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}

namespace Singular
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

lemma twice (x : H B F p) : x+x = 0 := by
  obtain ⟨a,rfl⟩ := reps x
  rw [← map_add]
  have h : a+a = 0 := Subtype.ext (funext fun s => cancel (a.val s))
  rw [h,map_zero]

lemma constant [PathConnectedSpace B] (hv : ∀ v : V, v+v = 0) (a : Z B V 0)
    (s t : C(Δ 0,B)) : a.val s = a.val t := by
  let l := PathConnectedSpace.somePath (t (.single 0)) (s (.single 0))
  let u : C(Δ 1,B) := l.toContinuousMap.comp ⟨_,Convexity.StdSimplex.homeomorphI.continuous⟩
  have h₀ : u.comp (face 0) = s := by
    apply ContinuousMap.ext
    intro x
    rw [Subsingleton.elim x (.single 0)]
    change l (Convexity.StdSimplex.homeomorphI
      (P202Specs.SingularChains.faceInclusion (0 : Fin 2) (.single 0))) = _
    rw [P202.SingularChains.faceInclusion_vertex]
    exact (congrArg l Convexity.StdSimplex.homeomorphI_single_one).trans l.target
  have h₁ : u.comp (face 1) = t := by
    apply ContinuousMap.ext
    intro x
    rw [Subsingleton.elim x (.single 0)]
    change l (Convexity.StdSimplex.homeomorphI
      (P202Specs.SingularChains.faceInclusion (1 : Fin 2) (.single 0))) = _
    rw [P202.SingularChains.faceInclusion_vertex]
    exact (congrArg l Convexity.StdSimplex.homeomorphI_single_zero).trans l.source
  have h : ∑ i : Fin 2, a.val (u.comp (face i)) = 0 :=
    congrFun (show delta B V 0 a.val = 0 from a.property) u
  rw [Fin.sum_univ_two,h₀,h₁] at h
  exact add_right_cancel (h.trans (hv _).symm)

def atPoint (b : B) (V : Type) [AddCommGroup V] : H B V 0 →+ V :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' (fun z : Z B V 0 =>
    z.val (ContinuousMap.const _ b)) (fun _ _ => rfl))
    (fun z hz => congrFun (show z.val = 0 from hz) _)

lemma atPoint_cl (b : B) (z : Z B V 0) :
    atPoint b V (cl _ _ _ z) = z.val (ContinuousMap.const _ b) := rfl

def pointIso [PathConnectedSpace B] (b : B) (hv : ∀ v : V, v+v = 0) : H B V 0 ≃+ V :=
  AddEquiv.ofBijective (atPoint b V) (by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := reps x
      obtain ⟨d,rfl⟩ := reps y
      intro h
      apply congrArg (cl _ _ _)
      exact Subtype.ext (funext fun s => (constant hv a s _).trans
        (h.trans (constant hv d _ s)))
    · intro v
      have h : delta B V 0 (fun _ => v) = 0 := by
        funext s
        change (∑ _ : Fin 2, v) = 0
        rw [Fin.sum_univ_two,hv]
      exact ⟨cl B V 0 ⟨_,h⟩,rfl⟩)

def changeCoeff (e : V ≃+ W) (B : Type) [TopologicalSpace B] (p : ℕ) :
    H B V p ≃+ H B W p where
  toFun := map e.toAddMonoidHom B p
  invFun := map e.symm.toAddMonoidHom B p
  left_inv x := by
    obtain ⟨f,rfl⟩ := reps x
    rw [map_cl,map_cl]
    exact congrArg (cl _ _ _) (Subtype.ext (funext fun t => e.symm_apply_apply (f.val t)))
  right_inv x := by
    obtain ⟨f,rfl⟩ := reps x
    rw [map_cl,map_cl]
    exact congrArg (cl _ _ _) (Subtype.ext (funext fun t => e.apply_symm_apply (f.val t)))
  map_add' := map_add _

end Singular

section
variable [SimplyConnectedSpace B]

lemma connectedPath (b : B) : PathConnectedSpace (Path b b) where
  nonempty := ⟨Path.refl b⟩
  joined f g := by
    obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic f g
    exact ⟨⟨⟨h.eval,Path.continuous_uncurry_iff.mp h.continuous⟩,h.eval_zero,h.eval_one⟩⟩


def columnIso (b : B) (q : ℕ) : Page b 0 q ≃+ Singular.H (Path b b) F q :=
  ((loopCoeff b q).iso 0).trans (Singular.pointIso b Singular.twice)

def loopZero (b : B) : Singular.H (Path b b) F 0 ≃+ F :=
  letI := connectedPath b
  Singular.pointIso (Path.refl b) cancel

def rowIso (b : B) (p : ℕ) : Page b p 0 ≃+ Singular.H B F p :=
  ((loopCoeff b 0).iso p).trans (Singular.changeCoeff (loopZero b) B p)

lemma column_formula {x : Co b} (hx : x ∈ Cycle b 0 q) :
    columnIso b q (class₂ 0 q x) =
      fiberValue b 0 q ⟨x 0 q,funext (leading_closed (p := 0) hx)⟩ (ContinuousMap.const _ b) := by
  change Singular.atPoint b _ ((loopCoeff b q).compare 0 (class₂ (↑(0:ℕ)) q x)) = _
  rw [(loopCoeff b q).compare_class (p := 0) hx]
  rfl

lemma row_formula {x : Co b} (hx : x ∈ Cycle b p 0)
    (f : Singular.Z B F p) (he : ∀ u, x p 0 u = f.val (target u)) :
    rowIso b p (class₂ p 0 x) = Singular.cl B F p f := by
  change Singular.map (loopZero b).toAddMonoidHom B p
    ((loopCoeff b 0).compare p (class₂ p (↑(0:ℕ)) x)) = _
  rw [(loopCoeff b 0).compare_class (q := 0) hx,Singular.map_cl]
  apply congrArg (Singular.cl B F p)
  apply Subtype.ext
  funext s
  let z := lead b p 0 ⟨x,hx⟩
  let e := Sections.loopEquiv b s (PathConnectedSpace.somePath _ _)
  change Singular.atPoint (Path.refl b) F (Singular.pull e.invFun F 0
    (Singular.cl _ _ _ (sectionZ s 0 z))) = f.val s
  rw [Singular.pull_cl,Singular.atPoint_cl]
  let v := e.invFun.comp (ContinuousMap.const (Δ 0) (Path.refl b))
  exact (he (cellOf v)).trans (congrArg f.val (target_cellOf v))

end
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}
open P202Specs.SingularChains (simplexEquiv Simplex)
open scoped Simplicial

def pureRow (b : B) (f : Singular.Z B F p) := liftBase b (Singular.values f)

lemma pureRow_val (b : B) (f : Singular.Z B F p) (u : Cell b p 0) :
    pureRow b f p 0 u = f.val (target u) := by
  simp only [pureRow,liftBase,at_same,Singular.values,endpoint,Equiv.apply_symm_apply]
  rfl

lemma pureRow_cycle (b : B) (f : Singular.Z B F p) : pureRow b f ∈ Cycle b p 0 := by
  have h : D b (pureRow b f) = 0 := by
    rw [pureRow,lift_D]
    have e : (fun s : Simplex (TopCat.of B) (p+1) =>
        ∑ i, Singular.values f (P202Specs.SingularChains.face i s)) = 0 :=
      funext (Singular.values_closed f)
    rw [e]
    funext i j u
    by_cases h : i ≠ p+1 ∨ j ≠ 0
    · exact congrFun (at_else _ h) u
    push Not at h
    obtain ⟨rfl,rfl⟩ := h
    simp [liftBase]
  rw [Cycle,Filtered.Complex.memZ,add_zero]
  refine ⟨lift_mem _ _,?_⟩
  change D b (pureRow b f) ∈ pieces b false _ _
  rw [h]
  exact AddSubgroup.zero_mem _

lemma leading_cut {r s i j : ℕ} {x y : Co b}
    (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b r s)
    (hi : p+r = i) (hj : q+s = j) (u : Cell b i j) :
    cup x y i j u =
      x p q (rect u (seg 0 p _ (by omega)) (seg 0 q _ (by omega))) *
      y r s (rect u (seg p r _ hi.le) (seg q s _ hj.le)) := by
  subst i j
  exact leading_cup hx.1 hy.1 u

lemma rect_id_h (u : Cell b p q) (g : SMap 0 q) :
    target (rect u (seg 0 p p (by omega)) g) = target u := by
  apply ContinuousMap.ext
  intro x
  change u.eval (realize (seg 0 p p _) x,_,1) = _
  rw [show seg 0 p p (by omega) = 𝟙 ⦋p⦌ from front_last,realize_id]
  exact u.finish _ _ _

lemma rect_id_v {s : C(Δ p,B)} (v : C(Δ q,Sections b s)) (g : SMap 0 p) :
    rect (cellOf v) g (seg 0 q q (by omega)) =
      cellOf ((Sections.restrict b s (realize g)).comp v) := by
  apply Cell.ext
  intro x y t
  change (cellOf v).eval (realize g x,realize (seg 0 q q _) y,t) = _
  rw [show seg 0 q q (by omega) = 𝟙 ⦋q⦌ from front_last,realize_id,cellOf_eval,cellOf_eval]
  rfl

lemma mixed_cut_left {x : Co b} (hx : x ∈ Cycle b 0 q)
    (f : Singular.Z B F p) {s : C(Δ p,B)} (v : C(Δ q,Sections b s)) :
    cup x (pureRow b f) p q (cellOf v) =
      x 0 q (cellOf ((Sections.restrict b s (realize (seg 0 0 p (by omega)))).comp v)) * f.val s := by
  rw [leading_cut (p := 0) (q := q) (r := p) (s := 0) hx (pureRow_cycle b f)
    (Nat.zero_add _) (Nat.add_zero _),pureRow_val,rect_id_h,target_cellOf,rect_id_v]

lemma mixed_cut_right {x : Co b} (hx : x ∈ Cycle b 0 q)
    (f : Singular.Z B F p) {s : C(Δ p,B)} (v : C(Δ q,Sections b s)) :
    cup (pureRow b f) x p q (cellOf v) =
      x 0 q (cellOf ((Sections.restrict b s (realize (seg p 0 p (by omega)))).comp v)) * f.val s := by
  rw [leading_cut (p := p) (q := 0) (r := 0) (s := q) (pureRow_cycle b f) hx
    (Nat.add_zero _) (Nat.zero_add _),pureRow_val,rect_id_h,target_cellOf,rect_id_v,mul_comm]

section
variable [SimplyConnectedSpace B]

lemma row_rep (a : Page b p 0) :
    ∃ f : Singular.Z B F p, a = class₂ p 0 (pureRow b f) ∧ rowIso b p a = Singular.cl B F p f := by
  obtain ⟨f,hf⟩ := Singular.reps (rowIso b p a)
  exact ⟨f,(rowIso b p).injective (hf.symm.trans (row_formula (pureRow_cycle b f) f
    (pureRow_val b f)).symm),hf.symm⟩

lemma column_constant {x : Co b} (hx : x ∈ Cycle b 0 q) (s : C(Δ 0,B)) :
    fiberValue b 0 q ⟨x 0 q,funext (leading_closed (p := 0) hx)⟩ s =
      columnIso b q (class₂ 0 q x) := by
  rw [column_formula hx]
  exact Singular.constant Singular.twice ((loopCoeff b q).cycles 0 ⟨x,hx⟩) s _

def scalar {V : Type} [AddCommGroup V] (v : V) (hv : v+v = 0) : F →+ V :=
  AddMonoidHom.mk' (fun c => c.val • v) (by
    intro a d
    have e : ∀ k : F, k = 0 ∨ k = 1 := by decide
    rcases e a with rfl|rfl <;> rcases e d with rfl|rfl <;>
      simp [show (1:F)+1 = 0 by decide,show (1:F).val = 1 by decide,hv])

def scale (v : Singular.H (Path b b) F q) := scalar v (Singular.twice v)

lemma mixed_formula {x y : Co b} (hx : x ∈ Cycle b 0 q) (hy : y ∈ Cycle b p q)
    (f : Singular.Z B F p) (g : C(Δ 0,Δ p))
    (he : ∀ (s : C(Δ p,B)) (v : C(Δ q,Sections b s)),
      y p q (cellOf v) = x 0 q (cellOf ((Sections.restrict b s g).comp v)) * f.val s) :
    (loopCoeff b q).iso p (class₂ p q y) =
      Singular.map (scale (b := b) (q := q) (columnIso b q (class₂ 0 q x))) B p (Singular.cl B F p f) := by
  change (loopCoeff b q).compare p _ = _
  rw [(loopCoeff b q).compare_class hy,Singular.map_cl]
  apply congrArg (Singular.cl B (Singular.H (Path b b) F q) p)
  apply Subtype.ext
  funext s
  let d := lead b p q ⟨y,hy⟩
  let z := lead b 0 q ⟨x,hx⟩
  change (localIso b s q).symm (Singular.cl _ _ _ (sectionZ s q d)) =
    (f.val s).val • columnIso b q (class₂ 0 q x)
  rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) (f.val s) with h|h
  · have hd : sectionZ s q d = 0 := by
      apply Subtype.ext
      funext v
      exact (he s v).trans (by rw [h,mul_zero];rfl)
    rw [hd,map_zero,map_zero]
    rw [h,show (0:F).val = 0 by decide,zero_smul]
  · have hd : sectionZ s q d = Singular.pullZ (Sections.restrict b s g) (sectionZ (s.comp g) q z) := by
      apply Subtype.ext
      funext v
      exact (he s v).trans (by rw [h,mul_one];rfl)
    rw [hd,← Singular.pull_cl,h,show (1:F).val = 1 by decide,one_smul,← column_constant hx (s.comp g)]
    apply (localIso b s q).injective
    rw [AddEquiv.apply_symm_apply,← localIso_natural b s g]
    exact congrArg _ ((localIso b (s.comp g) q).apply_symm_apply _).symm

def tensorValue (z : Page b 0 q) (a : Page b p 0) : Page b p q :=
  ((loopCoeff b q).iso p).symm
    (Singular.map (scale (b := b) (q := q) (columnIso b q z)) B p (rowIso b p a))

lemma column_row (z : Page b 0 q) (a : Page b p 0) :
    mul₂ ⟨0,q,z⟩ ⟨p,0,a⟩ = (⟨p,q,tensorValue (p := p) (q := q) z a⟩ : Graded b) := by
  obtain ⟨x,hx,rfl⟩ := reprPage z
  obtain ⟨f,rfl,he⟩ := row_rep a
  have h := pureRow_cycle b f
  have hc := ((laws b).formula hx h).1
  rw [zero_add,add_zero] at hc
  have ht := mixed_formula hx hc f (realize (seg 0 0 p (by omega)))
    (fun s v => mixed_cut_left hx f v)
  change mul₂ (pack _ _ _) (pack _ _ _) = _
  rw [mulPack hx h,zero_add,add_zero,tensorValue,he,← ht,AddEquiv.symm_apply_apply]
  rfl

lemma row_column (z : Page b 0 q) (a : Page b p 0) :
    mul₂ ⟨p,0,a⟩ ⟨0,q,z⟩ = (⟨p,q,tensorValue (p := p) (q := q) z a⟩ : Graded b) := by
  obtain ⟨x,hx,rfl⟩ := reprPage z
  obtain ⟨f,rfl,he⟩ := row_rep a
  have h := pureRow_cycle b f
  have hc := ((laws b).formula h hx).1
  rw [add_zero,zero_add] at hc
  have ht := mixed_formula hx hc f (realize (seg p 0 p (by omega)))
    (fun s v => mixed_cut_right hx f v)
  change mul₂ (pack _ _ _) (pack _ _ _) = _
  rw [mulPack h hx,add_zero,zero_add,tensorValue,he,← ht,AddEquiv.symm_apply_apply]
  rfl

end
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}
namespace Singular
variable {J : Type}

def coordinates (B : Type) [TopologicalSpace B] (p : ℕ) (J : Type) :
    H B (J → F) p →+ (J → H B F p) :=
  AddMonoidHom.mk' (fun a j => map (Pi.evalAddMonoidHom (fun _ : J => F) j) B p a)
    (fun _ _ => funext fun _ => map_add _ _ _)

lemma coordinates_bij (B : Type) [TopologicalSpace B] (p : ℕ) (J : Type) :
    Function.Bijective (coordinates B p J) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a
    obtain ⟨z,rfl⟩ := reps a
    intro h
    have he (j : J) := (cl_zero (mapZ (Pi.evalAddMonoidHom (fun _ : J => F) j) z)).mp (congrFun h j)
    apply (cl_zero _).mpr
    cases p with
    | zero =>
      exact (show z.val = 0 from funext fun s => funext fun j =>
        congrFun (show (mapZ (Pi.evalAddMonoidHom (fun _ : J => F) j) z).val = 0 from he j) s)
    | succ p =>
      change ∀ j, ∃ f, delta B F p f = (mapZ (Pi.evalAddMonoidHom (fun _ : J => F) j) z).val at he
      choose f hf using he
      refine ⟨fun s j => f j s,?_⟩
      funext s j
      change (∑ i, (fun k => f k (s.comp (face i)))) j = z.val s j
      rw [Finset.sum_apply]
      exact congrFun (hf j) s
  · intro g
    choose z hz using fun j => reps (g j)
    have h : delta B (J → F) p (fun s j => (z j).val s) = 0 := by
      funext s j
      change (∑ i, (fun k => (z k).val (s.comp (face i)))) j = 0
      rw [Finset.sum_apply]
      exact congrFun (show delta B F p (z j).val = 0 from (z j).property) s
    exact ⟨cl B _ p ⟨_,h⟩,funext hz⟩

def piIso (B : Type) [TopologicalSpace B] (p : ℕ) (J : Type) :
    H B (J → F) p ≃+ (J → H B F p) :=
  AddEquiv.ofBijective _ (coordinates_bij B p J)

lemma coordinates_scale {V : Type} [AddCommGroup V] (e : V ≃+ (J → F)) (v : V)
    (hv : v+v=0) (a : H B F p) (i : J) :
    piIso B p J (changeCoeff e B p (map (scalar v hv) B p a)) i = (e v i).val • a := by
  obtain ⟨z,rfl⟩ := reps a
  change cl B F p (mapZ (Pi.evalAddMonoidHom (fun _ : J => F) i)
    (mapZ e.toAddMonoidHom (mapZ (scalar v hv) z))) = _
  rw [← map_nsmul]
  apply congrArg (cl B F p)
  apply Subtype.ext
  funext s
  change e ((z.val s).val • v) i = (e v i).val • z.val s
  rw [map_nsmul,Pi.smul_apply]
  have h : ∀ r t : F, r.val • t = t.val • r := by decide
  exact h _ _
end Singular

section
variable {J : Type} [SimplyConnectedSpace B]

lemma column_twice (x : Page b 0 q) : x+x=0 := by
  apply (columnIso b q).injective
  rw [map_add,map_zero,Singular.twice]

def expansion (z : J → Page b 0 q) (hz : Basis z) : (J →₀ F) ≃+ Page b 0 q :=
  AddEquiv.ofBijective (Finsupp.liftAddHom (fun j => scalar (z j) (column_twice _))) hz

lemma expansion_one (z : J → Page b 0 q) (hz : Basis z) (j : J) :
    expansion z hz (Finsupp.single j 1) = z j := by
  change Finsupp.liftAddHom _ (Finsupp.single j 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  change (1 : F).val • z j = _
  rw [show (1:F).val = 1 by decide,one_smul]

variable [Finite J]

def fiberCoordinates (z : J → Page b 0 q) (hz : Basis z) :
    Singular.H (Path b b) F q ≃+ (J → F) :=
  ((columnIso b q).symm.trans (expansion z hz).symm).trans Finsupp.addEquivFunOnFinite

def splitting (z : J → Page b 0 q) (hz : Basis z) (p : ℕ) :
    Page b p q ≃+ (J →₀ Page b p 0) :=
  (((((loopCoeff b q).iso p).trans (Singular.changeCoeff (fiberCoordinates (b := b) (q := q) z hz) B p)).trans
    (Singular.piIso B p J)).trans (AddEquiv.piCongrRight fun _ => (rowIso b p).symm)).trans
      Finsupp.addEquivFunOnFinite.symm

lemma splitting_tensor (z : J → Page b 0 q) (hz : Basis z) (j : J) (a : Page b p 0) :
    splitting z hz p (tensorValue (p := p) (q := q) (z j) a) = Finsupp.single j a := by
  classical
  ext i
  apply (rowIso b p).injective
  change rowIso b p ((rowIso b p).symm (Singular.piIso B p J
    (Singular.changeCoeff (fiberCoordinates (b := b) (q := q) z hz) B p
      ((loopCoeff b q).iso p (tensorValue (p := p) (q := q) (z j) a))) i)) = _
  rw [AddEquiv.apply_symm_apply,tensorValue,AddEquiv.apply_symm_apply,scale,
    Singular.coordinates_scale]
  have he : fiberCoordinates (b := b) (q := q) z hz (columnIso b q (z j)) i = Finsupp.single j (1 : F) i := by
    change (expansion z hz).symm ((columnIso b q).symm (columnIso b q (z j))) i = _
    rw [AddEquiv.symm_apply_apply]
    exact DFunLike.congr_fun ((expansion z hz).symm_apply_eq.mpr (expansion_one z hz j).symm) i
  rw [he]
  by_cases h : j = i
  · subst i
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same,show (1:F).val = 1 by decide,one_smul]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

end

lemma mixed_nat {n : ℕ} [SimplyConnectedSpace (EMRepresentSpec.K (ZMod 2) (n+1)).space]
    (p q : ℕ) (hf : Finite (E n 0 q)) : Mixed n p q := by
  intro J _ z hz
  have : Finite J := Finite.of_injective z hz.inj
  refine ⟨splitting z hz p,fun j a => ?_⟩
  rw [column_row (p := p) (q := q)]
  exact congrArg (Graded.mk _ _) ((splitting z hz p).eq_symm_apply.mpr (splitting_tensor z hz j a))

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}

lemma basis_exists (A : Type) [AddCommGroup A] (h : ∀ x : A, x+x=0) :
    ∃ (J : Type) (z : J → A), Basis z := by
  let : Module (ZMod 2) A := AddCommGroup.zmodModule (n := 2)
    (fun x => by rw [two_smul,h])
  let e := Module.Free.chooseBasis (ZMod 2) A
  refine ⟨_,e,?_⟩
  have he : (fun a : Module.Free.ChooseBasisIndex (ZMod 2) A →₀ F =>
      a.sum fun j c => c.val • e j) = e.repr.symm := by
    funext a
    rw [Module.Basis.repr_symm_apply,Finsupp.linearCombination_apply]
    apply Finset.sum_congr rfl
    intro j _
    rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) (a j) with hc|hc
    · simp [hc]
    · simp [hc,show (1:F).val = 1 by decide]
  unfold Basis
  rw [he]
  exact e.repr.symm.bijective

def Commutes (x y : Graded b) := mul₂ x y = mul₂ y x

lemma sum_graded {l m i j : ℤ} {x y : Page b l m} {u v : Page b i j}
    (h : Graded.mk l m x = Graded.mk i j u) (e : Graded.mk l m y = Graded.mk i j v) :
    Graded.mk l m (x+y) = Graded.mk i j (u+v) := by
  obtain rfl : l = i := congrArg Graded.p h
  obtain rfl : m = j := congrArg Graded.q h
  rw [eq_of_heq (Graded.mk.inj h).2.2,eq_of_heq (Graded.mk.inj e).2.2]

lemma commutes_add {l m : ℤ} {x y : Page b l m} {z : Graded b}
    (hx : Commutes ⟨l,m,x⟩ z) (hy : Commutes ⟨l,m,y⟩ z) :
    Commutes ⟨l,m,x+y⟩ z := by
  obtain ⟨i,j,w⟩ := z
  change Graded.mk _ _ (cup₂ (x+y) w) = Graded.mk _ _ (cup₂ w (x+y))
  rw [(laws b).left,(laws b).right]
  exact sum_graded hx hy

lemma commutes_zero (l m : ℤ) (z : Graded b) : Commutes ⟨l,m,0⟩ z := by
  obtain ⟨i,j,w⟩ := z
  have e := (laws b).left (0 : Page b l m) 0 w
  have d := (laws b).right w (0 : Page b l m) 0
  rw [zero_add] at e d
  have h := (add_right_cancel ((zero_add _).trans e)).symm
  have k := (add_right_cancel ((zero_add _).trans d)).symm
  change Graded.mk _ _ (cup₂ (0 : Page b l m) w) = Graded.mk _ _ (cup₂ w (0 : Page b l m))
  rw [h,k,add_comm l i,add_comm m j]

lemma Commutes.flip {x y : Graded b} (h : Commutes x y) : Commutes y x := Eq.symm h

lemma commutes_mul {x y z : Graded b} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (mul₂ x y) z := by
  unfold Commutes at *
  rw [(laws b).assoc,hy,← (laws b).assoc,hx,(laws b).assoc]

lemma commutes_origin (x : Page b 0 0) (z : Graded b) : Commutes ⟨0,0,x⟩ z := by
  rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) (originMap b x) with h|h
  · rw [(map_eq_zero_iff _ (origin_bij b).1).mp h]
    exact commutes_zero _ _ _
  · rw [(origin_bij b).1 (h.trans (origin_unit b).symm)]
    exact ((laws b).units z).1.trans ((laws b).units z).2.symm

section
variable [SimplyConnectedSpace B]

lemma commute_of_axes (hf : ∀ q : ℕ, 0 < q → Finite (Page b 0 q)) (z : Graded b)
    (hr : ∀ p : ℕ, 0 < p → ∀ a : Page b p 0, Commutes ⟨p,0,a⟩ z)
    (hc : ∀ q : ℕ, 0 < q → ∀ a : Page b 0 q, Commutes ⟨0,q,a⟩ z) :
    ∀ x : Graded b, Commutes x z := by
  rintro ⟨l,m,x⟩
  by_cases ho : l < 0 ∨ m < 0
  · rw [((total b false).outside 2 l m ho).elim x 0]
    exact commutes_zero _ _ _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ l)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q; exact commutes_origin _ _
    exact hc q (by omega) x
  by_cases hq : q = 0
  · subst q; exact hr p (by omega) x
  have : Finite (Page b 0 q) := hf q (by omega)
  obtain ⟨J,d,hd⟩ := basis_exists (Page b 0 q) column_twice
  have : Finite J := Finite.of_injective d hd.inj
  let e := splitting d hd p
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact commutes_zero _ _ _
  | add a d ha hd => rw [map_add]; exact commutes_add ha hd
  | single j a =>
    have h : e.symm (Finsupp.single j a) = tensorValue (p := p) (q := q) (d j) a :=
      e.symm_apply_eq.mpr (splitting_tensor d hd j a).symm
    rw [h,← column_row]
    exact commutes_mul (hc _ (by omega) _) (hr _ (by omega) _)

lemma commutative_of_axes (hf : ∀ q : ℕ, 0 < q → Finite (Page b 0 q))
    (hr : ∀ i j : ℕ, 0 < i → 0 < j → ∀ (a : Page b i 0) (d : Page b j 0),
      Commutes ⟨i,0,a⟩ ⟨j,0,d⟩)
    (hc : ∀ i j : ℕ, 0 < i → 0 < j → ∀ (a : Page b 0 i) (d : Page b 0 j),
      Commutes ⟨0,i,a⟩ ⟨0,j,d⟩) : Commutative₂ b := by
  have h (i j : ℕ) (a : Page b i 0) (d : Page b 0 j) : Commutes ⟨i,0,a⟩ ⟨0,j,d⟩ :=
    (row_column d a).trans (column_row d a).symm
  intro x y
  refine commute_of_axes hf y ?_ ?_ x
  · intro p hp a
    exact (commute_of_axes hf _ (fun i hi d => hr _ _ hi hp d a)
      (fun j _ d => (h p j a d).flip) y).flip
  · intro q hq a
    exact (commute_of_axes hf _ (fun i _ d => h i q d a)
      (fun j hj d => hc _ _ hj hq d a) y).flip

end
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Singular
open ProductSpec (rVal rClass RC d)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex simplexEquiv)
open JointGeometry.Spectra.Specs

variable {X Y : TopCat.{0}} {P : Pair.{0}} {p q : ℕ}

abbrev Cocy (P : Pair.{0}) (p : ℕ) := (RC P F).cycles (p : ℤ)

def read (X : TopCat.{0}) (p : ℕ) : ProductSpec.Co X p F ≃+ Fn X F p where
  toFun f s := f (Finsupp.single ((simplexEquiv X p).symm s) 1)
  invFun g := Finsupp.lift F ℤ _ (fun s => g (simplexEquiv X p s))
  left_inv f := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ X p)).ext
    intro s
    simp [Finsupp.coe_basisSingleOne]
  right_inv g := by
    funext s
    simp
  map_add' _ _ := rfl

lemma read_single (f : ProductSpec.Co X p F) (t : Simplex X p) :
    read X p f (simplexEquiv X p t) = f (Finsupp.single t 1) := by
  change f (Finsupp.single ((simplexEquiv X p).symm _) 1) = _
  rw [Equiv.symm_apply_apply]

lemma read_d (f : ProductSpec.Co X p F) :
    read X (p+1) (d f) = delta X F p (read X p f) := by
  funext t
  obtain ⟨s,rfl⟩ := (simplexEquiv X (p+1)).surjective t
  rw [read_single]
  refine (congrArg f (P202.SingularChains.boundary_single ℤ ℤ X p s 1)).trans ?_
  rw [map_sum]
  change _ = ∑ i, read X p f ((simplexEquiv X (p+1) s).comp (face i))
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,RowHomotopy.sign]
  exact (read_single f (P202Specs.SingularChains.face i s)).symm

lemma read_pull (g : Y ⟶ X) (f : ProductSpec.Co X p F) (s : C(Δ p,Y)) :
    read Y p (ProductSpec.pull g f) s = read X p f (g.hom.comp s) := by
  obtain ⟨t,rfl⟩ := (simplexEquiv Y p).surjective s
  rw [read_single,RelativeLaws.pull_single]
  exact (read_single f _).symm

def readZ (P : Pair.{0}) (p : ℕ) : Cocy P p →+ Z P.space F p := by
  refine AddMonoidHom.mk' (fun a => ⟨read P.space p (rVal P F p a),?_⟩)
    (fun a g => Subtype.ext (by simp only [map_add];rfl))
  change delta _ _ _ _ = 0
  rw [← read_d,RelativeLaws.closed,map_zero]

lemma readZ_val (a : Cocy P p) (s : C(Δ p,P.space)) :
    (readZ P p a).val s = rVal P F p a (Finsupp.single ((simplexEquiv _ _).symm s) 1) := rfl

def normalize (b : X) (p : ℕ) : Fn X F p →+ Fn X F p :=
  AddMonoidHom.mk' (fun f t => f t - f (ContinuousMap.const _ b)) (by
    intro f g
    funext t
    simp only [Pi.add_apply]
    abel)

lemma normalize_d (b : X) (f : Fn X F p) :
    delta X F p (normalize (X := X) b p f) = normalize (X := X) b (p+1) (delta X F p f) := by
  funext s
  change (∑ i, (f (s.comp (face i)) - f (ContinuousMap.const _ b))) = _
  rw [Finset.sum_sub_distrib]
  rfl

def normalized (b : X) (z : Z X F p) : Z X F p :=
  ⟨normalize (X := X) b p z.val,by
    change delta X F p _ = 0
    rw [normalize_d,show delta X F p z.val = 0 from z.property,map_zero]⟩

lemma normalize_class (b : X) (z : Z X F (p+1)) :
    cl X F (p+1) (normalized (X := X) b z) = cl X F (p+1) z := by
  rw [eq_comm,← sub_eq_zero,← map_sub,cl_zero]
  let c := z.val (ContinuousMap.const _ b)
  have h : (∑ _ : Fin (p+3), c) = 0 :=
    congrFun (show delta X F (p+1) z.val = 0 from z.property) (ContinuousMap.const _ b)
  rw [Fin.sum_univ_succ] at h
  have e : (∑ _ : Fin (p+2), c) = c := add_left_cancel (h.trans (cancel c).symm)
  refine ⟨fun _ => c,?_⟩
  funext t
  change (∑ _ : Fin (p+2), c) = z.val t - (z.val t - c)
  rw [e,sub_sub_cancel]

lemma normalize_restrict (X : BasedSpace.{0}) (f : Fn X F p) :
    ProductSpec.pull (SmashSpec.pt X).inclusion
      ((read X.space p).symm (normalize (X := X.space) X.point p f)) = 0 := by
  apply (read (SmashSpec.pt X).sub p).injective
  rw [map_zero]
  funext s
  rw [read_pull]
  have h : (SmashSpec.pt X).inclusion.hom.comp s = ContinuousMap.const _ X.point :=
    ContinuousMap.ext fun t => (s t).property
  rw [h,AddEquiv.apply_symm_apply]
  exact sub_self _

lemma normalize_fixed (X : BasedSpace.{0}) (a : Cocy (SmashSpec.pt X) p) :
    normalize (X := X.space) X.point p (readZ _ p a).val = (readZ _ p a).val := by
  let t : C(Δ p,(SmashSpec.pt X).sub) := ContinuousMap.const _ ⟨X.point,rfl⟩
  have e := read_pull (SmashSpec.pt X).inclusion (rVal _ F p a) t
  rw [RelativeLaws.vanishing,map_zero] at e
  funext u
  change _ - (readZ _ p a).val (ContinuousMap.const _ X.point) = _
  exact sub_eq_self.mpr e.symm

end Singular
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Singular
open ProductSpec (rVal rClass RC d)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex simplexEquiv)
open JointGeometry.Spectra.Specs

variable {X Y : TopCat.{0}} {P : Pair.{0}} {p q : ℕ}

def write (X : TopCat.{0}) (p : ℕ) (z : Z X F p) := (read X p).symm z.val

lemma write_closed (a : Z X F p) : d (write X p a) = 0 := by
  apply (read X (p+1)).injective
  rw [read_d,write,AddEquiv.apply_symm_apply,map_zero]
  exact a.property

lemma write_readZ (a : Cocy P p) : write P.space p (readZ _ _ a) = rVal P F p a :=
  (read P.space p).symm_apply_apply _

lemma read_boundary (f : ProductSpec.Co X p F) :
    read X p f ∈ boundaries X F p ↔ RelativeLaws.ExactOn ∅ f := by
  cases p with
  | zero =>
    change read X 0 f = 0 ↔ _
    rw [map_eq_zero_iff _ (read X 0).injective]
    exact ⟨fun h => h.symm ▸ RelativeLaws.exact_zero,fun h => h.1 rfl⟩
  | succ p =>
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨by omega,fun k e => ?_⟩
      have hk : k = p := by omega
      subst k
      refine ⟨(read X p).symm u,by simp,?_⟩
      change d _ = f
      apply (read X (p+1)).injective
      rw [read_d,AddEquiv.apply_symm_apply]
      exact hu
    · intro h
      obtain ⟨u,_,hu⟩ := h.2 p rfl
      exact ⟨read X p u,(read_d u).symm.trans (congrArg (read X (p+1)) hu)⟩

lemma class_eq_iff (a g : Z X F p) :
    cl X F p a = cl X F p g ↔ RelativeLaws.ExactOn ∅ (write X p a - write X p g) := by
  rw [← sub_eq_zero,← map_sub,cl_zero,← read_boundary,map_sub,write,write,
    AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  rfl

lemma kernel_pointed (X : BasedSpace.{0}) (a : Cocy (SmashSpec.pt X) (p+1))
    (h : cl X F (p+1) (readZ _ _ a) = 0) :
    rClass _ F (p+1) a = 0 := by
  obtain ⟨f,hf⟩ := (cl_zero _).mp h
  refine RelativeLaws.relative_primitive _ a _ (normalize_restrict X f) ?_
  apply (read X.space (p+1)).injective
  rw [read_d,AddEquiv.apply_symm_apply,normalize_d]
  change delta X F p f = (readZ _ _ a).val at hf
  rw [hf,normalize_fixed]
  rfl

lemma read_product {r : ℕ} (e : p+q=r) (a : Z X F p) (g : Z X F q) (z : Z X F r)
    (h : ∀ s : C(Δ r,X), z.val s = a.val (s.comp (realize (seg 0 p r (by omega)))) *
      g.val (s.comp (realize (seg p q r e.le)))) :
    write X r z = ProductSpec.cup (LinearMap.mul ℤ F) e (write X p a) (write X q g) := by
  apply (read X r).injective
  rw [write,AddEquiv.apply_symm_apply]
  funext t
  obtain ⟨s,rfl⟩ := (simplexEquiv X r).surjective t
  rw [h,read_single,RelativeLaws.cup_single]
  have ev {k : ℕ} (f : Z X F k) (u : Simplex X k) :
      write X k f (Finsupp.single u 1) = f.val (simplexEquiv X k u) := by
    rw [← read_single,write,AddEquiv.apply_symm_apply]
  rw [ev,ev]
  rfl

end Singular

variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}

def loopCell (v : C(Δ q,Path b b)) : Cell b 0 q where
  eval := ⟨fun z => v z.2.1 z.2.2,by apply Continuous.eval <;> fun_prop⟩
  start _ y := (v y).source
  finish _ y z := (v y).target.trans (v z).target.symm

def constantSections (b : B) :
    C(Path b b,Sections b (ContinuousMap.const (Δ 0) b)) :=
  Sections.family (fun z => z.1) (by
    change Continuous fun z : (Path b b × Δ 0) × I => z.1.1 z.2
    exact Continuous.eval continuous_fst.fst continuous_snd)

lemma loopCell_eq (v : C(Δ q,Path b b)) :
    loopCell v = cellOf ((constantSections b).comp v) := by
  apply Cell.ext
  intro x y t
  rw [cellOf_eval]
  rfl

def loopZ (b : B) (q : ℕ) : Cycle b 0 q →+ Singular.Z (Path b b) F q :=
  (Singular.pullZ (constantSections b)).comp
    ((sectionZ (ContinuousMap.const _ b) q).comp (lead b 0 q))

lemma loopZ_val (a : Cycle b 0 q) (v : C(Δ q,Path b b)) :
    (loopZ b q a).val v = (show Co b from a.val) 0 q (loopCell v) := by
  rw [loopCell_eq]
  rfl

lemma loop_class [SimplyConnectedSpace B] {x : Co b} (hx : x ∈ Cycle b 0 q) :
    columnIso b q (class₂ 0 q x) = Singular.cl _ _ _ (loopZ b q ⟨x,hx⟩) := by
  let s := ContinuousMap.const (Δ 0) b
  let w := PathConnectedSpace.somePath (s (.single 0)) b
  let z := (sectionZ s q) (lead b 0 q ⟨x,hx⟩)
  have h : (Sections.loopEquiv b s w).toFun.comp (constantSections b) |>.Homotopic
      (ContinuousMap.id (Path b b)) :=
    (Sections.append_homotopic b (SimplyConnectedSpace.paths_homotopic w (Path.refl b))).trans
      (Sections.append_refl b b)
  rw [column_formula hx]
  change (localIso b s q).symm (Singular.cl _ _ _ z) =
    Singular.pull (constantSections b) F q (Singular.cl _ _ _ z)
  generalize Singular.cl _ _ _ z = c
  obtain ⟨d,rfl⟩ := (localIso b s q).surjective c
  rw [AddEquiv.symm_apply_apply]
  exact ((Singular.pull_comp _ _ d).symm.trans
    ((Singular.homotopic h d).trans (Singular.pull_id d))).symm

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Singular
open ProductSpec (rVal rClass RC d)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex simplexEquiv)
open JointGeometry.Spectra.Specs

variable {X Y : TopCat.{0}} {P : Pair.{0}} {p q : ℕ}
open OrdinarySpec SmashSpec OddPowerSpec
open P202Specs.RelativeSingularChains (projection relativeMap projection_map)

lemma to_class_zero (a : Cocy P (p+1)) (ha : rClass P F (p+1) a = 0) :
    cl P.space F (p+1) (readZ _ _ a) = 0 := by
  obtain ⟨u,_,hu⟩ := OrdinaryProducts.zero_primitive P a ha
  rw [cl_zero]
  change read P.space _ (rVal P F _ a) ∈ _
  rw [hu,read_d]
  exact ⟨_,rfl⟩

lemma to_class_eq (a g : Cocy P (p+1)) (ha : rClass P F (p+1) a = rClass P F (p+1) g) :
    cl P.space F (p+1) (readZ _ _ a) = cl P.space F (p+1) (readZ _ _ g) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact to_class_zero _ (by rw [map_sub,ha,sub_self])

def toClass (P : Pair.{0}) (p : ℕ) : Coh 2 P (p+1) →+ H P.space F (p+1) :=
  let f := Function.surjInv (RelativeLaws.reps P F (p+1))
  AddMonoidHom.mk' (fun x => cl P.space F (p+1) (readZ _ _ (f x))) (by
    intro x y
    rw [← map_add,← map_add]
    apply to_class_eq
    simp only [f,map_add,Function.surjInv_eq])

lemma toClass_rep (a : Cocy P (p+1)) :
    toClass P p (rClass P F (p+1) a) = cl P.space F (p+1) (readZ _ _ a) :=
  to_class_eq _ _ (Function.surjInv_eq (RelativeLaws.reps P F (p+1)) _)

lemma toClass_pull {Q : Pair.{0}} (f : Q ⟶ P) (x : Coh 2 P (p+1)) :
    toClass Q p (ProductSpec.hPull f F (p+1) x) =
      pull f.map.hom F (p+1) (toClass P p x) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P F (p+1) x
  rw [RelativeLaws.rClass_pull,toClass_rep,toClass_rep,pull_cl]
  apply congrArg (cl _ _ _)
  apply Subtype.ext
  change read Q.space _ (rVal Q F _ _) = _
  rw [RelativeLaws.rVal_pull]
  exact funext (read_pull f.map _)

lemma toClass_bij (X : BasedSpace.{0}) (p : ℕ) : Function.Bijective (toClass (pt X) p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨a,rfl⟩ := RelativeLaws.reps (pt X) F (p+1) x
    rw [toClass_rep]
    exact kernel_pointed X a
  · intro x
    obtain ⟨z,rfl⟩ := reps x
    let t := normalized (X := X.space) X.point z
    obtain ⟨a,ha⟩ := OddEvaluation.make_cycle (Q := pt X)
      (write X.space (p+1) t) (normalize_restrict X z.val) (write_closed t)
    have h : readZ (pt X) (p+1) a = t := by
      apply Subtype.ext
      change read X.space _ (rVal _ F _ a) = _
      rw [ha,write,AddEquiv.apply_symm_apply]
    refine ⟨rClass _ _ _ a,?_⟩
    rw [toClass_rep,h]
    exact normalize_class (X := X.space) X.point z

def pointedIso (X : BasedSpace.{0}) (p : ℕ) (hp : 0 < p) : H X F p ≃+ Coh 2 (pt X) p :=
  match p with
  | 0 => (by omega : False).elim
  | p+1 => (AddEquiv.ofBijective _ (toClass_bij X p)).symm

lemma pointedIso_rep (X : BasedSpace.{0}) (hp : 0 < p) (a : Cocy (pt X) p) :
    pointedIso X p hp (cl X F p (readZ _ _ a)) = rClass (pt X) F p a := by
  cases p with
  | zero => omega
  | succ p =>
    rw [pointedIso]
    exact (AddEquiv.ofBijective _ (toClass_bij X p)).symm_apply_eq.mpr (toClass_rep a).symm

lemma empty_restrict (f : ProductSpec.Co X p F) :
    ProductSpec.pull (absPair X).inclusion f = 0 := by
  apply (read (absPair X).sub p).injective
  funext t
  exact ((t (.single 0)).property : False).elim

def forget (X : BasedSpace.{0}) : absPair X.space ⟶ pt X := ⟨𝟙 _,fun _ h => False.elim h⟩

lemma forget_back (X : BasedSpace.{0}) (x : Coh 2 (pt X) p) :
    BocksteinSpec.back (projection sing (absPair X.space)) F p
        (ProductSpec.hPull (forget X) F p x) =
      BocksteinSpec.back (projection sing (pt X)) F p x := by
  let L := contra F ⋙ HomologicalComplex.homologyFunctor _ _ (p : ℤ)
  change (L.map (relativeMap sing (forget X)).op ≫
    L.map (projection sing (absPair X.space)).op) x = L.map (projection sing (pt X)).op x
  rw [← L.map_comp,← op_comp,projection_map]
  change L.map (sing.map (𝟙 X.space) ≫ projection sing (pt X)).op x = _
  rw [sing.map_id,Category.id_comp]

lemma abs_inj (X : TopCat.{0}) (p : ℕ) : Function.Injective (toClass (absPair X) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨a,rfl⟩ := RelativeLaws.reps (absPair X) F (p+1) x
  rw [toClass_rep,cl_zero]
  rintro ⟨f,hf⟩
  refine RelativeLaws.relative_primitive _ a ((read X p).symm f) (empty_restrict _) ?_
  apply (read X (p+1)).injective
  rw [read_d,AddEquiv.apply_symm_apply]
  exact hf

lemma absolute_rep (X : BasedSpace.{0}) (hp : 0 < p) (z : Z X F p) :
    ∃ a : Cocy (absPair X.space) p,
      BocksteinSpec.back (projection sing (absPair X.space)) F p (rClass _ F p a) =
        BocksteinSpec.back (projection sing (pt X)) F p (pointedIso X p hp (cl X F p z)) ∧
      readZ _ _ a = z := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨a,ha⟩ := OddEvaluation.make_cycle (Q := absPair X.space)
      (write X.space _ z) (empty_restrict _) (write_closed z)
    have h : readZ (absPair X.space) _ a = z := by
      apply Subtype.ext
      change read X.space _ (rVal _ F _ a) = _
      rw [ha,write,AddEquiv.apply_symm_apply]
    refine ⟨a,?_,h⟩
    rw [← forget_back]
    apply congrArg _
    apply abs_inj X.space p
    rw [toClass_rep,h,toClass_pull,pointedIso]
    change _ = pull (ContinuousMap.id X) F _ ((AddEquiv.ofBijective _ (toClass_bij X p))
      ((AddEquiv.ofBijective _ (toClass_bij X p)).symm (cl X F _ z)))
    rw [AddEquiv.apply_symm_apply,pull_id]

end Singular
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open scoped unitInterval
open RowHomotopy (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Singular
open ProductSpec (rVal rClass RC d)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex simplexEquiv)
open JointGeometry.Spectra.Specs

variable {X Y : TopCat.{0}} {P : Pair.{0}} {p q : ℕ}
open OrdinarySpec SmashSpec OddPowerSpec

open HomologicalComplex
open JointTopology.Bundles.Comparison (weakChains)

lemma weak_pointed {A D : BasedSpace.{0}} (f : BasedMap A D)
    (h : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) (p : ℕ) :
    Function.Bijective (EMRepresentSpec.pullH f F p) := by
  have he : homotopyEquivalences _ _ (sing.map (pointed f).map) :=
    (homotopyEquivalences_extendMap_iff
      (P202Specs.SingularChains.chainMap ℤ ℤ (pointed f).map)
      (P202Specs.SingularChains.degreeEmbedding 0)).mpr (weakChains f.hom h)
  have hi : IsIso ((Counit.co F p).map (sing.map (pointed f).map).op) := by
    generalize sing.map (pointed f).map = g at he ⊢
    obtain ⟨e,rfl⟩ := he
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      (((Ordinary.isoOfEquiv e F).2).quasiIsoAt (p : ℤ))
  exact (Counit.reduced f F p inferInstance).2 inferInstance

lemma weak_pull {A D : BasedSpace.{0}} (f : BasedMap A D)
    (h : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) (p : ℕ) (hp : 0 < p) :
    Function.Bijective (pull f.hom F p) := by
  cases p with
  | zero => omega
  | succ p =>
    have e : (pull f.hom F (p+1)) ∘ (toClass (pt D) p) =
        (toClass (pt A) p) ∘ (EMRepresentSpec.pullH f F (p+1)) := by
      funext x
      exact (toClass_pull (pointed f) x).symm
    apply (Function.Bijective.of_comp_iff _ (toClass_bij D p)).mp
    rw [e]
    exact (toClass_bij A p).comp (weak_pointed f h (p+1))

open RelativeLaws (ExactOn)
def Product (a : Z X F p) (d : Z X F q) (z : Z X F (p+q)) : Prop :=
  write X (p+q) z = ProductSpec.cup (LinearMap.mul ℤ F) rfl (write X p a) (write X q d)

lemma product_unique (a a' : Z X F p) (d d' : Z X F q) {z z' : Z X F (p+q)}
    (ha : cl X F p a = cl X F p a') (hd : cl X F q d = cl X F q d')
    (h : Product (X := X) a d z) (h' : Product (X := X) a' d' z') :
    cl X F (p+q) z = cl X F (p+q) z' := by
  rw [class_eq_iff,h,h']
  have L := RelativeLaws.exact_left (T := ∅) OrdinaryProducts.cupLeibniz
    (LinearMap.mul ℤ F) _ _ ((class_eq_iff a a').mp ha) (write_closed d) (by simp)
  have R := RelativeLaws.exact_right (T := ∅) OrdinaryProducts.cupLeibniz
    (LinearMap.mul ℤ F) _ _ (write_closed a') ((class_eq_iff d d').mp hd) (by simp)
  rw [RelativeLaws.cup_sub_left] at L
  rw [RelativeLaws.cup_sub_right] at R
  exact L.trans R

lemma product_swap_same {r : ℕ} (e : p+q=r) (e' : q+p=r)
    (a : Z X F p) (d : Z X F q) (z z' : Z X F r)
    (h : write X r z = ProductSpec.cup (LinearMap.mul ℤ F) e (write X p a) (write X q d))
    (h' : write X r z' = ProductSpec.cup (LinearMap.mul ℤ F) e' (write X q d) (write X p a)) :
    cl X F r z = cl X F r z' := by
  rw [class_eq_iff,h,h']
  obtain ⟨_,hz,hs⟩ := OrdinaryProducts.gradedCup X F F F (LinearMap.mul ℤ F) p q r e
    _ _ (write_closed a) (write_closed d)
  have hf : (LinearMap.mul ℤ F).flip = LinearMap.mul ℤ F := by
    ext x y
    exact mul_comm y x
  have sign (v : ProductSpec.Co X r F) : ((-1:ℤ)^(p*q)) • v = v := by
    apply LinearMap.ext
    intro t
    exact RowHomotopy.sign _ _
  rw [hf,sign] at hz hs
  exact ⟨hz,fun k hk => by
    obtain ⟨c,_,hc⟩ := hs k hk
    exact ⟨c,by simp,hc⟩⟩

lemma product_swap {T : Type} (G : ∀ r, H X F r → T)
    (a : Z X F p) (d : Z X F q) (z : Z X F (p+q)) (z' : Z X F (q+p))
    (h : Product (X := X) a d z) (h' : Product (X := X) d a z') :
    G _ (cl X F _ z) = G _ (cl X F _ z') := by
  have aux (r : ℕ) (e : q+p=r) (v : Z X F r)
      (hv : write X r v = ProductSpec.cup (LinearMap.mul ℤ F) e (write X q d) (write X p a)) :
      G _ (cl X F _ v) = G _ (cl X F _ z') := by
    subst r
    exact congrArg _ (product_unique d d a a rfl rfl hv h')
  have castZ (r : ℕ) (e : q+p=r) :
      ∃ v : Z X F r, write X r v =
        ProductSpec.cup (LinearMap.mul ℤ F) e (write X q d) (write X p a) := by
    subst r
    exact ⟨z',h'⟩
  obtain ⟨v,hv⟩ := castZ (p+q) (Nat.add_comm _ _)
  exact (congrArg (G _) (product_swap_same rfl (Nat.add_comm _ _) a d z v h hv)).trans
    (aux _ _ v hv)

lemma pointed_product (A : BasedSpace.{0}) (c : Cups 2 (pt A)) (hc : IsCup c)
    (hp : 0 < p) (hq : 0 < q)
    (a : Z A F p) (d : Z A F q) (z : Z A F (p+q))
    (h : Product (X := A.space) a d z) :
    pointedIso A (p+q) (by omega) (cl A F _ z) =
      c p q (pointedIso A p hp (cl A F _ a)) (pointedIso A q hq (cl A F _ d)) := by
  obtain ⟨a',ha⟩ := RelativeLaws.reps (pt A) F p (pointedIso A p hp (cl A F _ a))
  obtain ⟨d',hd⟩ := RelativeLaws.reps (pt A) F q (pointedIso A q hq (cl A F _ d))
  obtain ⟨z',hz,he⟩ := hc p q a' d'
  rw [← ha,← hd,← he,← pointedIso_rep A (by omega : 0 < p+q) z']
  apply congrArg _
  apply product_unique a (readZ _ _ a') d (readZ _ _ d') _ _ h
  · unfold Product
    erw [write_readZ z',write_readZ a',write_readZ d']; exact hz
  · apply (pointedIso A p hp).injective
    rw [pointedIso_rep,ha]
  · apply (pointedIso A q hq).injective
    rw [pointedIso_rep,hd]

end Singular
end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open RowHomotopy (F)
open JointGeometry.Spectra.Specs
open EMRepresentSpec OddPowerSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma connectedBase (n : ℕ) (hn : 1 ≤ n) : SimplyConnectedSpace (K F (n+1)).space := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨(Counit.connectedK F _ (by omega)).1,?_⟩
  intro x γ
  have := Counit.truncated F (n+1) 0 (by omega) (by omega) x
  have : Subsingleton (HomotopyGroup.Pi 1 (K F (n+1)).space x) :=
    MulOpposite.op_injective.subsingleton
  have t := (KTheoryFoundations.TopologyModelSpec.piOneIso x).symm.injective.subsingleton
  rw [← Path.Homotopic.Quotient.eq]
  exact congrArg FundamentalGroup.toPath (t.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl x⟧))

structure Axis {B : Type} [TopologicalSpace B] (b : B) (A : BasedSpace.{0}) (l m : ℕ → ℤ) where
  iso : ∀ i, 0 < i → Page b (l i) (m i) ≃+ Singular.H A F i
  rep : ∀ i, Page b (l i) (m i) → Singular.Z A F i
  spec : ∀ i hi a, iso i hi a = Singular.cl A F i (rep i a)
  mul : ∀ i j (hi : 0 < i) (hj : 0 < j) a d,
    ∃ z : Singular.Z A F (i+j), Singular.Product (X := A.space) (rep i a) (rep j d) z ∧
      mul₂ ⟨l i,m i,a⟩ ⟨l j,m j,d⟩ =
        (⟨l (i+j),m (i+j),(iso (i+j) (by omega)).symm (Singular.cl A F _ z)⟩ : Graded b)

namespace Axis
variable {B : Type} [TopologicalSpace B] {b : B} {A : BasedSpace.{0}} {l m : ℕ → ℤ}
    (D : Axis b A l m)

def reduced (i : ℕ) (hi : 0 < i) := (D.iso i hi).trans (Singular.pointedIso A i hi)

include D in
lemma comm (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (a : Page b (l i) (m i)) (d : Page b (l j) (m j)) :
    Commutes ⟨l i,m i,a⟩ ⟨l j,m j,d⟩ := by
  obtain ⟨z,h,e⟩ := D.mul i j hi hj a d
  obtain ⟨w,k,u⟩ := D.mul j i hj hi d a
  unfold Commutes
  rw [e,u]
  let G : ∀ r, Singular.H A F r → Graded b := fun r x =>
    if hr : 0 < r then ⟨l r,m r,(D.iso r hr).symm x⟩ else ⟨0,0,0⟩
  simpa only [G,dite_eq_left (show 0 < i+j by omega),dite_eq_left (show 0 < j+i by omega)]
    using Singular.product_swap (X := A.space) G _ _ z w h k

lemma compatible (c : Cups 2 (pt A)) (hc : IsCup c) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) x y :
    mul₂ ⟨l i,m i,(D.reduced i hi).symm x⟩ ⟨l j,m j,(D.reduced j hj).symm y⟩ =
      (⟨l (i+j),m (i+j),(D.reduced (i+j) (by omega)).symm (c i j x y)⟩ : Graded b) := by
  obtain ⟨z,h,e⟩ := D.mul i j hi hj ((D.reduced i hi).symm x) ((D.reduced j hj).symm y)
  rw [e]
  apply congrArg (Graded.mk _ _)
  apply (D.reduced (i+j) (by omega)).eq_symm_apply.mpr
  simp only [reduced,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rw [Singular.pointed_product A c hc hi hj _ _ z h,← D.spec i hi,← D.spec j hj]
  simp [reduced]

end Axis

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2

namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open RowHomotopy (F)
open JointGeometry.Spectra.Specs
open EMRepresentSpec OddPowerSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open P202Specs.SingularChains (Simplex simplexEquiv)
namespace Singular
open ProductSpec (cup cross pull)
lemma product_exists {X : TopCat.{0}} {p q : ℕ} (a : Z X F p) (d : Z X F q) :
    ∃ z, Product (X := X) a d z := by
  let w := ProductSpec.cup (LinearMap.mul ℤ F) rfl (write X p a) (write X q d)
  have h : ProductSpec.d w = 0 := by
    unfold w
    rw [OrdinaryProducts.cupLeibniz,write_closed,write_closed]
    simp [ProductSpec.cup,ProductSpec.cross,ProductSpec.pull]
  refine ⟨⟨read X (p+q) w,?_⟩,(read X _).symm_apply_apply w⟩
  change delta X F _ _ = 0
  rw [← read_d,h,map_zero]
end Singular

variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}
lemma row_write (b : B) (f : Singular.Z B F p) :
    pureRow b f = liftBase b (p := p) fun s =>
      Singular.write (TopCat.of B) p f (Finsupp.single s 1) := by
  unfold pureRow
  congr 1
  funext s
  rw [← Singular.read_single,Singular.write,AddEquiv.apply_symm_apply]
  rfl

def rows (A : BasedSpace.{0}) [SimplyConnectedSpace A.space] :
    Axis A.point A Nat.cast (fun _ => 0) where
  iso i _ := rowIso A.point i
  rep _ a := (row_rep a).choose
  spec _ _ a := (row_rep a).choose_spec.2
  mul i j hi hj a d := by
    obtain ⟨z,hz⟩ := Singular.product_exists (X := A.space)
      (row_rep a).choose (row_rep d).choose
    refine ⟨z,hz,?_⟩
    have h := mulPack (pureRow_cycle A.point (row_rep a).choose)
      (pureRow_cycle A.point (row_rep d).choose)
    conv at h => rhs; rw [add_zero,← Nat.cast_add]
    conv at h => rhs; rw [row_write,row_write,lift_product]; erw [← hz]; erw [← row_write A.point z]
    have he := row_formula (pureRow_cycle A.point z) z (pureRow_val A.point z)
    rw [← he,AddEquiv.symm_apply_apply]
    exact (congrArg₂ mul₂ (congrArg (Graded.mk _ _) (row_rep a).choose_spec.1)
      (congrArg (Graded.mk _ _) (row_rep d).choose_spec.1)).trans h

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2

namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open RowHomotopy (F)
open JointGeometry.Spectra.Specs
open EMRepresentSpec OddPowerSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : Type} [TopologicalSpace B] {b : B} [SimplyConnectedSpace B]
    (A : BasedSpace.{0}) (u : C(A,Path b b))
    (hu : ∀ i : ℕ, 0 < i → Function.Bijective (Singular.pull u F i))

def colIso (i : ℕ) (hi : 0 < i) :=
  (columnIso b i).trans (AddEquiv.ofBijective _ (hu i hi))

lemma col_spec {i : ℕ} (hi : 0 < i) {x : Co b} (hx : x ∈ Cycle b 0 i) :
    colIso A u hu i hi (class₂ 0 i x) =
      Singular.cl A F i (Singular.pullZ u (loopZ b i ⟨x,hx⟩)) := by
  change Singular.pull u F i (columnIso b i _) = _
  rw [loop_class hx,Singular.pull_cl]

def columns : Axis b A (fun _ => 0) Nat.cast where
  iso := colIso A u hu
  rep i a := Singular.pullZ u (loopZ b i ⟨(reprPage a).choose,(reprPage a).choose_spec.1⟩)
  spec i hi a := (congrArg _ (reprPage a).choose_spec.2).trans
    (col_spec A u hu hi (reprPage a).choose_spec.1)
  mul i j hi hj a d := by
    have hx := (reprPage a).choose_spec.1
    have hy := (reprPage d).choose_spec.1
    have hz : cup (reprPage a).choose (reprPage d).choose ∈ Cycle b 0 ↑(i+j) := by
      simpa only [zero_add,Nat.cast_add] using ((laws b).formula hx hy).1
    refine ⟨Singular.pullZ u (loopZ b (i+j) ⟨_,hz⟩),?_,?_⟩
    · apply Singular.read_product (X := A.space) rfl
      intro s
      simp only [Singular.pullZ,AddMonoidHom.mk'_apply,loopZ_val]
      exact leading_cut (p := 0) (r := 0) (q := i) (s := j) hx hy rfl rfl (loopCell (u.comp s))
    · rw [← col_spec A u hu (by omega) hz,AddEquiv.symm_apply_apply]
      have h := mulPack hx hy
      conv at h => rhs; rw [zero_add,← Nat.cast_add]
      exact (congrArg₂ mul₂ (congrArg (Graded.mk _ _) (reprPage a).choose_spec.2)
        (congrArg (Graded.mk _ _) (reprPage d).choose_spec.2)).trans h

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2

namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open CategoryTheory
open RowHomotopy (F)
open JointGeometry.Spectra.Specs
open EMRepresentSpec OddPowerSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open JointGeometry.CWReplacement.Specs
open P202Specs.SingularChains (simplexEquiv)

theorem identify : Expected.identify := by
  intro n hn hf
  have := connectedBase n hn
  let h : SpectrumProof := Linearize.spectrum F
  let u : C((K F n).space,Path (base n) (base n)) := (adjoint (sigma F h n)).hom
  have hu : ∀ i : ℕ, 0 < i → Function.Bijective (Singular.pull u F i) :=
    Singular.weak_pull (adjoint (sigma F h n)) (Counit.range F h n hn).2.1
  let R := rows (K F (n+1))
  let L := columns (B := (K F (n+1)).space) (b := base n) (K F n) u hu
  have fin (i : ℕ) (hi : 0 < i) : Finite (E n 0 i) := by
    have := hf i hi
    exact Finite.of_injective _ (L.reduced i hi).injective
  refine ⟨⟨commutative_of_axes (B := (K F (n+1)).space) fin R.comm L.comm,
    origin (base n),origin_unit (base n),R.reduced,L.reduced,R.compatible,L.compatible,
    ?_,?_,?_⟩⟩
  · intro j hj a
    refine ⟨horizontal_cycle a,?_⟩
    change Singular.pointedIso (K F (n+1)) j hj (rowIso (base n) j _) = _
    rw [← Singular.pointedIso_rep (K F (n+1)) hj a]
    apply congrArg _
    apply row_formula (horizontal_cycle a)
    intro v
    simp only [horizontal,at_same]
    rfl
  · intro j hj x hx h'
    have hc : x ∈ Cycle (base n) 0 j := by simpa only [Cycle,zero_add] using hx
    change Restricted h' x (Singular.pointedIso (K F n) j hj
      (colIso (K F n) u hu j hj (class₂ 0 j x)))
    rw [col_spec _ _ _ hj hc]
    obtain ⟨a,ha,he⟩ := Singular.absolute_rep (K F n) hj
      (Singular.pullZ u (loopZ (base n) j ⟨x,hc⟩))
    refine ⟨a,ha,fun s => ?_⟩
    have e := congrArg (fun z => z.val (simplexEquiv (K F n).space j s)) he
    dsimp only at e
    rw [Singular.readZ_val,Equiv.symm_apply_apply] at e
    refine e.trans ?_
    simp only [Singular.pullZ,AddMonoidHom.mk'_apply,loopZ_val]
    rfl
  · intro p hp q
    rcases lt_trichotomy q 0 with hq|rfl|hq
    · exact mixed_negative n p q hq
    · exact mixed_zero n p
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
    exact mixed_nat i j (fin j (by omega))

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2

