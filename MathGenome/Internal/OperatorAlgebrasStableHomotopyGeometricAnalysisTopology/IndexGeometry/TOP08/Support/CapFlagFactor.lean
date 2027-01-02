import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapFlagFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothCapTorsion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

/-! Independence of the cap comparison from the lifted representative.
The tensor descent and row computations are adapted from the supplied
SmoothPD draft, using the diagonal on a filling chain here. -/
noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells P202Specs.AlexanderWhitney P202Specs.CupProduct
open scoped TensorProduct Classical

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {A B : Subcomplex X}
  {C D U V : Chains (Pi1 X b)} {p q n : ℕ}

/-- Evaluation of a lifted tensor in a single pair of cellular coordinates. -/
def evaluate (P : Model A b C) (Q : Model B b D)
    (j : Fin (C.r p)) (k : Fin (D.r q)) :
    Summand ℤ (TopCat.of (IdSpace b)) (TopCat.of (IdSpace b)) p q →ₗ[ℤ] RingOf (Pi1 X b) :=
  (LinearMap.mul' ℤ (RingOf (Pi1 X b))).comp (TensorProduct.map
    (bar.toAddMonoidHom.toIntLinearMap.comp ((LinearMap.proj j).comp (P.read p)))
    ((LinearMap.proj k).comp (Q.read q)))

variable (P : Model A b C) (Q : Model B b D)

lemma evaluate_pure (j : Fin (C.r p)) (k : Fin (D.r q))
    (x : ZChain (IdSpace b) p) (y : ZChain (IdSpace b) q) :
    evaluate P Q j k (x ⊗ₜ[ℤ] y) = bar (P.read p x j) * Q.read q y k := by
  rfl

lemma evaluate_diagonal (w : ZChain (IdSpace b) n) (e : p+q=n)
    (j : Fin (C.r p)) (k : Fin (D.r q)) :
    evaluate P Q j k (chainDiagonal ℤ (TopCat.of (IdSpace b)) n w ⟨(p,q),e⟩) =
      entry P Q w p q e j k := by
  conv_lhs => rw [← w.sum_single]
  simp only [Finsupp.sum, map_sum, Finset.sum_apply, P202.CupProduct.chainDiagonal_single,
    entry, front, back]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, evaluate_pure]

abbrev cover (b : X) := TopCat.of (IdSpace b)

abbrev pushL {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (a : C(Y,Z)) (m : ℕ) :
    ZChain Y m →ₗ[ℤ] ZChain Z m := push a m

lemma deck_read (g : Pi1 X b) (x : ZChain (IdSpace b) p) :
    P.read p (pushL (DeckChains.moving (ContinuousMap.id X) b g) p x) =
      LocalSpec.unitG b g • P.read p x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single s m =>
    rw [show Finsupp.single s m = m • (Finsupp.single s (1 : ℤ)) by simp]
    rw [map_smul, map_smul, map_smul, smul_comm (LocalSpec.unitG b g) m]
    unfold pushL push
    erw [P202.SingularChains.chainMap_single]
    exact congrArg _ (P.deck p g s _ (fun _ => rfl))


lemma simultaneous (g : Pi1 X b) (j : Fin (C.r p)) (k : Fin (D.r q))
    (z : Summand ℤ (cover b) (cover b) p q) :
    let a := DeckChains.moving (ContinuousMap.id X) b g
    evaluate P Q j k (TensorProduct.map (pushL a p) (pushL a q) z) = evaluate P Q j k z := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul, evaluate_pure, evaluate_pure, deck_read, deck_read,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, DeckChains.bar_mul]
    unfold LocalSpec.unitG
    rw [DeckChains.bar_single, mul_assoc, ← mul_assoc (MonoidAlgebra.single g⁻¹ _),
      MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def, one_mul]

structure NaturalTensor (n m : ℕ) where
  hom : ∀ X : TopCat.{0}, P202Specs.SingularChains.Chains ℤ X n →ₗ[ℤ] Total ℤ X X m
  natural : ∀ {X Y : TopCat.{0}} (f : Quiver.Hom X Y),
    (totalMap ℤ f f m).comp (hom X) =
      (hom Y).comp ((P202Specs.SingularChains.chainMap ℤ ℤ f).f n).hom

variable {m : ℕ} (H : NaturalTensor n m)

def tensor (e : p+q=m) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    ZChain (IdSpace b) n →ₗ[ℤ] RingOf (Pi1 X b) :=
  (evaluate P Q j k).comp ((LinearMap.proj ⟨(p,q),e⟩).comp (H.hom (cover b)))

lemma tensor_invariant (e : p+q=m) (j : Fin (C.r p)) (k : Fin (D.r q))
    (g : Pi1 X b) (w : ZChain (IdSpace b) n) :
    tensor P Q H e j k (pushL (DeckChains.moving (ContinuousMap.id X) b g) n w) =
    tensor P Q H e j k w := by
  let a := DeckChains.moving (ContinuousMap.id X) b g
  have h := DFunLike.congr_fun (H.natural (TopCat.ofHom a)) w
  refine (congrArg (fun t : Total ℤ (cover b) (cover b) m =>
    evaluate P Q j k (t ⟨(p,q),e⟩)) h.symm).trans ?_
  exact simultaneous P Q g j k (H.hom (cover b) w ⟨(p,q),e⟩)


lemma read_inside {Y : Type} [TopologicalSpace Y] (a : C(Y,IdSpace b))
    (ha : ∀ y, (a y).val.1 ∈ A.carrier) (x : ZChain Y p) :
    P.read p (pushL a p x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single s m =>
    rw [show Finsupp.single s m = m • (Finsupp.single s (1 : ℤ)) by simp,
        map_smul, map_smul]
    have h : P.read p (pushL a p (Finsupp.single s 1)) = 0 := by
      unfold pushL push
      erw [P202.SingularChains.chainMap_single]
      exact P.lower p _ (fun t => Or.inl (ha (eval s t)))
    rw [h,smul_zero]

lemma tensor_inside {Y : Type} [TopologicalSpace Y] (a : C(Y,IdSpace b))
    (ha : (∀ y, (a y).val.1 ∈ A.carrier) ∨ (∀ y, (a y).val.1 ∈ B.carrier))
    (e : p+q=m) (j : Fin (C.r p)) (k : Fin (D.r q)) (w : ZChain Y n) :
    tensor P Q H e j k (pushL a n w) = 0 := by
  have h := DFunLike.congr_fun (H.natural (TopCat.ofHom a)) w
  refine (congrArg (fun t : Total ℤ (cover b) (cover b) m =>
    evaluate P Q j k (t ⟨(p,q),e⟩)) h.symm).trans ?_
  suffices ∀ z : Summand ℤ (TopCat.of Y) (TopCat.of Y) p q,
      evaluate P Q j k (TensorProduct.map (pushL a p) (pushL a q) z) = 0 from
    this (H.hom (TopCat.of Y) w ⟨(p,q),e⟩)
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul,evaluate_pure]
    rcases ha with ha|ha
    · rw [read_inside P a ha, Pi.zero_apply, map_zero, zero_mul]
    · rw [read_inside Q a ha, Pi.zero_apply, mul_zero]


open JointTopology.Homotopy SubgroupCover

abbrev down (b : X) : C(IdSpace b,X) :=
  ⟨projection (ContinuousMap.id X) b, continuous_fst.comp continuous_subtype_val⟩

abbrev post {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(Y,Z)) (s : S Y n) := postSimplex (TopCat.ofHom a) n s

lemma push_single {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(Y,Z)) (s : S Y n) (m : ℤ) :
    pushL a n (Finsupp.single s m) = Finsupp.single (post a s) m :=
  P202.SingularChains.chainMap_single ℤ ℤ _ _ _ _

open P202.Topology.SubgroupCoverConstruction Set Topology

/-- Uniqueness only needs sheets over points in the image. -/
lemma unique_projection {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    (u v : C(Y,IdSpace b)) (y₀ : Y)
    (h : ∀ x, (u x).val.1 = (v x).val.1) (h0 : u y₀ = v y₀) : u = v := by
  let := JointTopology.CWTopology.localPaths X
  have hs := JointTopology.CWTopology.semilocal X
  let a : C(IdSpace b,HCover.Spec.Total b) :=
    ⟨fun y => y.val.2,continuous_snd.comp continuous_subtype_val⟩
  have he (x) : endpoint ⊥ (a (u x)) = endpoint ⊥ (a (v x)) :=
    (u x).property.symm.trans ((h x).trans (v x).property)
  have H (x) : ∀ᶠ y in 𝓝 x, u y = v y ↔ u x = v x := by
    obtain ⟨U,hx,_,hu⟩ := neighborhoodBasis X hs (endpoint ⊥ (a (u x))) univ isOpen_univ trivial
    obtain ⟨_,S,dis,all⟩ := evenlyCovered (⊥ : Subgroup (Pi1 X b)) hs hu
    have hf : a (u x) ∈ ⋃ s ∈ S, s.chart.source := by rw [all]; exact hx
    have hg : a (v x) ∈ ⋃ s ∈ S, s.chart.source := by rw [all,mem_preimage,← he]; exact hx
    obtain ⟨s,hs',hsx⟩ := mem_iUnion₂.mp hf
    obtain ⟨t,ht,htx⟩ := mem_iUnion₂.mp hg
    have test (y) (hy : a (u y) ∈ s.chart.source) (hz : a (v y) ∈ t.chart.source) :
        u y = v y ↔ s = t := by
      constructor
      · intro e
        by_contra ne
        rw [e] at hy
        exact disjoint_left.mp (dis hs' ht ne) hy hz
      · rintro rfl
        apply Subtype.ext
        apply Prod.ext (h y)
        exact s.chart.injOn hy hz (by rw [s.projection]; exact he y)
    filter_upwards [(s.chart.open_source.preimage (a.continuous.comp u.continuous)).mem_nhds hsx,
      (t.chart.open_source.preimage (a.continuous.comp v.continuous)).mem_nhds htx] with y hy hz
    exact (test y hy hz).trans (test x hsx htx).symm
  have cl : IsClopen {x | u x = v x} :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
      (H x).mono fun _ hy => mt hy.mp hx),
     isOpen_iff_mem_nhds.mpr fun x hx => (H x).mono fun _ hy => hy.mpr hx⟩
  exact ContinuousMap.ext fun x => show x ∈ {x | u x = v x} by rw [cl.eq_univ ⟨_,h0⟩]; trivial

lemma same_projection
    {s t : S (IdSpace b) n} (h : post (down b) s = post (down b) t) :
    ∃ g : Pi1 X b, post (DeckChains.moving (ContinuousMap.id X) b g) s = t := by
  have hx (x : DualCells.D n) : (eval s x).val.1 = (eval t x).val.1 :=
    congrArg (fun u : S X n => eval u x) h
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive (pt s).val.2 (pt t).val.2
    ((pt s).property.symm.trans ((hx (base n)).trans (pt t).property))
  refine ⟨g, (P202Specs.SingularChains.simplexEquiv _ _).injective ?_⟩
  let a := DeckChains.moving (ContinuousMap.id X) b g
  exact unique_projection (a.comp (eval s)) (eval t) (base n) hx (Subtype.ext (Prod.ext (hx _) hg))

lemma tensor_fibre
    (e : p+q=m) (j : Fin (C.r p)) (k : Fin (D.r q))
    {s t : S (IdSpace b) n} (h : post (down b) s = post (down b) t) :
    tensor P Q H e j k (Finsupp.single s 1) = tensor P Q H e j k (Finsupp.single t 1) := by
  obtain ⟨g,rfl⟩ := same_projection h
  rw [← push_single, tensor_invariant]


theorem descent {W : Type} [AddCommGroup W]
    (f : ZChain (IdSpace b) n →ₗ[ℤ] W)
    (hf : ∀ {s t : S (IdSpace b) n}, post (down b) s = post (down b) t →
      f (Finsupp.single s 1) = f (Finsupp.single t 1))
    (hi : ∀ t : S (IdSpace b) n, ((∀ x, (eval t x).val.1 ∈ A.carrier) ∨
      (∀ x, (eval t x).val.1 ∈ B.carrier)) → f (Finsupp.single t 1) = 0)
    (w : ZChain (IdSpace b) n) (hw : supported A.carrier (pushL (down b) n w) ∨
      supported B.carrier (pushL (down b) n w)) : f w = 0 := by
  let a (s : S X n) : W :=
    if h : ∃ t : S (IdSpace b) n, post (down b) t = s then
      f (Finsupp.single h.choose 1) else 0
  let l : ZChain X n →ₗ[ℤ] W := Finsupp.llift _ ℤ ℤ _ a
  have ls (s : S X n) (m : ℤ) : l (Finsupp.single s m) = m • a s := by
    simp [l,Finsupp.llift_apply]
  have hfac : f = l.comp (pushL (down b) n) := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (ZChain (IdSpace b) n)).ext
    intro s
    change f (Finsupp.single s 1) = l (pushL (down b) n (Finsupp.single s 1))
    rw [push_single, ls, one_smul]
    have ht : ∃ t : S (IdSpace b) n, post (down b) t = post (down b) s := ⟨s,rfl⟩
    unfold a
    rw [dite_eq_left ht]
    exact hf ht.choose_spec.symm
  change f w = 0
  rw [hfac, LinearMap.comp_apply]
  generalize pushL (down b) n w = y at *
  rw [← y.sum_single]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [ls]
  suffices a s = 0 by rw [this,smul_zero]
  unfold a
  split
  next h =>
    let t := h.choose
    have ht : post (down b) t = s := h.choose_spec
    have hin : (∀ x, (eval t x).val.1 ∈ A.carrier) ∨ (∀ x, (eval t x).val.1 ∈ B.carrier) := by
      rcases hw with ha | hb
      · have hi := ha s hs
        rw [← ht] at hi
        exact .inl hi
      · have hi := hb s hs
        rw [← ht] at hi
        exact .inr hi
    exact hi t hin
  next => rfl

/-- The tensor descends to relative chains downstairs, even though
the selected lifts need not assemble into a cycle upstairs. -/
theorem tensor_vanishes

    (e : p+q=m) (j : Fin (C.r p)) (k : Fin (D.r q))
    (w : ZChain (IdSpace b) n) (hw : supported A.carrier (pushL (down b) n w) ∨
      supported B.carrier (pushL (down b) n w)) :
    tensor P Q H e j k w = 0 := by
  refine descent (A := A) (B := B) (tensor P Q H e j k)
    (fun h => tensor_fibre P Q H e j k h) ?_ w hw
  intro t hin
  let u := (P202Specs.SingularChains.simplexEquiv (TopCat.of (DualCells.D n)) n).symm
    (ContinuousMap.id _)
  have hu : post (eval t) u = t := by
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    change (eval t).comp (eval u) = eval t
    erw [show eval u = ContinuousMap.id _ from Equiv.apply_symm_apply _ _]
    rfl
  have hz := tensor_inside P Q H (eval t) hin e j k (Finsupp.single u 1)
  rw [push_single,hu] at hz
  exact hz


def diagonal (n : ℕ) : NaturalTensor n n :=
  ⟨fun Y => chainDiagonal ℤ Y n,fun f => P202.CupProduct.chainDiagonal_natural ℤ f n⟩
lemma row_apply {G : Type} [Group G] {I J : Type} [Fintype I] [DecidableEq I]
    (f : (I → RingOf G) →ₗ[RingOf G] (J → RingOf G)) (x : I → RingOf G) (k : J) :
    f x k = ∑ i, x i * f (Pi.single i 1) k := by
  have hx : x = ∑ i, x i • Pi.single i (1 : RingOf G) := by
    ext i : 1
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma evaluate_left (j : Fin (C.r p)) (k : Fin (D.r q))
    (z : Summand ℤ (cover b) (cover b) (p+1) q) :
    evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q z) =
      ∑ i : Fin (C.r (p+1)), bar (C.d p (Pi.single i 1) j) * evaluate P Q i k z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx,hy,mul_add,Finset.sum_add_distrib]
  | tmul x y =>
    change evaluate P Q j k ((chainBoundary ℤ (cover b) p x) ⊗ₜ[ℤ] y) = _
    rw [evaluate_pure, show P.read p (chainBoundary ℤ (cover b) p x) =
      C.d p (P.read (p+1) x) from (P.comm p x).symm]
    erw [row_apply (C.d p)]
    simp only [map_sum, Finset.sum_mul, DeckChains.bar_mul, evaluate_pure, mul_assoc]

lemma evaluate_right (j : Fin (C.r p)) (k : Fin (D.r q))
    (z : Summand ℤ (cover b) (cover b) p (q+1)) :
    evaluate P Q j k (rightBoundary ℤ (cover b) (cover b) p q z) =
      ∑ i : Fin (D.r (q+1)), evaluate P Q j i z * D.d q (Pi.single i 1) k := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx,hy,add_mul,Finset.sum_add_distrib]
  | tmul x y =>
    change evaluate P Q j k (x ⊗ₜ[ℤ] (chainBoundary ℤ (cover b) q y)) = _
    rw [evaluate_pure, show Q.read q (chainBoundary ℤ (cover b) q y) =
      D.d q (Q.read (q+1) y) from (Q.comm q y).symm]
    erw [row_apply (D.d q)]
    simp only [Finset.mul_sum, evaluate_pure, mul_assoc]


def RowFormula (w : ZChain (IdSpace b) (n+1)) (E : Dual n C U)
    (i : ℤ) (L : U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1)) : Prop :=
    ∀ (p q : ℕ) (e : p+q=n+1) (t : i+1=q) (j : Fin (C.r p)) (k : Fin (D.r q)),
      L (Pi.single (E.index p i (by omega) j) 1) (Fin.cast (congrArg D.r t.symm) k) =
        ((-1 : ℤ)^p) • tensor P Q (diagonal (n+1)) e j k w

/-- Signed cap of the filling chain, including its value on
cochains one degree above the fundamental dimension. -/
theorem homotopyRows (w : ZChain (IdSpace b) (n+1)) (E : Dual n C U) :
    ∃ h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1),
    ∀ i, RowFormula P Q w E i (h i) := by
  refine (Classical.skolem (p := RowFormula P Q w E)).mp ?_
  intro i
  by_cases ok : ∃ p q : ℕ, p+q=n+1 ∧ i+1=q
  · obtain ⟨p,q,e,t⟩ := ok
    let a := E.index p i (by omega)
    let d := finCongr (congrArg D.r t.symm)
    let M : Matrix (Fin (U.r i)) (Fin (D.r (i+1))) (RingOf (Pi1 X b)) :=
      fun j k => ((-1 : ℤ)^p) • tensor P Q (diagonal (n+1)) e (a.symm j) (d.symm k) w
    refine ⟨M.toLinearMapRight',?_⟩
    intro u v eu tv j k
    obtain rfl : v = q := by omega
    obtain rfl : u = p := by omega
    change M.toLinearMapRight' (Pi.single (a j) 1) (d k) = _
    change (LinearMap.toMatrixRight' (M.toLinearMapRight')) (a j) (d k) = _
    rw [show LinearMap.toMatrixRight' (M.toLinearMapRight') = M from LinearEquiv.apply_symm_apply _ _]
    simp [M]
  · refine ⟨0,?_⟩
    intro p q e t
    exact (ok ⟨p,q,e,t⟩).elim

omit [CWStructure X] in
lemma sign_cancel (p : ℕ) (x y : RingOf (Pi1 X b)) :
    (((-1 : ℤ)^(((p : ℤ)+1)%2).toNat) • x) * (((-1 : ℤ)^(p+1)) • y) = x * y := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  have he : Even ((((p : ℤ)+1)%2).toNat + (p+1)) := by rw [Nat.even_iff]; omega
  rw [he.neg_one_pow, one_smul]


lemma left_term (w : ZChain (IdSpace b) (n+1)) (E : Dual n C U)
    (h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1))
    (hh : ∀ i, RowFormula P Q w E i (h i))
    (i : ℤ) (t : i+1=q) (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    h i (U.d i (Pi.single (E.index p (i+1) (by omega) j) 1))
        (Fin.cast (congrArg D.r t.symm) k) =
      evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
        (chainDiagonal ℤ (cover b) (n+1) w ⟨(p+1,q),by omega⟩)) := by
  rw [row_apply, evaluate_left]
  let a := E.index (p+1) i (by omega)
  rw [← Equiv.sum_comp a]
  apply Finset.sum_congr rfl
  intro l _
  unfold a
  erw [E.diff p i (by omega) j l, hh i (p+1) q (by omega) t l k]
  exact sign_cancel p _ _

lemma right_term (w : ZChain (IdSpace b) (n+1)) (E : Dual n C U)
    (h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1))
    (hh : ∀ i, RowFormula P Q w E i (h i))
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    D.d q (h q (Pi.single (E.index p q (by omega) j) 1)) k =
      ((-1 : ℤ)^p) • evaluate P Q j k (rightBoundary ℤ (cover b) (cover b) p q
        (chainDiagonal ℤ (cover b) (n+1) w ⟨(p,q+1),by omega⟩)) := by
  erw [row_apply (D.d q), evaluate_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he := hh q p (q+1) (by omega) rfl j l
  change h q (Pi.single (E.index p q (by omega) j) 1) l = _ at he
  rw [he,smul_mul_assoc]
  rfl


theorem changeMap {G : Type} [Group G] {L M : Chains G}
    (f : SimpleMaps.Map L M) (h : ∀ i, L.V i →ₗ[RingOf G] M.V (i+1)) :
    ∃ g : SimpleMaps.Map L M, ∀ i x, f.app (i+1) x =
      g.app (i+1) x + M.d (i+1) (h (i+1) x) + h i (L.d i x) := by
  have aux : ∀ j : ℤ, ∃ u : L.V j →ₗ[RingOf G] M.V j,
      ∀ i (e : i+1=j), u = e ▸ (f.app (i+1) - (M.d (i+1)).comp (h (i+1)) - (h i).comp (L.d i)) := by
    intro j
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, i+1=j := ⟨j-1,by omega⟩
    refine ⟨f.app (i+1) - (M.d (i+1)).comp (h (i+1)) - (h i).comp (L.d i),?_⟩
    intro l hl
    obtain rfl : l = i := by omega
    rfl
  choose g hg using aux
  have eq (i : ℤ) x : g (i+1) x = f.app (i+1) x - M.d (i+1) (h (i+1) x) - h i (L.d i x) := by
    rw [hg (i+1) i rfl]
    rfl
  refine ⟨⟨g,?_⟩,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, i+1=j := ⟨j-1,by omega⟩
    intro x
    rw [eq,eq,map_sub,map_sub,M.dd,L.dd,map_zero,f.comm,sub_zero,sub_zero]
  · intro i x
    change _ = g (i+1) x + _ + _
    rw [eq]
    abel


omit [CWStructure X] in
lemma shift_value (E : Dual n C U) (f : SimpleMaps.Map U D)
    (r s : ℤ) (t : r = s) (e : (p : ℤ)+s=n) (j : Fin (C.r p)) (k : Fin (D.r s)) :
    f.app r (Pi.single (E.index p r (by omega) j) 1) (Fin.cast (congrArg D.r t.symm) k) =
      f.app s (Pi.single (E.index p s e j) 1) k := by
  subst r
  rfl

omit [CWStructure X] in
lemma shift_right (E : Dual n C U) (h : ∀ i, U.V i →ₗ[RingOf (Pi1 X b)] D.V (i+1))
    (r s : ℤ) (t : r = s) (e : (p : ℤ)+s=n) (j : Fin (C.r p)) (k : Fin (D.r s)) :
    D.d r (h r (Pi.single (E.index p r (by omega) j) 1)) (Fin.cast (congrArg D.r t.symm) k) =
      D.d s (h s (Pi.single (E.index p s e j) 1)) k := by
  subst r
  rfl


/-- The diagonal of a relative filling computes the difference of the two
cap matrices. No boundary equation upstairs is required. -/
lemma filling_difference (w v : ZChain (IdSpace b) n) (c : ZChain (IdSpace b) (n+1))
    (hc : supported A.carrier (pushL (down b) n (w-v-chainBoundary ℤ (cover b) n c)))
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    entry P Q w p q e j k - entry P Q v p q e j k =
      evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
        (chainDiagonal ℤ (cover b) (n+1) c ⟨(p+1,q),by omega⟩)) +
      (-1 : ℤ)^p • evaluate P Q j k (rightBoundary ℤ (cover b) (cover b) p q
        (chainDiagonal ℤ (cover b) (n+1) c ⟨(p,q+1),by omega⟩)) := by
  have h := tensor_vanishes P Q (diagonal n) e j k _ (Or.inl hc)
  rw [map_sub,map_sub,sub_eq_zero] at h
  have he := DFunLike.congr_fun (P202.CupProduct.chainDiagonal_boundary ℤ (cover b) n) c
  have hz := (congrArg (fun z : Total ℤ (cover b) (cover b) n =>
    evaluate P Q j k (z ⟨(p,q),e⟩)) he).trans h.symm
  change evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) c ⟨(p+1,q),by omega⟩) +
    (-1 : ℤ)^p • rightBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) c ⟨(p,q+1),by omega⟩)) = _ at hz
  rw [map_add,map_smul] at hz
  exact ((congrArg₂ (· - ·) (evaluate_diagonal P Q w e j k)
    (evaluate_diagonal P Q v e j k)).symm.trans hz.symm)

theorem replace_by_filling (w v : ZChain (IdSpace b) n) (c : ZChain (IdSpace b) (n+1))
    (hc : supported A.carrier (pushL (down b) n (w-v-chainBoundary ℤ (cover b) n c)))
    (E : Dual n C U) (f : SimpleMaps.Map U D) (hf : capMatrix false P Q w E f) :
    ∃ g : SimpleMaps.Map U D, capMatrix false P Q v E g ∧ Homotopic g f := by
  obtain ⟨h,hh⟩ := homotopyRows P Q c E
  obtain ⟨g,hg⟩ := changeMap f h
  refine ⟨g,?_,h,hg⟩
  intro p q e j k
  obtain ⟨i,t⟩ : ∃ i : ℤ, i+1=q := ⟨q-1,by omega⟩
  have eq := congrFun (hg i (Pi.single (E.index p (i+1) (by omega) j) 1))
    (Fin.cast (congrArg D.r t.symm) k)
  rw [Pi.add_apply,Pi.add_apply,shift_value E f _ _ t (by omega) j k,
    shift_value E g _ _ t (by omega) j k,shift_right E h _ _ t (by omega) j k,hf p q e] at eq
  have hd := filling_difference P Q w v c hc e j k
  rw [← left_term P Q c E h hh i t e j k, ← right_term P Q c E h hh e j k] at hd
  simp only [Bool.false_eq_true,ite_false] at eq ⊢
  rw [eq] at hd
  linear_combination (norm := abel) hd

/-- There are no unconstrained rows outside the interval of cap degrees. -/
theorem cap_unique (w : ZChain (IdSpace b) n) (E : Dual n C U)
    (f g : SimpleMaps.Map U D) (hf : capMatrix false P Q w E f)
    (hg : capMatrix false P Q w E g) : f = g := by
  suffices f.app = g.app by cases f; cases g; congr
  funext i
  apply LinearMap.toMatrixRight'.injective
  apply Matrix.ext
  intro j k
  have hi : 0 ≤ i := by
    by_contra! h
    let := Q.cw
    have := Q.enum.negative i h
    have := k.isLt
    omega
  have hj : i ≤ n := by
    by_contra! h
    let l := (E.index ((n : ℤ)-i) i (by omega)).symm j
    let := P.cw
    have ha := P.enum.negative ((n : ℤ)-i) (by omega)
    have hb := l.isLt
    omega
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := ⟨i.toNat,by omega⟩
  obtain ⟨p,e⟩ : ∃ p : ℕ, p+q=n := ⟨n-q,by omega⟩
  obtain ⟨a,rfl⟩ := (E.index p q (by omega)).surjective j
  exact (hf p q e a k).trans (hg p q e a k).symm

open Structures FlagComparison SmoothManifolds.ModelData

/-- The derivative on a face together with the coordinate sum is injective.
This argument works for any supplied smooth triangulation. -/
theorem face_dimension (M : Geometry.Space) (P : SimpleSpec.SmoothPair M (M.model.boundary M))
    {s : Finset P.V} (hs : s ∈ P.K.faces) : s.card ≤ M.dim+1 := by
  by_cases hn : s.Nonempty
  · let x : ↥(realization P.K) := ⟨bary s, mem_iUnion₂.mpr ⟨s,hs,bary_mem hn⟩⟩
    let c := chartAt (ModelSpace M.dim M.kind) (P.h x)
    have hc := M.compatible (chart_mem_atlas (ModelSpace M.dim M.kind) (P.h x))
    obtain ⟨U,_,_,g,_,hi,_⟩ := P.smooth s hs _ ⟨c,hc,rfl⟩ x (bary_mem hn)
      (mem_chart_source _ _)
    let l : (↥s → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    let d := (fderiv ℝ g (fun i : ↥s => x.val i.val)).toLinearMap
    have inj : Function.Injective (d.prod l) := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro y hy
      have hd : d y = 0 := congrArg Prod.fst hy
      have hl : l y = 0 := congrArg Prod.snd hy
      apply hi
      · simpa [l,LinearMap.sum_apply] using hl
      · simp
      · change d y = d 0
        rw [hd,map_zero]
    have h := LinearMap.finrank_le_finrank_of_injective inj
    simpa [Module.finrank_prod,Euclidean] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    omega

/-- Recover the face condition used by the flag projection directly from
the equality of open cells with simplex interiors. -/
theorem face_closed (M : Geometry.Space) (P : SimpleSpec.SmoothPair M (M.model.boundary M)) :
    faceClosed P.h (M.model.boundary M) := by
  let := P.cw
  refine (congrArg (faceClosed P.h) P.carrier).mp ?_
  intro x hx y h
  by_contra hy
  obtain ⟨n,k,hk⟩ := mem_iUnion₂.mp (show x ∈ P.sub.carrier from hx)
  rw [P.interiors] at hk
  obtain ⟨z,hz,s,xf,zf,xp,zp⟩ := approach_face (P.h.symm x) (P.h.symm y) h
    (P.h ⁻¹' P.sub.carrierᶜ) ((P202.Topology.subcomplexClosed P.sub).isOpen_compl.preimage
      P.h.continuous) (by simpa using hy)
  have he : (P.cells n k.val).val = s := by
    ext v
    exact ⟨fun hv => Classical.byContradiction fun hn => (hk.2 v hv).ne' (xf.2.1 v hn),
      fun hv => Classical.byContradiction fun hn => (xp v hv).ne' (hk.1.2.1 v hn)⟩
  apply hz
  apply mem_iUnion₂.mpr
  refine ⟨n,k,?_⟩
  rw [P.interiors,he]
  simp only [mem_ofPred_eq,Homeomorph.symm_apply_apply]
  exact ⟨zf,zp⟩
open P202Specs.RelativeSingularChains LocalSpec

omit [CWStructure X] in
lemma support_iff (T : Set X) (z : ZChain X n) :
    supported T z ↔ Singular.π (TopCat.of X) T n z = 0 := by
  obtain ⟨a,ha⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨TopCat.of X,T⟩ n
  rw [← a.injective.eq_iff, map_zero]
  change _ ↔ a ((P202Specs.RelativeSingularChains.projection
    (P202Specs.SingularChains.chainFunctor ℤ ℤ) ⟨TopCat.of X,T⟩).f n z) = 0
  rw [ha]
  constructor
  · intro hz
    ext s
    exact not_not.mp (fun h => s.property (hz s.val (Finsupp.mem_support_iff.mpr h)))
  · intro hz s hs
    by_contra h
    exact Finsupp.mem_support_iff.mp hs (DFunLike.congr_fun hz ⟨s,h⟩)

omit [CWStructure X] in
lemma boundary_supported (T : Set X) (z : ZChain X (n+1)) (hz : supported T z) :
    supported T (chainBoundary ℤ (TopCat.of X) n z) := by
  rw [support_iff] at hz ⊢
  have h : Singular.π (TopCat.of X) T n (chainBoundary ℤ (TopCat.of X) n z) =
      Singular.diff (TopCat.of X) T n (Singular.π (TopCat.of X) T (n+1) z) :=
    congrArg (fun g => ModuleCat.Hom.hom g z) ((P202Specs.RelativeSingularChains.projection
      (P202Specs.SingularChains.chainFunctor ℤ ℤ) ⟨TopCat.of X,T⟩).comm (n+1) n).symm
  rw [h,hz,map_zero]

open FlagComparison
theorem lift_chain (b : X) (c : ZChain X n) :
    ∃ w : ZChain (IdSpace b) n,
      supported (connectedComponent b)ᶜ (c - pushL (down b) n w) := by
  let := JointTopology.CWTopology.localPaths X
  induction c using Finsupp.induction_linear with
  | zero =>
    refine ⟨0,?_⟩
    simp [supported]
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u+v,?_⟩
    rw [map_add,add_sub_add_comm]
    exact sup_add hu hv
  | single s m =>
    by_cases hs : Joined b (pt s)
    · obtain ⟨p⟩ := hs
      let a := liftMap s (Path.Homotopic.Quotient.mk p)
      let l : C(DualCells.D n, IdSpace b) :=
        ⟨fun t => ⟨(eval s t,a t),rfl⟩, ((eval s).continuous.prodMk a.continuous).subtype_mk _⟩
      let t := (P202Specs.SingularChains.simplexEquiv (cover b) n).symm l
      refine ⟨Finsupp.single t m,?_⟩
      have ht : post (down b) t = s := by
        apply (P202Specs.SingularChains.simplexEquiv _ _).injective
        rfl
      rw [push_single, ht,sub_self]
      exact sup_zero
    · refine ⟨0,?_⟩
      rw [map_zero,sub_zero]
      apply sup_single
      intro t ht
      rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff] at ht
      exact hs (ht.trans ⟨(PathConnectedSpace.somePath t (base n)).map (eval s).continuous⟩)

theorem replace_representative (ha : (connectedComponent b)ᶜ ⊆ A.carrier)
    (w v : ZChain (IdSpace b) n)
    (he : relZero A.carrier (pushL (down b) n w - pushL (down b) n v))
    (E : Dual n C U) (f : SimpleMaps.Map U D) (hf : capMatrix false P Q w E f) :
    ∃ g : SimpleMaps.Map U D, capMatrix false P Q v E g ∧ Homotopic g f := by
  obtain ⟨y,hy⟩ := he
  obtain ⟨c,hc⟩ := lift_chain b y
  apply replace_by_filling P Q w v c _ E f hf
  have H := boundary_supported A.carrier _ (sup_mono ha hc)
  change supported A.carrier (pushL (down b) n w - pushL (down b) n v -
    chainBoundary ℤ (TopCat.of X) n y) at hy
  have h0 : pushL (down b) n (chainBoundary ℤ (cover b) n c) =
      chainBoundary ℤ (TopCat.of X) n (pushL (down b) (n+1) c) :=
    congrArg (fun f => ModuleCat.Hom.hom f c)
      (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (down b)) n).symm
  rw [map_sub,map_sub,h0]
  erw [(integralD X n).map_sub] at H
  change supported A.carrier (pushL (down b) n w - pushL (down b) n v - integralD X n y) at hy
  have he := sup_add hy H
  rw [sub_add_sub_cancel] at he
  exact he

theorem flag_representative (M : Geometry.Space)
    (P : SimpleSpec.SmoothPair M (M.model.boundary M))
    {z : ZChain M M.dim} (hz : relCycle (M.model.boundary M) z) :
    ∃ y : ZChain M M.dim, (∀ s ∈ y.support, flag P.h s) ∧
      relCycle (M.model.boundary M) y ∧ relZero (M.model.boundary M) (y-z) := by
  have ha := face_closed M P
  obtain ⟨x,hx,hxz,hs⟩ := small_relative_cycle P.h hz
  refine ⟨projectFlags P.h M.dim x,?_,project_relCycle P.h ha hs hx,?_⟩
  · intro t ht
    obtain ⟨s,hs',hr⟩ := map_support _ _ ht
    have hsimplex := project_simplex (hs s hs') hr
    apply FlagCap.flag_of_rank hsimplex
    obtain ⟨a,hm,hK,he⟩ := hsimplex
    rw [FlagCap.lastFace_eq P.h hm (fun u => funext (he u))]
    exact face_dimension M P (hK _).1
  · rw [show projectFlags P.h M.dim x - z = x-z-(x-projectFlags P.h M.dim x) by abel]
    exact relZero_sub hxz (project_relZero P.h ha hs hx)

omit [CWStructure X] in
/-- Every full flag that contributes to the relative cap has unit
coefficient. It suffices to test at the center of that flag. -/
theorem flag_unit {V : Type} {K : Structures.Complex V} (h : Triangulation K X)
    {T : Set X} (ha : faceClosed h T) {z y : ZChain X n} (hz : fundamental T z)
    (hy : relZero T (y-z)) (hf : ∀ s ∈ y.support, flag h s)
    (s : S X n) (hs : flag h s) (hn : ¬inside T s) :
    y s = 1 ∨ y s = -1 := by
  have hx : eval s (center n) ∉ T := by
    intro hx
    apply hn
    intro t
    apply ha _ hx
    intro v hv
    apply FlagCap.coords_zero (of_flag hs) _ t
    obtain ⟨a,hm,hK,he⟩ := hs
    rw [FlagCap.lastFace_eq h hm (fun u => funext (he u))]
    intro hv'
    rw [he] at hv
    exact (Finset.sum_pos' (fun i _ => mul_nonneg (center_pos i).le (bary_nonneg _ _))
      ⟨Fin.last n,Finset.mem_univ _,mul_pos (center_pos _) (bary_pos hv')⟩).ne' hv
  apply local_unit hz hy _ hx (flag_local_cycle h hs)
  intro t ht u hu
  apply Finsupp.mem_support_iff.mp ht
  by_cases e : s = t
  · subst t
    simp
  · have ht0 : y t = 0 := by
      by_contra hne
      exact e (flag_point_unique h hs (hf t (Finsupp.mem_support_iff.mpr hne)) u
        (show eval t u = eval s (center n) from hu).symm).1
    simp [ht0,e]

/-- Select a lift over each simplex not entirely omitted by the relative model.
The point used to find the path need not be the first vertex. -/
theorem choose_lifts (ha : (connectedComponent b)ᶜ ⊆ A.carrier) (n : ℕ) :
    ∃ l : ∀ s : S X n, ¬inside A.carrier s → S (IdSpace b) n,
      ∀ s h, post (down b) (l s h) = s := by
  let := JointTopology.CWTopology.localPaths X
  have aux (s : S X n) (hn : ¬inside A.carrier s) :
      ∃ t : S (IdSpace b) n, post (down b) t = s := by
    obtain ⟨u,hu⟩ := not_forall.mp hn
    have hj : eval s u ∈ connectedComponent b := by
      by_contra he
      exact hu (ha he)
    rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff] at hj
    obtain ⟨p⟩ := hj.trans ⟨(PathConnectedSpace.somePath u (base n)).map (eval s).continuous⟩
    let a := liftMap s (Path.Homotopic.Quotient.mk p)
    let t : C(DualCells.D n, IdSpace b) :=
      ⟨fun x => ⟨(eval s x,a x),rfl⟩, ((eval s).continuous.prodMk a.continuous).subtype_mk _⟩
    refine ⟨(P202Specs.SingularChains.simplexEquiv (cover b) n).symm t,?_⟩
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    rfl
  exact ⟨fun s h => (aux s h).choose,fun s h => (aux s h).choose_spec⟩

variable (l : ∀ s : S X n, ¬inside A.carrier s → S (IdSpace b) n)

def liftedSum (y : ZChain X n) : ZChain (IdSpace b) n :=
  ∑ s ∈ y.support, if h : ¬inside A.carrier s then Finsupp.single (l s h) (y s) else 0

theorem sum_projects (hl : ∀ s h, post (down b) (l s h) = s) (y : ZChain X n) :
    supported A.carrier (y - pushL (down b) n (liftedSum l y)) := by
  unfold liftedSum
  rw [map_sum]
  conv => arg 2; lhs; rw [← y.sum_single]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply sup_sum
  intro s _
  split
  next h =>
    rw [push_single,hl,sub_self]
    exact sup_zero
  next h =>
    rw [map_zero,sub_zero]
    exact sup_single (not_not.mp h) _

theorem sum_entries (y : ZChain X n) (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    entry P Q (liftedSum l y) p q e j k =
      ∑ s ∈ y.support, if h : ¬inside A.carrier s then
        y s • (bar (P.read p (Finsupp.single (front e (l s h)) 1) j) *
          Q.read q (Finsupp.single (back e (l s h)) 1) k) else 0 := by
  rw [← evaluate_diagonal]
  change tensor P Q (diagonal n) e j k (liftedSum l y) = _
  rw [liftedSum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split
  next h =>
    change evaluate P Q j k (chainDiagonal ℤ (cover b) n (Finsupp.single (l s h) (y s))
      ⟨(p,q),e⟩) = _
    rw [P202.CupProduct.chainDiagonal_single,map_smul,evaluate_pure]
  next => exact map_zero _

/-- A flag representative and *any* independent lift choices on the
non-relative flags give a homotopic map in the original cellular bases. -/
theorem change_to_flags {T : Set X} (ha : A.carrier = T ∪ (connectedComponent b)ᶜ)
    (hl : ∀ s h, post (down b) (l s h) = s)
    {z y : ZChain X n} (hy : relZero T (y-z))
    (w : ZChain (IdSpace b) n)
    (hw : supported (connectedComponent b)ᶜ (z - pushL (down b) n w))
    (E : Dual n C U) (f : SimpleMaps.Map U D) (hf : capMatrix false P Q w E f) :
    ∃ g : SimpleMaps.Map U D, capMatrix false P Q (liftedSum l y) E g ∧ Homotopic g f ∧
      (SimpleMaps.torsion g 0 ↔ SimpleMaps.torsion f 0) := by
  have h₁ : T ⊆ A.carrier := by rw [ha]; exact subset_union_left
  have h₂ : (connectedComponent b)ᶜ ⊆ A.carrier := by rw [ha]; exact subset_union_right
  have hd := relZero_sub (relZero_sub (relZero_of_sup (sum_projects l hl y))
    (relZero_mono h₁ hy)) (relZero_of_sup (sup_mono h₂ hw))
  rw [show y - pushL (down b) n (liftedSum l y) - (y-z) - (z - pushL (down b) n w) =
    pushL (down b) n w - pushL (down b) n (liftedSum l y) by abel] at hd
  obtain ⟨g,hg,h⟩ := replace_representative P Q h₂ w _ hd E f hf
  exact ⟨g,hg,h,chainHomotopyProof _ _ h 0⟩

theorem normalized_flags (M : Geometry.Space)
    (P : SimpleSpec.SmoothPair M (M.model.boundary M)) :
    letI := P.cw
    ∀ (z : ZChain M M.dim), fundamental (M.model.boundary M) z →
    ∀ (b : M) (R T : Subcomplex M),
    R.carrier = P.sub.carrier ∪ (connectedComponent b)ᶜ →
    ∀ (C D U : Chains (Pi1 M b)) (P₁ : Model R b C) (P₂ : Model T b D)
      (E : Dual M.dim C U) (f : SimpleMaps.Map U D) (w : ZChain (IdSpace b) M.dim),
    supported (connectedComponent b)ᶜ (z - pushL (down b) M.dim w) →
    capMatrix false P₁ P₂ w E f →
    ∃ (y : ZChain M M.dim) (l : ∀ s : S M M.dim, ¬inside R.carrier s → S (IdSpace b) M.dim)
      (g : SimpleMaps.Map U D),
      (∀ s ∈ y.support, flag P.h s) ∧
      relCycle (M.model.boundary M) y ∧ relZero (M.model.boundary M) (y-z) ∧
      (∀ s : S M M.dim, flag P.h s → ¬inside R.carrier s → y s = 1 ∨ y s = -1) ∧
      (∀ s h, post (down b) (l s h) = s) ∧
      capMatrix false P₁ P₂ (liftedSum l y) E g ∧ Homotopic g f ∧
      (SimpleMaps.torsion g 0 ↔ SimpleMaps.torsion f 0) := by
  let := P.cw
  intro z hz b R T hr C D U P₁ P₂ E f w hw hf
  obtain ⟨y,hy,hcy,hey⟩ := flag_representative M P hz.1
  rw [P.carrier] at hr
  have ha : (connectedComponent b)ᶜ ⊆ R.carrier := by rw [hr]; exact subset_union_right
  obtain ⟨l,hl⟩ := choose_lifts ha M.dim
  obtain ⟨g,hg⟩ := change_to_flags P₁ P₂ l hr hl hey w hw E f hf
  refine ⟨y,l,g,hy,hcy,hey,?_,hl,hg⟩
  intro s hs hn
  apply flag_unit P.h (face_closed M P) hz hey hy s hs
  intro hi
  apply hn
  rw [hr]
  exact fun t => Or.inl (hi t)


/-- Act by a group ring coefficient on a lifted basis simplex. -/
def translates (s : S (IdSpace b) q) : RingOf (Pi1 X b) →ₗ[ℤ] ZChain (IdSpace b) q :=
  (Finsupp.llift _ ℤ ℤ _ (fun g : Pi1 X b =>
    Finsupp.single (post (DeckChains.moving (ContinuousMap.id X) b g) s) (1 : ℤ))).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

omit [CWStructure X] in
theorem translates_single (s : S (IdSpace b) q) (g : Pi1 X b) (a : ℤ) :
    translates s (MonoidAlgebra.single g a) =
      a • Finsupp.single (post (DeckChains.moving (ContinuousMap.id X) b g) s) 1 := by
  change Finsupp.llift _ ℤ ℤ _ _ (Finsupp.single g a) = _
  simp [Finsupp.llift_apply]

theorem read_translates (s : S (IdSpace b) q) (a : RingOf (Pi1 X b)) (k : Fin (D.r q)) :
    Q.read q (translates s a) k = a * Q.read q (Finsupp.single s 1) k := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => rw [map_add,map_add,Pi.add_apply,ha,hc,add_mul]
  | single g m =>
    rw [translates_single,map_smul,Q.deck q g s _ (fun _ => rfl),Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,← smul_mul_assoc]
    simp [LocalSpec.unitG]

omit [CWStructure X] in
theorem translate_projects (s t : S (IdSpace b) q) (a : RingOf (Pi1 X b))
    (ht : t ∈ (translates s a).support) : post (down b) t = post (down b) s := by
  obtain ⟨g,_,hg⟩ := map_support
    (Finsupp.llift _ ℤ ℤ _ (fun g : Pi1 X b =>
      Finsupp.single (post (DeckChains.moving (ContinuousMap.id X) b g) s) (1 : ℤ)))
    a.coeff ht
  simp [Finsupp.llift_apply] at hg
  subst t
  apply (P202Specs.SingularChains.simplexEquiv _ _).injective
  rfl

/-- The dual block before applying the absolute cellular comparison.
The coefficient of a front is conjugated to act on the back. -/
def block (y : ZChain X n) (e : p+q=n) (j : Fin (C.r p)) : ZChain (IdSpace b) q :=
  ∑ s ∈ y.support, if h : ¬inside A.carrier s then
    y s • translates (back e (l s h)) (bar (P.read p (Finsupp.single (front e (l s h)) 1) j))
  else 0

theorem read_block (y : ZChain X n) (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    Q.read q (block P l y e j) k = entry P Q (liftedSum l y) p q e j k := by
  rw [sum_entries,block,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  split
  · rw [map_smul,Pi.smul_apply,read_translates]
  · rw [map_zero,Pi.zero_apply]

theorem cap_factors (y : ZChain X n) (E : Dual n C U) (g : SimpleMaps.Map U D)
    (hg : capMatrix false P Q (liftedSum l y) E g) (e : p+q=n) (j : Fin (C.r p)) :
    g.app q (Pi.single (E.index p q (by omega) j) 1) = Q.read q (block P l y e j) := by
  funext k
  exact (hg p q e j k).trans (read_block P Q l y e j k).symm

/-- The block is supported on the complementary-dimensional flags in the
interior dual complex, even for an arbitrary normalized relative read map. -/
theorem block_support {V : Type} {K : Structures.Complex V} (h : Triangulation K X)
    {T : Set X} (hT : faceClosed h T) (ha : T ⊆ A.carrier)
    (hl : ∀ s h, post (down b) (l s h) = s)
    (y : ZChain X n) (hy : ∀ s ∈ y.support, flag h s)
    (e : p+q=n) (j : Fin (C.r p)) (t : S (IdSpace b) q)
    (ht : t ∈ (block P l y e j).support) :
    simplex h (post (down b) t) ∧ (common h (post (down b) t)).card = p+1 ∧
      inside Tᶜ (post (down b) t) := by
  unfold block at ht
  obtain ⟨s,hs,ht⟩ := Finsupp.mem_support_finsetSum t ht
  split at ht
  next u =>
    have hback : post (down b) t = back e s := by
      refine (translate_projects _ _ _ (Finsupp.support_smul ht)).trans ?_
      exact (P202.AlexanderWhitney.post_interval (TopCat.ofHom (down b)) (l s u) p q e.le).trans
        (congrArg (back e) (hl s u))
    rw [hback]
    have hf := hy s hs
    refine ⟨simplex_interval (of_flag hf) p q e.le, FlagCap.back_rank e hf,?_⟩
    rcases FlagCap.flag_separation hT e s hf with hi | hi
    · have hfront : post (down b) (front e (l s u)) = front e s :=
        (P202.AlexanderWhitney.post_interval (TopCat.ofHom (down b)) (l s u) 0 p
          (by omega)).trans (congrArg (front e) (hl s u))
      rw [← hfront] at hi
      have hz := P.lower p (front e (l s u)) (fun x => Or.inl (ha (hi x)))
      erw [hz] at ht
      simp at ht
    · exact hi
  next => simp at ht


abbrev shift (b : X) (g : Pi1 X b) := DeckChains.moving (ContinuousMap.id X) b g

def action (b : X) (q : ℕ) :
    RingOf (Pi1 X b) →ₗ[ℤ] ZChain (IdSpace b) q →ₗ[ℤ] ZChain (IdSpace b) q :=
  (Finsupp.llift _ ℤ ℤ _ (fun g : Pi1 X b => pushL (shift b g) q)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

section Action
omit [CWStructure X]

lemma action_single (g : Pi1 X b) (a : ℤ) :
    action b q (MonoidAlgebra.single g a) = a • pushL (shift b g) q := by
  change Finsupp.llift _ ℤ ℤ _ _ (Finsupp.single g a) = _
  simp [Finsupp.llift_apply]

lemma action_simplex (s : S (IdSpace b) q) (x : RingOf (Pi1 X b)) :
    action b q x (Finsupp.single s 1) = translates s x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => rw [map_add,LinearMap.add_apply,ha,hc,map_add]
  | single g m => rw [action_single,LinearMap.smul_apply,push_single,translates_single]

end Action
lemma action_mul (a c : RingOf (Pi1 X b)) (y : ZChain (IdSpace b) q) :
    action b q (a*c) y = action b q a (action b q c y) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => simp only [add_mul,map_add,LinearMap.add_apply,hx,hz]
  | single g m =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x z hx hz => simp only [mul_add,map_add,LinearMap.add_apply,hx,hz]
    | single h r =>
      rw [MonoidAlgebra.single_mul_single,action_single,action_single,action_single,
        LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_smul, mul_smul]
      congr 2
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add x z hx hz => simp only [map_add,hx,hz]
      | single s a =>
        rw [push_single,push_single,push_single]
        congr 1
        apply (P202Specs.SingularChains.simplexEquiv _ _).injective
        exact ContinuousMap.ext fun x => DeckChains.move_mul g h (eval s x)

lemma action_one (y : ZChain (IdSpace b) q) : action b q 1 y = y := by
  rw [MonoidAlgebra.one_def,action_single,one_smul]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => rw [map_add,hx,hz]
  | single s a =>
    rw [push_single]
    congr 1
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    exact ContinuousMap.ext fun x => DeckChains.move_one (eval s x)

omit [CWStructure X] in
lemma action_boundary (x : RingOf (Pi1 X b)) (y : ZChain (IdSpace b) (q+1)) :
    integralD (IdSpace b) q (action b (q+1) x y) =
      action b q x (integralD (IdSpace b) q y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => simp only [map_add,LinearMap.add_apply,ha,hc]
  | single g m =>
    rw [action_single,action_single,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
    exact congrArg (m • ·) (congrArg (fun f => ModuleCat.Hom.hom f y)
      (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (shift b g)) q))

def pairBlock (j : Fin (C.r p)) (q : ℕ) :
    Summand ℤ (cover b) (cover b) p q →ₗ[ℤ] ZChain (IdSpace b) q :=
  TensorProduct.lift ((action b q).comp
    (bar.toAddMonoidHom.toIntLinearMap.comp ((LinearMap.proj j).comp (P.read p))))

lemma pair_pure (j : Fin (C.r p)) (x : ZChain (IdSpace b) p) (y : ZChain (IdSpace b) q) :
    pairBlock P j q (x ⊗ₜ[ℤ] y) = action b q (bar (P.read p x j)) y := rfl

lemma pair_left (j : Fin (C.r p)) (z : Summand ℤ (cover b) (cover b) (p+1) q) :
    pairBlock P j q (leftBoundary ℤ (cover b) (cover b) p q z) =
      ∑ i : Fin (C.r (p+1)), action b q (bar (C.d p (Pi.single i 1) j)) (pairBlock P i q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,Finset.sum_add_distrib]
  | tmul x y =>
    change pairBlock P j q ((chainBoundary ℤ (cover b) p x) ⊗ₜ[ℤ] y) = _
    rw [pair_pure, show P.read p (chainBoundary ℤ (cover b) p x) =
      C.d p (P.read (p+1) x) from (P.comm p x).symm]
    erw [row_apply (C.d p)]
    simp only [map_sum,LinearMap.sum_apply,DeckChains.bar_mul,pair_pure,action_mul]

lemma pair_right (j : Fin (C.r p)) (z : Summand ℤ (cover b) (cover b) p (q+1)) :
    pairBlock P j q (rightBoundary ℤ (cover b) (cover b) p q z) =
      integralD (IdSpace b) q (pairBlock P j (q+1) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => exact (action_boundary _ _).symm

def rawBlock (e : p+q=n) (j : Fin (C.r p)) :
    ZChain (IdSpace b) n →ₗ[ℤ] ZChain (IdSpace b) q :=
  (pairBlock P j q).comp ((LinearMap.proj ⟨(p,q),e⟩).comp (chainDiagonal ℤ (cover b) n))

lemma raw_single (e : p+q=n) (j : Fin (C.r p)) (s : S (IdSpace b) n) (m : ℤ) :
    rawBlock P e j (Finsupp.single s m) =
    m • translates (back e s) (bar (P.read p (Finsupp.single (front e s) 1) j)) := by
  change pairBlock P j q (chainDiagonal ℤ (cover b) n (Finsupp.single s m) ⟨(p,q),e⟩) = _
  rw [P202.CupProduct.chainDiagonal_single,map_smul,pair_pure,action_simplex]

lemma raw_lift (e : p+q=n) (j : Fin (C.r p)) (y : ZChain X n) :
    rawBlock P e j (liftedSum l y) = block P l y e j := by
  rw [liftedSum,map_sum,block]
  apply Finset.sum_congr rfl
  intro s _
  split
  · exact raw_single _ _ _ _ _
  · exact map_zero _

lemma raw_fibre (e : p+q=n) (j : Fin (C.r p)) {s t : S (IdSpace b) n}
    (h : post (down b) s = post (down b) t) :
    rawBlock P e j (Finsupp.single s 1) = rawBlock P e j (Finsupp.single t 1) := by
  obtain ⟨g,rfl⟩ := same_projection h
  rw [raw_single,raw_single,one_smul,one_smul,← action_simplex,← action_simplex]
  have hf : front e (post (shift b g) s) = post (shift b g) (front e s) :=
    (P202.AlexanderWhitney.post_interval _ _ _ _ _).symm
  have hb : back e (post (shift b g) s) = post (shift b g) (back e s) :=
    (P202.AlexanderWhitney.post_interval _ _ _ _ _).symm
  rw [hf,hb,← push_single,← push_single,deck_read,Pi.smul_apply,smul_eq_mul,DeckChains.bar_mul,
    action_mul]
  congr 1
  unfold unitG
  rw [DeckChains.bar_single]
  rw [show pushL (shift b g) q = action b q (MonoidAlgebra.single g 1) by
    rw [action_single,one_smul]]
  rw [← action_mul]
  simp only [MonoidAlgebra.single_mul_single,inv_mul_cancel,one_mul,
    ← MonoidAlgebra.one_def,action_one]

lemma raw_relative (e : p+q=n) (j : Fin (C.r p)) (w : ZChain (IdSpace b) n)
    (hw : supported A.carrier (pushL (down b) n w)) : rawBlock P e j w = 0 := by
  refine descent (A := A) (B := A) (rawBlock P e j) (fun h => raw_fibre P e j h)
    ?_ w (Or.inl hw)
  intro s hi
  have hh := or_self_iff.mp hi
  have hz := P.lower p (front e s) (fun t => Or.inl
    (hh ((SimplexCategory.toTop₀.map (intervalInclusion 0 p n (by omega))).hom t)))
  rw [raw_single]
  erw [hz]
  simp

theorem raw_boundary (e : p+q=n) (j : Fin (C.r p)) (w : ZChain (IdSpace b) (n+1))
    (hw : relCycle A.carrier (pushL (down b) (n+1) w)) :
    (∑ i : Fin (C.r (p+1)), action b q (bar (C.d p (Pi.single i 1) j))
      (rawBlock P (p := p+1) (q := q) (n := n+1) (by omega) i w)) +
    (-1 : ℤ)^p • integralD (IdSpace b) q (rawBlock P (q := q+1) (n := n+1) (by omega) j w) = 0 := by
  have h0 : pushL (down b) n (chainBoundary ℤ (cover b) n w) =
      chainBoundary ℤ (TopCat.of X) n (pushL (down b) (n+1) w) :=
    congrArg (fun f => ModuleCat.Hom.hom f w)
      (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (down b)) n).symm
  have h := raw_relative P e j (chainBoundary ℤ (cover b) n w) (by rw [h0]; exact hw)
  have he := DFunLike.congr_fun (P202.CupProduct.chainDiagonal_boundary ℤ (cover b) n) w
  have hz := (congrArg (fun z : Total ℤ (cover b) (cover b) n =>
    pairBlock P j q (z ⟨(p,q),e⟩)) he).trans h
  change pairBlock P j q (leftBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) w ⟨(p+1,q),by omega⟩) +
    (-1 : ℤ)^p • rightBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) w ⟨(p,q+1),by omega⟩)) = 0 at hz
  rw [map_add,map_smul,pair_left,pair_right] at hz
  exact hz

/-- Boundary on the singular blocks, in the precise dual basis and sign
convention of the input. -/
theorem block_boundary (l : ∀ s : S X (n+1), ¬inside A.carrier s → S (IdSpace b) (n+1))
    (hl : ∀ s h, post (down b) (l s h) = s)
    (y : ZChain X (n+1)) (hy : relCycle A.carrier y) (E : Dual (n+1) C U)
    (e : p+q=n) (j : Fin (C.r p)) :
    integralD (IdSpace b) q (block P l y (q := q+1) (by omega) j) =
      ∑ i : Fin (C.r (p+1)), action b q
        (U.d q (Pi.single (E.index p (q+1) (by omega) j) 1) (E.index (p+1) q (by omega) i))
        (block P l y (p := p+1) (q := q) (by omega) i) := by
  have hc : relCycle A.carrier (pushL (down b) (n+1) (liftedSum l y)) := by
    have H := boundary_supported _ _ (sum_projects l hl y)
    erw [(integralD X n).map_sub] at H
    change supported A.carrier (integralD X n y) at hy
    have H' := sup_sub hy H
    rw [sub_sub_cancel] at H'
    exact H'
  have H := raw_boundary P e j (liftedSum l y) hc
  simp only [raw_lift] at H
  have h' := congrArg (fun z : ZChain (IdSpace b) q => ((-1 : ℤ)^(p+1)) • z)
    (eq_neg_of_add_eq_zero_left H)
  rw [smul_neg,smul_smul,pow_succ,mul_right_comm,← pow_add,← two_mul,
    (even_two_mul p).neg_one_pow,one_mul,neg_one_smul,neg_neg,Finset.smul_sum] at h'
  refine h'.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  erw [E.diff p q (by omega),map_smul,LinearMap.smul_apply]
  rw [← pow_succ]
  have eq : (((p : ℤ)+1)%2).toNat = (p+1)%2 := by omega
  rw [eq]
  have hs : (-1 : ℤ)^(p+1) = (-1 : ℤ)^((p+1)%2) := by
    by_cases he : Even (p+1)
    · rw [he.neg_one_pow,Nat.even_iff.mp he,pow_zero]
    · have ho := Nat.not_even_iff_odd.mp he
      rw [ho.neg_one_pow,Nat.odd_iff.mp ho,pow_one]
  rw [hs]


section Grading
variable {V : Type} {K : Structures.Complex V} (h : Triangulation K X)

omit [CWStructure X] in
lemma action_support (a : RingOf (Pi1 X b)) (z : ZChain (IdSpace b) q)
    {t : S (IdSpace b) q} (ht : t ∈ (action b q a z).support) :
    ∃ s ∈ z.support, post (down b) t = post (down b) s := by
  obtain ⟨s,hs,h'⟩ := map_support (action b q a) z ht
  rw [action_simplex] at h'
  exact ⟨s,hs,translate_projects _ _ _ h'⟩

/-- Every boundary term moves to a strictly larger initial face. -/
theorem boundary_rank {T : Set X} (hT : faceClosed h T) (ha : T ⊆ A.carrier)
    (l : ∀ s : S X (n+1), ¬inside A.carrier s → S (IdSpace b) (n+1))
    (hl : ∀ s u, post (down b) (l s u) = s)
    (y : ZChain X (n+1)) (hy : ∀ s ∈ y.support, flag h s)
    (hc : relCycle A.carrier y) (E : Dual (n+1) C U)
    (e : p+q=n) (j : Fin (C.r p)) (t : S (IdSpace b) q)
    (ht : t ∈ (integralD (IdSpace b) q (block P l y (q := q+1) (by omega) j)).support) :
    (common h (post (down b) t)).card = p+2 := by
  rw [block_boundary P l hl y hc E e j] at ht
  obtain ⟨i,_,hi⟩ := Finsupp.mem_support_finsetSum t ht
  obtain ⟨s,hs,he⟩ := action_support _ _ hi
  rw [he]
  exact (block_support P l h hT ha hl y hy (p := p+1) (q := q) (by omega) i s hs).2.1

omit [CWStructure X] in
lemma boundary_face (z : ZChain (IdSpace b) (q+1)) {t : S (IdSpace b) q}
    (ht : t ∈ (integralD (IdSpace b) q z).support) :
    ∃ s ∈ z.support, common h (post (down b) s) ⊆ common h (post (down b) t) := by
  obtain ⟨s,hs,ht'⟩ := map_support _ _ ht
  rw [integralD_one] at ht'
  obtain ⟨i,_,hi⟩ := Finsupp.mem_support_finsetSum t ht'
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hi))
  subst t
  refine ⟨s,hs,?_⟩
  unfold post
  rw [P202.AlexanderWhitney.post_face]
  exact common_face _ _ _

omit [CWStructure X] in
/-- Extract the cycle in the individual graded summand at F. Faces
which delete the first node disappear in this quotient. -/
theorem local_cycle (z : ZChain (IdSpace b) (q+1))
    (hz : ∀ s ∈ z.support, (common h (post (down b) s)).card = p+1)
    (hd : ∀ t ∈ (integralD (IdSpace b) q z).support,
      (common h (post (down b) t)).card = p+2)
    (F : Finset V) (hc : F.card = p+1) :
    ∀ t ∈ (integralD (IdSpace b) q
      (z.filter (fun s => common h (post (down b) s) = F))).support,
      F ⊂ common h (post (down b) t) := by
  let w := z.filter (fun s => common h (post (down b) s) = F)
  intro t ht
  obtain ⟨s,hs,hst⟩ := boundary_face h w ht
  unfold w at hs
  rw [Finsupp.support_filter] at hs
  have he := (Finset.mem_filter.mp hs).2
  rw [he] at hst
  refine ⟨hst,fun hsub => ?_⟩
  have eq := Finset.Subset.antisymm hsub hst
  have ht0 : integralD (IdSpace b) q z t = 0 := by
    by_contra hn
    have := hd t (Finsupp.mem_support_iff.mpr hn)
    rw [eq,hc] at this
    omega
  have ht' : t ∈ (integralD (IdSpace b) q (z-w)).support := by
    rw [map_sub,Finsupp.mem_support_iff,Finsupp.sub_apply,ht0,zero_sub,neg_ne_zero]
    exact Finsupp.mem_support_iff.mp ht
  obtain ⟨u,hu,hut⟩ := boundary_face h (z-w) ht'
  have hu' := Finsupp.mem_support_iff.mp hu
  rw [Finsupp.sub_apply,show w = z.filter _ from rfl,Finsupp.filter_apply] at hu'
  split at hu'
  · exact hu' (sub_self _)
  next hne =>
    rw [sub_zero] at hu'
    rw [eq] at hut
    exact hne (Finset.eq_of_subset_of_card_le hut (by
      rw [hc,hz u (Finsupp.mem_support_iff.mpr hu')]))

end Grading
end IndexGeometry.TOP08.SmoothCapTorsion

noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy
open scoped Classical MonoidAlgebra

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
  {A B : Subcomplex X} {C D U : Chains (Pi1 X b)} {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}

/-- Only the barycentric simplices admitting lifts from this component
contribute to the absolute flag complex. -/
def FlagsAt (h : Triangulation K X) (b : X) (q : ℕ) :=
  {s : S X q // simplex h s ∧ ∃ t : S (IdSpace b) q, post (down b) t = s}

omit [CWStructure X] in
lemma flags_finite (h : Triangulation K X) (hf : K.faces.Finite) (b : X) (q : ℕ) :
    Finite (FlagsAt h b q) := by
  let : Fintype K.faces := hf.fintype
  let a (s : FlagsAt h b q) : Fin (q+1) → ↥K.faces :=
    fun i => ⟨FlagCap.nodeAt h s.val i, (FlagCap.node_data s.property.1
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).1⟩
  apply Finite.of_injective a
  intro s t e
  apply Subtype.ext
  apply FlagCap.nodes_inj s.property.1 t.property.1
  apply Finset.image_congr
  intro i _
  exact congrArg Subtype.val (congrFun e i)

omit [CWStructure X] in
lemma flags_bound (h : Triangulation K X) (hf : K.faces.Finite) (s : FlagsAt h b q) :
    q+1 ≤ hf.toFinset.card := by
  rw [← FlagCap.nodes_card s.property.1]
  apply Finset.card_le_card
  intro G hG
  exact hf.mem_toFinset.mpr (FlagCap.node_data s.property.1 hG).1

/-- A finite enumeration, with one lift per barycentric simplex. -/
structure FlagBasis (h : Triangulation K X) (b : X) where
  rank : ℤ → ℕ
  neg : ∀ i, i < 0 → rank i = 0
  bound : ∃ d : ℤ, ∀ i, d < i → rank i = 0
  enum : ∀ q : ℕ, Fin (rank q) ≃ FlagsAt h b q
  lift : ∀ q : ℕ, Fin (rank q) → S (IdSpace b) q
  projects : ∀ q i, post (down b) (lift q i) = (enum q i).val

omit [CWStructure X] in
theorem flag_basis (h : Triangulation K X) (hf : K.faces.Finite) (b : X) :
    Nonempty (FlagBasis h b) := by
  let (q : ℕ) : Finite (FlagsAt h b q) := flags_finite h hf b q
  let r (i : ℤ) := if i < 0 then 0 else Nat.card (FlagsAt h b i.toNat)
  let a (q : ℕ) : Fin (r q) ≃ FlagsAt h b q :=
    (finCongr (show r q = Nat.card (FlagsAt h b q) by simp [r])).trans
      (Finite.equivFin _).symm
  refine ⟨⟨r,fun i hi => ite_eq_left hi,⟨hf.toFinset.card,?_⟩,a,
    fun q j => (a q j).property.2.choose,fun q j => (a q j).property.2.choose_spec⟩⟩
  intro i hi
  let : IsEmpty (FlagsAt h b i.toNat) := ⟨fun s => by
    have := flags_bound h hf s
    omega⟩
  simp [r,show ¬i < 0 by omega]

namespace FlagBasis
variable (L : FlagBasis h b)

abbrev Vec (i : ℤ) := Fin (L.rank i) → RingOf (Pi1 X b)

def realize (q : ℕ) : L.Vec q →ₗ[ℤ] ZChain (IdSpace b) q :=
  ∑ i, (translates (L.lift q i)).comp (LinearMap.proj i)

omit [CWStructure X] in
lemma realize_apply (x : L.Vec q) :
    L.realize q x = ∑ i, translates (L.lift q i) (x i) := by
  simp only [realize,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

omit [CWStructure X] in
lemma realize_single (i : Fin (L.rank q)) (a : RingOf (Pi1 X b)) :
    L.realize q (Pi.single i a) = translates (L.lift q i) a := by
  rw [realize_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,map_zero]
  · simp

lemma realize_unit (i : Fin (L.rank q)) :
    L.realize q (Pi.single i 1) = Finsupp.single (L.lift q i) 1 := by
  rw [realize_single,← action_simplex,action_one]

lemma realize_smul (a : RingOf (Pi1 X b)) (x : L.Vec q) :
    L.realize q (a • x) = action b q a (L.realize q x) := by
  rw [realize_apply,realize_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,← action_simplex,← action_simplex,action_mul]

omit [CWStructure X] in
lemma orbit_injective (s : S (IdSpace b) q) :
    Function.Injective (fun g : Pi1 X b => post (shift b g) s) := by
  intro g k he
  exact (HCover.simplyTransitive (pt s).val.2
    (HCover.Spec.prepend k (pt s).val.2) rfl).unique
    (congrArg (fun t : S (IdSpace b) q => (pt t).val.2) he) rfl

omit [CWStructure X] in
lemma orbit_coeff (s : S (IdSpace b) q) (a : RingOf (Pi1 X b)) (g : Pi1 X b) :
    translates s a (post (shift b g) s) = a.coeff g := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => simp only [map_add,Finsupp.add_apply,ha,hc,MonoidAlgebra.coeff_add]
  | single k m =>
    rw [translates_single]
    by_cases he : k = g
    · subst k
      simp [shift]
    · have hn : post (shift b k) s ≠ post (shift b g) s := fun h => he (orbit_injective s h)
      simp [Finsupp.single_apply,shift] at hn ⊢
      simp [hn,he]

omit [CWStructure X] in
theorem coefficient (x : L.Vec q) (i : Fin (L.rank q)) (g : Pi1 X b) :
    L.realize q x (post (shift b g) (L.lift q i)) = (x i).coeff g := by
  rw [realize_apply,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact orbit_coeff _ _ _
  intro j _ hji
  by_contra hn
  have he := translate_projects _ _ _ (Finsupp.mem_support_iff.mpr hn)
  have h0 : post (down b) (post (shift b g) (L.lift q i)) =
      post (down b) (L.lift q i) := by
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    rfl
  rw [h0,L.projects,L.projects] at he
  exact hji ((L.enum q).injective (Subtype.ext he.symm))

omit [CWStructure X] in
theorem injective (q : ℕ) : Function.Injective (L.realize q) := by
  intro x y hxy
  funext i
  apply MonoidAlgebra.coeffEquiv.injective
  ext g
  exact (L.coefficient x i g).symm.trans ((congrArg
    (fun z : ZChain (IdSpace b) q => z (post (shift b g) (L.lift q i))) hxy).trans
      (L.coefficient y i g))

theorem express (z : ZChain (IdSpace b) q)
    (hz : ∀ s ∈ z.support, simplex h (post (down b) s)) :
    ∃ x, L.realize q x = z := by
  change z ∈ LinearMap.range (L.realize q)
  rw [basis_expansion z]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  let t : FlagsAt h b q := ⟨post (down b) s,hz s hs,s,rfl⟩
  obtain ⟨i,hi⟩ := (L.enum q).surjective t
  obtain ⟨g,hg⟩ := same_projection ((L.projects q i).trans (congrArg Subtype.val hi))
  refine ⟨Pi.single i (MonoidAlgebra.single g 1),?_⟩
  rw [L.realize_single,translates_single,one_smul,hg]

omit [CWStructure X] in
lemma row_sum {m : ℕ} (x : Fin m → RingOf (Pi1 X b)) :
    x = ∑ i, x i • Pi.single i (1 : RingOf (Pi1 X b)) := by
  ext i : 1
  simp [Finset.sum_apply,Pi.single_apply]

def byRows {m k : ℕ} (v : Fin m → Fin k → RingOf (Pi1 X b)) :
    (Fin m → RingOf (Pi1 X b)) →ₗ[RingOf (Pi1 X b)] (Fin k → RingOf (Pi1 X b)) :=
  (Matrix.of v).toLinearMapRight'

omit [CWStructure X] in
lemma byRows_unit {m k : ℕ} (v : Fin m → Fin k → RingOf (Pi1 X b)) (i : Fin m) :
    byRows v (Pi.single i 1) = v i := by
  funext j
  change LinearMap.toMatrixRight' (Matrix.of v).toLinearMapRight' i j = _
  rw [show LinearMap.toMatrixRight' (Matrix.of v).toLinearMapRight' = Matrix.of v from
    LinearEquiv.apply_symm_apply _ _]
  rfl

lemma realize_rows {m : ℕ} (v : Fin m → L.Vec q) (x : Fin m → RingOf (Pi1 X b)) :
    L.realize q (byRows v x) = ∑ i, action b q (x i) (L.realize q (v i)) := by
  conv_lhs => rw [row_sum x]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,L.realize_smul,byRows_unit]

lemma lift_boundary (q : ℕ) (i : Fin (L.rank (↑(q+1 : ℕ)))) :
    ∃ x, L.realize q x = integralD (IdSpace b) q (Finsupp.single (L.lift (q+1) i) 1) := by
  apply L.express
  intro s hs
  rw [integralD_one] at hs
  obtain ⟨j,_,hj⟩ := Finsupp.mem_support_finsetSum s hs
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hj))
  subst s
  have ht : simplex h (post (down b) (L.lift (q+1) i)) := by
    rw [L.projects]
    exact (L.enum _ i).property.1
  unfold post
  rw [P202.AlexanderWhitney.post_face]
  exact simplex_face ht j

def diff : ∀ i : ℤ, L.Vec (i+1) →ₗ[RingOf (Pi1 X b)] L.Vec i
  | .ofNat q => byRows (fun i => (L.lift_boundary q i).choose)
  | .negSucc _ => 0

lemma comm (q : ℕ) (x : L.Vec (q+1)) :
    L.realize q (L.diff q x) = integralD (IdSpace b) q (L.realize (q+1) x) := by
  change L.realize q (byRows (fun i => (L.lift_boundary q i).choose) x) = _
  rw [L.realize_rows,L.realize_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(L.lift_boundary q i).choose_spec,← action_simplex,action_boundary]

/-- The lifted barycentric chain complex with its actual finite free bases. -/
def chains : Chains (Pi1 X b) where
  r := L.rank
  bounded := by
    obtain ⟨d,hd⟩ := L.bound
    exact ⟨0,d,fun i hi => hi.elim (L.neg i) (hd i)⟩
  d := L.diff
  dd := by
    rintro (q|q) x
    · apply L.injective q
      erw [L.comm q,L.comm (q+1),integralD_squared,map_zero]
    · rfl

def readRows (Q : Model B b D) : ∀ i : ℤ, L.Vec i →ₗ[RingOf (Pi1 X b)] D.V i
  | .ofNat q => byRows (fun i => Q.read q (Finsupp.single (L.lift q i) 1))
  | .negSucc _ => 0

lemma readRows_apply (Q : Model B b D) (q : ℕ) (x : L.Vec q) :
    L.readRows Q q x = Q.read q (L.realize q x) := by
  change byRows (fun i => Q.read q (Finsupp.single (L.lift q i) 1)) x = _
  funext k
  rw [row_apply,L.realize_apply,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [byRows_unit,read_translates]

/-- Restriction of the absolute cellular comparison to the based flag complex. -/
def readMap (Q : Model B b D) : SimpleMaps.Map L.chains D where
  app := L.readRows Q
  comm := by
    rintro (q|q) x
    · change D.d q (L.readRows Q (q+1) x) = L.readRows Q q (L.diff q x)
      erw [L.readRows_apply Q (q+1),L.readRows_apply Q q,L.comm]
      exact Q.comm q _
    · funext i
      let := Q.cw
      have := Q.enum.negative (Int.negSucc q) (by omega)
      have := i.isLt
      omega

end FlagBasis

namespace FlagBasis
variable (L : FlagBasis h b) (P : Model A b C)
  (l : ∀ s : S X n, ¬inside A.carrier s → S (IdSpace b) n)
  (y : ZChain X n) (E : Dual n C U)

/-- Values of a map in the chosen flag basis, specified on the given
dual basis. This condition records all possibly nonzero entries. -/
def IsBlockMap (a : SimpleMaps.Map U L.chains) : Prop :=
  ∀ (p q : ℕ) (e : p+q=n) j,
    L.realize q (a.app q (Pi.single (E.index p q (by omega) j) 1)) = block P l y e j

lemma block_rows {T : Set X} (hT : faceClosed h T) (ha : T ⊆ A.carrier)
    (hl : ∀ s u, post (down b) (l s u) = s) (hy : ∀ s ∈ y.support, flag h s) :
    ∃ a : ∀ i : ℤ, U.V i →ₗ[RingOf (Pi1 X b)] L.Vec i,
    ∀ (p q : ℕ) (e : p+q=n) j,
      L.realize q (a q (Pi.single (E.index p q (by omega) j) 1)) = block P l y e j := by
  have aux (q : ℕ) : ∃ f : U.V q →ₗ[RingOf (Pi1 X b)] L.Vec q,
      ∀ (p : ℕ) (e : p+q=n) j,
      L.realize q (f (Pi.single (E.index p q (by omega) j) 1)) = block P l y e j := by
    by_cases hq : q ≤ n
    · obtain ⟨p,e⟩ : ∃ p, p+q=n := ⟨n-q,by omega⟩
      let σ := E.index p q (by omega)
      have hx (j : Fin (C.r p)) : ∃ x, L.realize q x = block P l y e j :=
        L.express _ (fun t ht => (block_support P l h hT ha hl y hy e j t ht).1)
      choose v hv using hx
      refine ⟨byRows (fun i => v (σ.symm i)),?_⟩
      intro p' e' j
      obtain rfl : p' = p := by omega
      change L.realize q (byRows _ (Pi.single (σ j) 1)) = _
      rw [byRows_unit,σ.symm_apply_apply,hv]
    · exact ⟨0,fun p e => by omega⟩
  choose a ha' using aux
  let m : ∀ i : ℤ, U.V i →ₗ[RingOf (Pi1 X b)] L.Vec i
    | .ofNat q => a q
    | .negSucc _ => 0
  exact ⟨m,fun p q e j => ha' q p e j⟩

theorem block_map {T : Set X} (hT : faceClosed h T) (ha : T ⊆ A.carrier)
    (hl : ∀ s u, post (down b) (l s u) = s) (hy : ∀ s ∈ y.support, flag h s)
    (hc : relCycle A.carrier y) :
    ∃ a : SimpleMaps.Map U L.chains, L.IsBlockMap P l y E a := by
  obtain ⟨a,ha'⟩ := L.block_rows P l y E hT ha hl hy
  refine ⟨⟨a,?_⟩,ha'⟩
  intro i x
  suffices (L.diff i).comp (a (i+1)) = (a i).comp (U.d i) from DFunLike.congr_fun this x
  apply (Pi.basisFun (RingOf (Pi1 X b)) _).ext
  intro j
  rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases hi : i < 0
  · funext k
    have he := L.neg i hi
    have hk := k.isLt
    omega
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q : ℤ) = i := ⟨i.toNat,by omega⟩
  have hj : q+1 ≤ n := by
    by_contra! hn
    let k := (E.index ((n : ℤ)-(q+1)) (q+1) (by omega)).symm j
    let := P.cw
    have he := P.enum.negative ((n : ℤ)-(q+1)) (by omega)
    have hk := k.isLt
    omega
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, n = p+q+1 := ⟨n-(q+1),by omega⟩
  obtain ⟨u,rfl⟩ := (E.index p (q+1) (by omega)).surjective j
  apply L.injective q
  rw [L.comm]
  erw [ha' p (q+1) (by omega) u]
  rw [block_boundary P l hl y hc E (p := p) (q := q) rfl u]
  conv_rhs => rw [row_sum (U.d q _)]
  rw [map_sum,map_sum,← Equiv.sum_comp (E.index (p+1) q (by omega))]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,L.realize_smul]
  erw [ha' (p+1) q (by omega) v]

theorem composite (Q : Model B b D) (a : SimpleMaps.Map U L.chains)
    (ha : L.IsBlockMap P l y E a) (g : SimpleMaps.Map U D)
    (hg : capMatrix false P Q (liftedSum l y) E g) :
    SimpleMaps.comp (L.readMap Q) a = g := by
  refine cap_unique P Q (liftedSum l y) E _ g ?_ hg
  intro p q e j k
  change L.readRows Q q (a.app q (Pi.single (E.index p q (by omega) j) 1)) k =
    entry P Q (liftedSum l y) p q e j k
  erw [L.readRows_apply, ha p q e j, read_block]

end FlagBasis

/-- Reduction to maps between bounded finite based free complexes.  The
intermediate basis can be chosen independently of the lifts used for the cap. -/
theorem based_factorization (M : Geometry.Space)
    (P : SimpleSpec.SmoothPair M (M.model.boundary M)) :
    letI := P.cw
    ∀ (z : ZChain M M.dim), fundamental (M.model.boundary M) z →
    ∀ (b : M) (R T : Subcomplex M),
    R.carrier = P.sub.carrier ∪ (connectedComponent b)ᶜ →
    ∀ (C D U : Chains (Pi1 M b)) (P₁ : Model R b C) (P₂ : Model T b D)
      (E : Dual M.dim C U) (f : SimpleMaps.Map U D) (w : ZChain (IdSpace b) M.dim),
    supported (connectedComponent b)ᶜ (z - pushL (down b) M.dim w) →
    capMatrix false P₁ P₂ w E f →
    ∃ (y : ZChain M M.dim) (l : ∀ s : S M M.dim, ¬inside R.carrier s → S (IdSpace b) M.dim),
      (∀ s ∈ y.support, flag P.h s) ∧
      relCycle (M.model.boundary M) y ∧ relZero (M.model.boundary M) (y-z) ∧
      (∀ s : S M M.dim, flag P.h s → ¬inside R.carrier s → y s = 1 ∨ y s = -1) ∧
      (∀ s u, post (down b) (l s u) = s) ∧
      ∀ L : FlagBasis P.h b, ∃ a : SimpleMaps.Map U L.chains,
        L.IsBlockMap P₁ l y E a ∧ Homotopic (SimpleMaps.comp (L.readMap P₂) a) f ∧
        (SimpleMaps.torsion a 0 → SimpleMaps.torsion (L.readMap P₂) 0 →
          SimpleMaps.torsion f 0) := by
  let := P.cw
  intro z hz b R T hr C D U P₁ P₂ E f w hw hf
  obtain ⟨y,l,g,hy,hc,he,hs,hl,hg,hh,ht⟩ :=
    normalized_flags M P z hz b R T hr C D U P₁ P₂ E f w hw hf
  refine ⟨y,l,hy,hc,he,hs,hl,?_⟩
  intro L
  have sub : M.model.boundary M ⊆ R.carrier := by
    rw [hr,P.carrier]
    exact Set.subset_union_left
  obtain ⟨a,ha⟩ := L.block_map P₁ l y E (face_closed M P) sub hl hy
    (FlagCap.relCycle_le sub hc)
  have eq := L.composite P₁ l y E P₂ a ha g hg
  refine ⟨a,ha,by rw [eq]; exact hh,?_⟩
  intro h₁ h₂
  apply ht.mp
  rw [← eq]
  simpa only [add_zero] using chainCompositionProof a (L.readMap P₂) 0 0 h₁ h₂

namespace FlagBasis
variable (L : FlagBasis h b)

omit [CWStructure X] in
lemma shift_down (s : S (IdSpace b) q) (g : Pi1 X b) :
    post (down b) (post (shift b g) s) = post (down b) s := by
  apply (P202Specs.SingularChains.simplexEquiv _ _).injective
  rfl

omit [CWStructure X] in
lemma face_injective {s : S X (q+1)} (hs : simplex h s) :
    Function.Injective (fun i : Fin (q+2) => P202Specs.SingularChains.face i s) := by
  intro i j he
  have eq := congrArg (FlagCap.nodes h) he
  simp only [FlagCap.nodes_face hs] at eq
  by_contra hij
  have hn : FlagCap.nodeAt h s i ∈ (FlagCap.nodes h s).erase (FlagCap.nodeAt h s j) :=
    Finset.mem_erase.mpr ⟨fun e => hij (FlagCap.nodeAt_inj hs e),
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  rw [← eq] at hn
  exact Finset.notMem_erase _ _ hn

lemma incidence (q : ℕ) (j : Fin (L.rank (q+1))) (k : Fin (L.rank q)) (g : Pi1 X b) :
    (L.diff q (Pi.single j 1) k).coeff g =
      ∑ i : Fin (q+2), if P202Specs.SingularChains.face i (L.lift (q+1) j) =
        post (shift b g) (L.lift q k) then (-1 : ℤ)^i.val else 0 := by
  rw [← L.coefficient,L.comm,L.realize_unit,integralD_one,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]

lemma incidence_face (q : ℕ) (j : Fin (L.rank (q+1))) (k : Fin (L.rank q))
    (hne : L.diff q (Pi.single j 1) k ≠ 0) :
    ∃ i : Fin (q+2), P202Specs.SingularChains.face i (L.enum (q+1) j).val =
      (L.enum q k).val := by
  by_contra hn
  apply hne
  apply MonoidAlgebra.coeffEquiv.injective
  ext g
  change (L.diff q (Pi.single j 1) k).coeff g = 0
  rw [L.incidence]
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro e
  have he := congrArg (post (down b)) e
  rw [shift_down,L.projects] at he
  unfold post at he
  rw [P202.AlexanderWhitney.post_face] at he
  exact hn ⟨i,by rw [← L.projects]; exact he⟩

end FlagBasis

namespace FlagBasis
variable (L : FlagBasis h b)

omit [CWStructure X] in
lemma projected_face (q : ℕ) (j : Fin (L.rank (q+1))) (i : Fin (q+2)) :
    post (down b) (P202Specs.SingularChains.face i (L.lift (q+1) j)) =
      P202Specs.SingularChains.face i (L.enum (q+1) j).val := by
  rw [← L.projects]
  exact P202.AlexanderWhitney.post_face _ _ _

/-- Each nonzero incidence is the orientation sign times a single deck element. -/
theorem signed_incidence (q : ℕ) (j : Fin (L.rank (q+1))) (k : Fin (L.rank q))
    (i : Fin (q+2)) (hi : P202Specs.SingularChains.face i (L.enum (q+1) j).val =
      (L.enum q k).val) :
    ∃ g : Pi1 X b,
      post (shift b g) (L.lift q k) = P202Specs.SingularChains.face i (L.lift (q+1) j) ∧
      L.diff q (Pi.single j 1) k = MonoidAlgebra.single g ((-1 : ℤ)^i.val) := by
  obtain ⟨g,hg⟩ := same_projection
    (((L.projects q k).trans hi.symm).trans (L.projected_face q j i).symm)
  refine ⟨g,hg,?_⟩
  ext r
  rw [L.incidence,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← hg]
    simp only [MonoidAlgebra.coeff_single,Finsupp.single_apply,
      (orbit_injective (L.lift q k)).eq_iff]
  intro u _ hne
  apply ite_eq_right
  intro he
  apply hne
  apply face_injective (L.enum (q+1) j).property.1
  dsimp only
  rw [hi,← L.projected_face,he,shift_down,L.projects]

end FlagBasis

namespace FlagBasis
open P202Specs.SingularChains
variable (L : FlagBasis h b)

omit [CWStructure X] in
lemma simplex_inj {s : S X q} (hs : simplex h s) : Function.Injective (eval s) := by
  obtain ⟨f,hf,hK,he⟩ := hs
  intro u v e
  apply blend_injective hf (hK 0).2
  ext w
  exact (he u w).symm.trans ((congrArg (fun x => (h.symm x).val w) e).trans (he v w))

/-- Choose an origin separately over each point in the image of the cover. -/
def origin (b : X) (x : Set.range (down b)) : IdSpace b := x.property.choose

def reference (x : IdSpace b) := origin b ⟨down b x,x,rfl⟩

omit [CWStructure X] in
lemma reference_over (x : IdSpace b) : down b (reference x) = down b x :=
  (show down b x ∈ Set.range (down b) from ⟨x,rfl⟩).choose_spec

omit [CWStructure X] in
lemma align (x : IdSpace b) : ∃! g : Pi1 X b, DeckSpec.move g x = reference x := by
  have he : x.val.1 = (reference x).val.1 := (reference_over x).symm
  obtain ⟨g,hg,hu⟩ := HCover.simplyTransitive x.val.2 (reference x).val.2
    (x.property.symm.trans (he.trans (reference x).property))
  exact ⟨g,Subtype.ext (Prod.ext he hg),fun k hk =>
    hu k (congrArg (fun y : IdSpace b => y.val.2) hk)⟩

def adjust (x : IdSpace b) := (align x).exists.choose

lemma adjust_move (x : IdSpace b) (g : Pi1 X b) :
    adjust (DeckSpec.move g x) * g = adjust x := by
  apply (align x).unique _ (align x).exists.choose_spec
  rw [DeckChains.move_mul]
  exact (align (DeckSpec.move g x)).exists.choose_spec

/-- Use the selected point of each lifted flag to normalize its basis. -/
def weight (u : ∀ q, DualCells.D q) (q : ℕ) (i : Fin (L.rank q)) :
    Transport.Weight (Pi1 X b) := (1,adjust (eval (L.lift q i) (u q)))

omit [CWStructure X] in
lemma lift_eval (q : ℕ) (i : Fin (L.rank q)) (x : DualCells.D q) :
    down b (eval (L.lift q i) x) = eval (L.enum q i).val x :=
  congrArg (fun s : S X q => eval s x) (L.projects q i)

/-- Within a graded summand, every incident pair with the same marked
point admits compatible lifts. The coefficient is integral after reweighting. -/
theorem incidence_at (u : ∀ q, DualCells.D q) (q : ℕ)
    (j : Fin (L.rank (↑(q+1 : ℕ)))) (k : Fin (L.rank q))
    (hu : eval (L.enum (q+1) j).val (u (q+1)) = eval (L.enum q k).val (u q)) :
    ∃ z : ℤ[Unit],
      Transport.unit (L.weight u (q+1) j) * L.diff q (Pi.single j 1) k =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b) z *
        Transport.unit (L.weight u q k) := by
  by_cases hn : L.diff q (Pi.single j 1) k = 0
  · exact ⟨0,by simp [hn]⟩
  obtain ⟨i,hi⟩ := L.incidence_face q j k hn
  obtain ⟨g,hg,he⟩ := L.signed_incidence q j k i hi
  have hx : u (q+1) = faceInclusion i (u q) := by
    apply simplex_inj (L.enum (q+1) j).property.1
    rw [hu,← hi]
    rfl
  have hw : DeckSpec.move g (eval (L.lift q k) (u q)) =
      eval (L.lift (q+1) j) (u (q+1)) := by
    rw [hx]
    exact congrArg (fun s : S (IdSpace b) q => eval s (u q)) hg
  refine ⟨MonoidAlgebra.single () ((-1 : ℤ)^i.val),?_⟩
  have m (a : ℤ) : MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b)
      (MonoidAlgebra.single () a) = MonoidAlgebra.single 1 a :=
    MonoidAlgebra.mapDomain_single (f := ⇑(1 : Unit →* Pi1 X b))
  rw [he,m]
  simp [Transport.unit,weight,← hw,MonoidAlgebra.single_mul_single,adjust_move]

omit [CWStructure X] in
lemma first_coords {s : S X q} (hs : simplex h s) :
    (h.symm (eval s (base q))).val = bary (common h s) := by
  obtain ⟨f,hf,_,he⟩ := hs
  rw [common_eq_first hf (fun t => funext (he t))]
  funext v
  rw [he,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [base,bary]
  intro i _ hi
  simp [base,Ne.symm hi]

theorem first_integral (q : ℕ) (j : Fin (L.rank (↑(q+1 : ℕ)))) (k : Fin (L.rank q))
    (he : common h (L.enum (q+1) j).val = common h (L.enum q k).val) :
    ∃ z : ℤ[Unit],
      Transport.unit (L.weight base (q+1) j) * L.diff q (Pi.single j 1) k =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b) z *
        Transport.unit (L.weight base q k) := by
  apply L.incidence_at
  apply h.symm.injective
  apply Subtype.ext
  rw [first_coords (L.enum _ j).property.1,first_coords (L.enum _ k).property.1,he]

def last (q : ℕ) : DualCells.D q := .single (Fin.last q)

theorem last_integral (q : ℕ) (j : Fin (L.rank (↑(q+1 : ℕ)))) (k : Fin (L.rank q))
    (he : FlagCap.lastFace h (L.enum (q+1) j).val = FlagCap.lastFace h (L.enum q k).val) :
    ∃ z : ℤ[Unit],
      Transport.unit (L.weight last (q+1) j) * L.diff q (Pi.single j 1) k =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b) z *
        Transport.unit (L.weight last q k) := by
  apply L.incidence_at
  apply h.symm.injective
  apply Subtype.ext
  unfold last
  rw [FlagCap.last_coords (L.enum _ j).property.1,FlagCap.last_coords (L.enum _ k).property.1,he]

end FlagBasis
end IndexGeometry.TOP08.SmoothCapTorsion

noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy
open scoped Classical MonoidAlgebra

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
  {A B : Subcomplex X} {C D U : Chains (Pi1 X b)} {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}

open Set P202Specs.SingularChains

namespace FlagBasis
variable (L : FlagBasis h b)

theorem incidence_order (q : ℕ) (j : Fin (L.rank (↑(q+1 : ℕ)))) (k : Fin (L.rank q))
    (hne : L.diff q (Pi.single j 1) k ≠ 0) :
    common h (L.enum (q+1) j).val ⊆ common h (L.enum q k).val ∧
    FlagCap.lastFace h (L.enum q k).val ⊆ FlagCap.lastFace h (L.enum (q+1) j).val := by
  obtain ⟨i,hi⟩ := L.incidence_face q j k hne
  rw [← hi]
  exact ⟨common_face _ _ _,FlagCap.lastFace_face h (L.enum _ j).property.1 i⟩

omit [CWStructure X] in
lemma nonzero_support (x : L.Vec q) {k : Fin (L.rank q)} (hx : x k ≠ 0) :
    ∃ t ∈ (L.realize q x).support, post (down b) t = (L.enum q k).val := by
  have hg : ∃ g, (x k).coeff g ≠ 0 := by
    by_contra! he
    exact hx (by ext g; exact he g)
  obtain ⟨g,hg⟩ := hg
  exact ⟨_,Finsupp.mem_support_iff.mpr ((L.coefficient x k g).symm ▸ hg),
    (shift_down _ _).trans (L.projects q k)⟩

theorem block_entry {T : Set X} (P : Model A b C)
    (l : ∀ s : S X n, ¬inside A.carrier s → S (IdSpace b) n)
    (y : ZChain X n) (E : Dual n C U) (a : SimpleMaps.Map U L.chains)
    (hm : L.IsBlockMap P l y E a)
    (hT : faceClosed h T) (ha : T ⊆ A.carrier)
    (hl : ∀ s u, post (down b) (l s u) = s) (hy : ∀ s ∈ y.support, flag h s)
    (e : p+q=n) (j : Fin (C.r p)) (k : Fin (L.rank q))
    (hn : a.app q (Pi.single (E.index p q (by omega) j) 1) k ≠ 0) :
    (common h (L.enum q k).val).card = p+1 ∧ inside Tᶜ (L.enum q k).val := by
  obtain ⟨t,ht,he⟩ := L.nonzero_support (q := q) (k := k) _ hn
  erw [hm p q e j] at ht
  rw [← he]
  exact (block_support P l h hT ha hl y hy e j t ht).2

end FlagBasis

namespace Cell
omit [CWStructure X]

def region (h : Triangulation K X) (F : Finset V) : Set X :=
  {x | (h.symm x).val ∈ faceSet F}

lemma closed_region (h : Triangulation K X) (F : Finset V) : IsClosed (region h F) := by
  have he : region h F = ⋂ v ∉ F, {x | (h.symm x).val v = 0} := by
    ext x
    simp only [region,mem_ofPred,mem_iInter]
    exact ⟨fun hx => hx.2.1,carrier_face _ _⟩
  rw [he]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp
      (continuous_subtype_val.comp h.symm.continuous)) continuous_const

lemma face_region (h : Triangulation K X) (F : Finset V) : faceClosed h (region h F) :=
  fun _ hx _ hy => carrier_face _ _ fun v hv => hy v (hx.2.1 v hv)

/-- Collapse all barycentric weight outside F onto its first vertex. -/
theorem retract (h : Triangulation K X) {F : Finset V} (hF : F ∈ K.faces)
    (hc : F.card = n+1) :
    ∃ (a : C(X,DualCells.D n)) (d : C(DualCells.D n,X)),
      (∀ x, d x ∈ region h F) ∧ ∀ x ∈ region h F, d (a x) = x := by
  let e : ↥F ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  let w (x : X) (i : Fin (n+1)) := (h.symm x).val (e.symm i).val
  have sw (x : X) : ∑ i, w x i = ∑ v ∈ F, (h.symm x).val v := by
    rw [← Finset.sum_attach F (h.symm x).val]
    exact Equiv.sum_comp e.symm (fun i : ↥F => (h.symm x).val i.val)
  have nonneg (x : X) (v : V) : 0 ≤ (h.symm x).val v := by
    obtain ⟨_,_,ht⟩ := mem_iUnion₂.mp (h.symm x).property
    exact ht.1 v
  have le (x : X) : ∑ i, w x i ≤ 1 := by
    obtain ⟨G,_,ht⟩ := mem_iUnion₂.mp (h.symm x).property
    rw [sw,← ht.2.2,Finset.sum_subset (Finset.subset_union_right (s₁ := F))
      (fun v _ hv => ht.2.1 v hv)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun v _ _ => nonneg x v)
  let r (x : X) (i : Fin (n+1)) := w x i + if i = 0 then 1 - ∑ j, w x j else 0
  let W := {s : Fin (n+1) → ℝ | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = 1}
  have hr (x : X) : r x ∈ W := by
    constructor
    · intro i
      exact add_nonneg (nonneg x _) (by split; exact sub_nonneg.mpr (le x); exact le_rfl)
    · simp [r,Finset.sum_add_distrib]
  have cw (i) : Continuous (fun x => w x i) :=
    (continuous_apply _).comp (continuous_subtype_val.comp h.symm.continuous)
  have cr : Continuous r := by
    apply continuous_pi
    intro i
    apply (cw i).add
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      exact continuous_const.sub (continuous_finsetSum _ (fun j _ => cw j))
    · simp only [hi,ite_false]
      exact continuous_const
  let E : DualCells.D n ≃ₜ W :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [Convexity.StdSimplex.range_toFun_comp_weights]
        ext x
        simp [W]))
  let d (x : DualCells.D n) (v : V) := if hv : v ∈ F then (E x).val (e ⟨v,hv⟩) else 0
  have hd (x : DualCells.D n) : d x ∈ faceSet F := by
    refine ⟨fun v => ?_,fun v hv => by simp [d,hv],?_⟩
    · unfold d
      split
      · exact (E x).property.1 _
      · exact le_rfl
    · rw [← Finset.sum_attach]
      have he (v : ↥F) : d x v.val = (E x).val (e v) := by simp [d]
      change ∑ v : ↥F, d x v.val = 1
      simp_rw [he]
      exact (Equiv.sum_comp e (E x).val).trans (E x).property.2
  have cd : Continuous d := by
    apply continuous_pi
    intro v
    by_cases hv : v ∈ F
    · simp only [d,dite_eq_left hv]
      exact (continuous_apply _).comp (continuous_subtype_val.comp E.continuous)
    · simp only [d,dite_eq_right hv]
      exact continuous_const
  let j : C(DualCells.D n,X) :=
    ⟨fun x => h ⟨d x,mem_iUnion₂.mpr ⟨F,hF,hd x⟩⟩,h.continuous.comp (cd.subtype_mk _)⟩
  have hj (x) : (h.symm (j x)).val = d x := by simp [j]
  refine ⟨⟨fun x => E.symm ⟨r x,hr x⟩,E.symm.continuous.comp (cr.subtype_mk _)⟩,j,
    fun x => show (h.symm (j x)).val ∈ faceSet F by rw [hj]; exact hd x,?_⟩
  intro x hx
  apply h.symm.injective
  apply Subtype.ext
  rw [hj]
  have hs := (sw x).trans hx.2.2
  funext v
  change d (E.symm ⟨r x,hr x⟩) v = _
  by_cases hv : v ∈ F
  · simp [d,hv,r,hs,w]
  · simp [d,hv,hx.2.1 v hv]

end Cell
namespace Cell
open JointTopology.Homotopy SubgroupCover

/-- A section over a closed simplex extending the given lifted characteristic
map. It is defined on the whole space by first retracting onto that face. -/
theorem lift_retract (h : Triangulation K X) {F : Finset V} (hF : F ∈ K.faces)
    (hc : F.card = n+1) (u : C(Disk n,IdSpace b))
    (hu : ∀ t, down b (u t) ∈ region h F) :
    ∃ r : C(X,IdSpace b), (∀ x, down b (r x) ∈ region h F) ∧
      (∀ x ∈ region h F, down b (r x) = x) ∧ ∀ t, r (down b (u t)) = u t := by
  obtain ⟨a,d,hd,ha⟩ := retract h hF hc
  let z : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let x := down b (u z)
  let s := (simplexEquiv (TopCat.of X) n).symm d
  have hx : Joined b x := by
    have e : x = endpoint ⊥ (u z).val.2 := (u z).property
    rw [e]
    exact ⟨(Quotient.out (u z).val.2.2).out⟩
  have hj : Joined b (pt s) := by
    have hx' := ha x (hu z)
    exact hx.trans (hx' ▸ (show Joined (d (a x)) (pt s) from
      ⟨(PathConnectedSpace.somePath (a x) (base n)).map d.continuous⟩))
  obtain ⟨v⟩ := hj
  let m := liftMap s (Path.Homotopic.Quotient.mk v)
  let l : C(DualCells.D n,IdSpace b) :=
    ⟨fun t => ⟨(d t,m t),rfl⟩, (d.continuous.prodMk m.continuous).subtype_mk _⟩
  let r := l.comp a
  have hr (x) (hx : x ∈ region h F) : (r x).val.1 = x := ha x hx
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive (r x).val.2 (u z).val.2
    ((r x).property.symm.trans ((hr x (hu z)).trans (u z).property))
  let R := (shift b g).comp r
  refine ⟨R,fun x => hd (a x),hr,?_⟩
  have : PreconnectedSpace (Disk n) := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
  have he := unique_projection (R.comp ((down b).comp u)) u z (fun t => hr _ (hu t))
    (Subtype.ext (Prod.ext (hr _ (hu z)) hg))
  exact fun t => DFunLike.congr_fun he t

variable (J : Subdivision.Tri X)

lemma characteristic_mem (c : Cell X n) (z : Disk n) :
    characteristic X n c z ∈ region J.h (J.cells n c).val := by
  have sub : openCell X n c ⊆ region J.h (J.cells n c).val := by
    rw [J.interiors]
    exact fun _ hx => hx.1
  have hh := closure_minimal sub (closed_region _ _)
  rw [P202.Topology.closureOpenCell] at hh
  exact hh ⟨z,rfl⟩

lemma region_skeleton (F : Finset J.V) (hf : F.card ≤ n) :
    region J.h F ⊆ skeletonLT X n := by
  intro x hx
  obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp
    (show x ∈ ⋃ m, ⋃ c, openCell X m c by rw [CWStructure.cover]; trivial)
  have hs : (J.cells m c).val ⊆ F := by
    rw [J.interiors] at hc
    intro v hv
    exact by_contra fun hn => (hc.2 v hv).ne' (hx.2.1 v hn)
  have hm := (Finset.card_le_card hs).trans hf
  rw [(J.cells m c).property.2] at hm
  exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨c,hc⟩⟩

lemma face_skeleton (n : ℕ) : faceClosed J.h (skeletonLT X n) := by
  intro x hx y hy
  obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp hx
  rw [J.interiors] at hc
  exact region_skeleton J _ (le_of_eq_of_le (J.cells m c).property.2 hm)
    (face_region J.h _ x hc.1 y hy)

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

lemma push_supported (f : C(Y,Z)) {T : Set Y} {W : Set Z} (hf : MapsTo f T W)
    {z : ZChain Y n} (hz : supported T z) : supported W (pushL f n z) := by
  intro t ht
  obtain ⟨s,hs,ht'⟩ := map_support _ _ ht
  rw [push_single] at ht'
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
  subst t
  exact fun x => hf (hz s hs x)

lemma push_boundary (f : C(Y,Z)) (z : ZChain Y (n+1)) :
    integralD Z n (pushL f (n+1) z) = pushL f n (integralD Y n z) :=
  congrArg (fun F => ModuleCat.Hom.hom F z)
    (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom f) n)

lemma read_lower (P : Model A b C) (z : ZChain (IdSpace b) n)
    (hz : supported (down b ⁻¹' skeletonLT X n) z) : P.read n z = 0 := by
  rw [basis_expansion z,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,P.lower n s (fun t => Or.inr (hz s hs t)),smul_zero]

lemma read_relZero (P : Model A b C) {F : Finset J.V} (hf : F.card = n+1)
    (r : C(X,IdSpace b)) (hr : ∀ x, down b (r x) ∈ region J.h F)
    (he : ∀ x ∈ region J.h F, down b (r x) = x)
    {z : ZChain X n} (hz : relZero (region J.h F ∩ skeletonLT X n) z) :
    P.read n (pushL r n z) = 0 := by
  obtain ⟨y,hy⟩ := hz
  change ZChain X (n+1) at y
  have h₁ := read_lower P _ (push_supported r (W := down b ⁻¹' skeletonLT X n)
    (fun x hx => show down b (r x) ∈ skeletonLT X n by rw [he x hx.1]; exact hx.2) hy)
  have h₂ := read_lower P (pushL r (n+1) y) (push_supported r (T := univ)
    (fun x _ => region_skeleton J F hf.le (hr x)) (fun _ _ _ => trivial))
  change P.read n (pushL r n (z - integralD X n y)) = 0 at h₁
  rw [map_sub,map_sub,← push_boundary] at h₁
  have hu : P.read n (integralD _ n (pushL r (n+1) y)) = 0 :=
    (P.comm n _).symm.trans (by rw [h₂,map_zero])
  rwa [hu,sub_zero] at h₁

open P202.SmallChainHomology P202.SingularSubdivision P202Specs.SingularSubdivision
open P202Specs.SmallChainHomology

omit [CWStructure X] in
lemma face_flags {F : Finset V} (hf : F.card = n+1)
    {T : Set X} (ha : faceClosed h T) {z : ZChain X n}
    (hc : relCycle T z) (hz : supported (region h F) z) :
    ∃ y : ZChain X n, relCycle T y ∧ relZero T (y-z) ∧ supported (region h F) y ∧
      ∀ s ∈ y.support, flag h s ∧ FlagCap.lastFace h s = F := by
  let U := stars h
  obtain ⟨m,hm⟩ := eventualSmall_of_generators ℤ (TopCat.of X) U n
    (P202.Topology.smallChainEventualSubdivision ℤ (TopCat.of X) V U.sets U.isOpen U.covers n) z
  let x := iterateSubdivision ℤ (TopCat.of X) n m z
  have hs : small h x := by
    intro s hs
    obtain ⟨v,hv⟩ := hm s hs
    exact ⟨v,(mem_common h s v).mpr fun t => hv (mem_range_self t)⟩
  obtain ⟨hx,hxz⟩ := subdivide_rel m hc
  have hy := project_supported h (face_region h F) hs (iter_supported m hz).1
  refine ⟨projectFlags h n x,project_relCycle h ha hs hx,?_,hy,?_⟩
  · rw [show projectFlags h n x - z = x-z-(x-projectFlags h n x) by abel]
    exact relZero_sub hxz (project_relZero h ha hs hx)
  intro s hs'
  obtain ⟨t,ht,hr⟩ := map_support (projectFlags h n) x hs'
  have ht' := project_simplex (hs t ht) hr
  have sub : FlagCap.lastFace h s ⊆ F := by
    intro v hv
    by_contra hn
    have e := (hy s hs' (.single (Fin.last n))).2.1 v hn
    rw [FlagCap.last_coords ht'] at e
    exact (bary_pos hv).ne' e
  have hfl := FlagCap.flag_of_rank ht' ((Finset.card_le_card sub).trans hf.le)
  refine ⟨hfl,Finset.eq_of_subset_of_card_le sub ?_⟩
  obtain ⟨a,hm',hK,he⟩ := hfl
  rw [hf,FlagCap.lastFace_eq h hm' (fun t => funext (he t)),(hK _).2]
  exact le_rfl

lemma push_cycle (f : C(Y,Z)) {T : Set Y} {W : Set Z} (hf : MapsTo f T W)
    {z : ZChain Y n} (hz : relCycle T z) : relCycle W (pushL f n z) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported W (integralD Z n _)
    rw [push_boundary]
    exact push_supported f hf (z := integralD Y n z) hz

omit [CWStructure X] in
lemma push_comp (f : C(Y,X)) (r : C(X,Z)) (u : C(Y,Z)) (he : ∀ t, r (f t) = u t)
    (z : ZChain Y n) : pushL r n (pushL f n z) = pushL u n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single s a =>
    rw [push_single,push_single,push_single]
    congr 1
    apply (simplexEquiv _ _).injective
    exact ContinuousMap.ext fun t => he (eval s t)

/-- Each cellular basis vector admits a representative by lifted flags
ending in its face and with boundary over the lower skeleton. -/
theorem basis_cycle (P : Model A b C) (n : ℕ) (i : Fin (C.r n)) :
    letI := P.cw
    let F := (J.cells n (P.enum.index n i).val).val
    ∃ v : ZChain (IdSpace b) n, P.read n v = Pi.single i 1 ∧
      relCycle (down b ⁻¹' skeletonLT X n) v ∧
      ∃ r : C(X,IdSpace b), ∀ t ∈ v.support, flag J.h (post (down b) t) ∧
        FlagCap.lastFace J.h (post (down b) t) = F ∧
          r (down b (eval t (FlagBasis.last n))) = eval t (FlagBasis.last n) := by
  let _ := P.cw
  let j := P.enum.index n i
  let F := (J.cells n j.val).val
  have hf : F.card = n+1 := (J.cells n j.val).property.2
  let f := characteristic X n j.val
  let u := (P.lifts n j).val
  have hu (t) : down b (u t) = f t := (P.lifts n j).property t
  obtain ⟨r,hr,he,he'⟩ := lift_retract J.h (J.cells n j.val).property.1 hf u
    (fun t => by rw [hu]; exact characteristic_mem J j.val t)
  obtain ⟨c,hc,hd⟩ := P.degree n i
  let T := region J.h F ∩ skeletonLT X n
  have ha : faceClosed J.h T := fun x hx y hy =>
    ⟨face_region J.h F x hx.1 y hy,face_skeleton J n x hx.2 y hy⟩
  have hT : MapsTo f {x : Disk n | ‖x.val‖ = 1} T := by
    intro t ht
    let s : Sphere n := ⟨t.val,by rw [Metric.mem_sphere,dist_zero_right]; exact ht⟩
    exact ⟨characteristic_mem J j.val t,CWStructure.boundary_lands n j.val (mem_univ s)⟩
  obtain ⟨y,hy,hz,hs,hy'⟩ := face_flags hf ha (push_cycle f hT (z := c) hc.1)
    (push_supported f (T := univ) (fun t _ => characteristic_mem J j.val t)
      (fun _ _ _ => trivial))
  refine ⟨pushL r n y,?_,push_cycle r (fun x hx => show down b (r x) ∈ skeletonLT X n by
    rw [he x hx.1]; exact hx.2) hy,r,?_⟩
  · have hz' := read_relZero J P hf r hr he hz
    rw [map_sub,map_sub,push_comp f r u (fun t => by rw [← hu]; exact he' t)] at hz'
    exact (sub_eq_zero.mp hz').trans hd
  intro t ht
  obtain ⟨s,hs',ht'⟩ := map_support (pushL r n) y ht
  rw [push_single] at ht'
  have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
  subst t
  have hp : post (down b) (post r s) = s := by
    apply (simplexEquiv _ _).injective
    exact ContinuousMap.ext fun t => he _ (hs s hs' t)
  rw [hp]
  refine ⟨(hy' s hs').1,(hy' s hs').2,?_⟩
  exact congrArg r (he _ (hs s hs' (FlagBasis.last n)))

theorem read_preimage (L : FlagBasis J.h b) (P : Model A b C) (n : ℕ) (i : Fin (C.r n)) :
    letI := P.cw
    ∃ x : L.Vec n, L.readRows P n x = Pi.single i 1 ∧
      relCycle (down b ⁻¹' skeletonLT X n) (L.realize n x) ∧
      (∀ k, x k ≠ 0 → FlagCap.lastFace J.h (L.enum n k).val =
        (J.cells n (P.enum.index n i).val).val) ∧
      ∃ r : C(X,IdSpace b), ∀ t ∈ (L.realize n x).support,
        r (down b (eval t (FlagBasis.last n))) = eval t (FlagBasis.last n) := by
  obtain ⟨v,hv,hc,r,hs⟩ := basis_cycle J P n i
  obtain ⟨x,hx⟩ := L.express v (fun t ht => of_flag (hs t ht).1)
  refine ⟨x,by rw [L.readRows_apply,hx,hv],hx.symm ▸ hc,?_,r,by rw [hx]; exact fun t ht => (hs t ht).2.2⟩
  intro k hk
  obtain ⟨t,ht,he⟩ := L.nonzero_support x hk
  rw [hx] at ht
  rw [← he]
  exact (hs t ht).2.1

end Cell
end IndexGeometry.TOP08.SmoothCapTorsion

noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy
open scoped Classical MonoidAlgebra

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
  {A B : Subcomplex X} {C D U : Chains (Pi1 X b)} {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}

open Set P202Specs.SingularChains
namespace Cell
variable (J : Subdivision.Tri X) (L : FlagBasis J.h b) (P : Model A b C)

def sectionRows : ∀ i : ℤ, C.V i →ₗ[RingOf (Pi1 X b)] L.Vec i
  | .ofNat n => FlagBasis.byRows (fun i => (read_preimage J L P n i).choose)
  | .negSucc _ => 0

lemma section_unit (n : ℕ) (i : Fin (C.r n)) :
    sectionRows J L P n (Pi.single i 1) = (read_preimage J L P n i).choose :=
  FlagBasis.byRows_unit (fun i => (read_preimage J L P n i).choose) i

theorem section_read (n : ℤ) (x : C.V n) :
    L.readRows P n (sectionRows J L P n x) = x := by
  cases n with
  | negSucc q =>
    funext i
    let := P.cw
    have := P.enum.negative (Int.negSucc q) (by omega)
    have := i.isLt
    omega
  | ofNat n =>
    change L.readRows P n (sectionRows J L P n x) = x
    rw [FlagBasis.row_sum x,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,section_unit,(read_preimage J L P n i).choose_spec.1]

lemma section_last (n : ℕ) (i : Fin (C.r n)) (k : Fin (L.rank n))
    (hk : sectionRows J L P n (Pi.single i 1) k ≠ 0) :
    letI := P.cw
    FlagCap.lastFace J.h (L.enum n k).val = (J.cells n (P.enum.index n i).val).val := by
  rw [section_unit] at hk
  exact (read_preimage J L P n i).choose_spec.2.2.1 k hk

def Low (n m : ℕ) (x : L.Vec n) : Prop :=
  ∀ k, x k ≠ 0 → (FlagCap.lastFace J.h (L.enum n k).val).card ≤ m

lemma low_rows {r : ℕ} (f : (Fin r → RingOf (Pi1 X b)) →ₗ[RingOf (Pi1 X b)] L.Vec n)
    (m : ℕ) (hf : ∀ i, Low J L n m (f (Pi.single i 1))) (x) : Low J L n m (f x) := by
  intro k hk
  by_contra hn
  apply hk
  rw [row_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [show f (Pi.single i 1) k = 0 from by_contra fun hi => hn (hf i k hi),mul_zero]

lemma section_low (n : ℕ) (x : C.V n) : Low J L n (n+1) (sectionRows J L P n x) := by
  apply low_rows J L _ _ _ x
  intro i k hk
  rw [section_last J L P n i k hk]
  exact (J.cells n _).property.2.le

lemma section_boundary (n : ℕ) (x : C.V (n+1)) :
    Low J L n (n+1) (L.diff n (sectionRows J L P (n+1) x)) := by
  refine low_rows J L ((L.diff n).comp (sectionRows J L P (n+1))) (n+1) ?_ x
  intro i k hk
  obtain ⟨t,ht,he⟩ := L.nonzero_support (q := n) _ hk
  change t ∈ (L.realize n (L.diff n (sectionRows J L P (n+1) (Pi.single i 1)))).support at ht
  erw [L.comm,section_unit J L P (n+1) i] at ht
  have hc := (read_preimage J L P (n+1) i).choose_spec.2.1
  change supported _ (integralD _ n _) at hc
  have hm : eval (L.enum n k).val (.single (Fin.last n)) ∈ skeletonLT X (n+1) := by
    rw [← he]
    exact hc t ht _
  obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hm
  obtain ⟨c,hc'⟩ := mem_iUnion.mp hx
  rw [J.interiors] at hc'
  have sub : FlagCap.lastFace J.h (L.enum n k).val ⊆ (J.cells m c).val := by
    intro v hv
    by_contra hn
    have hzero := hc'.1.2.1 v hn
    rw [FlagCap.last_coords (L.enum n k).property.1] at hzero
    exact (bary_pos hv).ne' hzero
  exact (Finset.card_le_card sub).trans ((J.cells m c).property.2.le.trans hm)

/-- Relative top cycles in the skeletal quotients. -/
def TopCycle : ∀ n : ℕ, L.Vec n → Prop
  | 0, x => Low J L 0 1 x
  | n+1, x => Low J L (n+1) (n+2) x ∧ Low J L n (n+1) (L.diff n x)

lemma section_top (n : ℕ) (x : C.V n) : TopCycle J L n (sectionRows J L P n x) := by
  cases n with
  | zero => exact section_low J L P 0 x
  | succ n => exact ⟨section_low J L P (n+1) x,section_boundary J L P n x⟩

def Faithful : Prop :=
  ∀ n : ℕ, Set.InjOn (L.readRows P n) {x | TopCycle J L n x}

def sectionMap (hi : Faithful J L P) : SimpleMaps.Map C L.chains where
  app := sectionRows J L P
  comm := by
    rintro (n|n) x
    · apply hi n
      · have h := section_boundary J L P n x
        cases n with
        | zero => exact h
        | succ n =>
          refine ⟨h,?_⟩
          intro k hk
          exact False.elim (hk (congrFun (L.chains.dd n _) k))
      · exact section_top J L P n _
      · have h := (L.readMap P).comm n (sectionRows J L P (n+1) x)
        change C.d n (L.readRows P (n+1) _) = L.readRows P n _ at h
        rw [section_read] at h
        exact h.symm.trans (section_read J L P n _).symm
    · funext i
      have := L.neg (Int.negSucc n) (by omega)
      have : i.val < L.rank (Int.negSucc n) := i.isLt
      omega

theorem read_simple (hi : Faithful J L P)
    (ht : SimpleMaps.torsion (sectionMap J L P hi) 0) :
    SimpleMaps.torsion (L.readMap P) 0 := by
  let s := sectionMap J L P hi
  let r := L.readMap P
  obtain ⟨g,hl,hr⟩ := (torsionExistsIff s).mp ⟨0,ht⟩
  have hg := chainInverseProof s g hl hr ht
  obtain ⟨k,hk⟩ := hr
  have he (i : ℤ) (x : C.V i) : r.app i (s.app i x) = x := section_read J L P i x
  have H : Homotopic g r := by
    refine ⟨fun i => (r.app (i+1)).comp (k i),?_⟩
    intro i x
    have e := congrArg (r.app (i+1)) (hk i x)
    simp only [identity,SimpleMaps.comp,LinearMap.id_apply,LinearMap.comp_apply,
      map_add,he,← r.comm] at e
    exact e
  exact (chainHomotopyProof g r H 0).mp hg

end Cell
end IndexGeometry.TOP08.SmoothCapTorsion
noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion.Cell
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy FlagCap
open scoped Classical MonoidAlgebra
open Set P202Specs.SingularChains
variable {X : Type} [TopologicalSpace X] {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
set_option backward.isDefEq.respectTransparency false

abbrev Test (X : Type) [TopologicalSpace X] (n : ℕ) := Co (trivialSystem X ℤ) n

lemma rank_le {s : S X n} (hs : simplex h s) : n+1 ≤ (lastFace h s).card := by
  by_contra! hlt
  exact (not_le.mpr hlt) (flag_card (flag_of_rank hs hlt.le)).ge

lemma prefix_test {s : S X (n+1)} (hs : simplex h s) :
    ∃ a : Test X (n+1), δ (trivialSystem X ℤ) a = 0 ∧
      ∀ t : S X (n+1), simplex h t → lastFace h t = lastFace h s →
        a t = if t = s then (1 : ℤ) else 0 := by
  let j := Fin.last (n+1)
  let c : Test X n := fun t => if t = face j s then (-1 : ℤ)^j.val else 0
  refine ⟨δ (trivialSystem X ℤ) c,δ_squared (trivialSystem X ℤ) c,?_⟩
  intro t ht he
  have eq (i : Fin (n+2)) (hi : face i t = face j s) : t = s ∧ i = j := by
    have hm : nodeAt h t j ∉ nodes h (face i t) := by
      rw [hi,nodes_face hs]
      exact fun h => (Finset.mem_erase.mp h).1 he
    rw [nodes_face ht] at hm
    have hij : nodeAt h t i = nodeAt h t j := by
      by_contra hn
      exact hm (Finset.mem_erase.mpr ⟨Ne.symm hn,node_mem _ _ _⟩)
    exact marked_unique ht hs (hij.trans he) hi
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • (c (face i t) : ℤ)) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · by_cases e : t = s
    · subst t
      simp [c,← mul_pow]
    simp [c,e,show face j t ≠ face j s from fun h => e (eq j h).1]
  intro i _ hn
  simp [c,show face i t ≠ face j s from fun h => hn (eq i h).2]

lemma focus_at {u : S X (n+1)} (hu : flag h u) (a : Test X (n+1))
    (ha : δ (trivialSystem X ℤ) a = 0) :
    ∃ d : Test X n, (∀ t, lastFace h u ∉ nodes h t → d t = 0) ∧
      ∀ t : S X (n+1), simplex h t → lastFace h t = lastFace h u →
        t ≠ u → a t = δ (trivialSystem X ℤ) d t := by
  let F := lastFace h u
  have hsu := of_flag hu
  have hc := flag_card hu
  obtain ⟨f,hf,hk,hblend⟩ := hu
  have he : F = f (Fin.last _) := lastFace_eq h hf (fun t => funext (hblend t))
  let B (k : ℕ) := (Finset.univ.filter (fun i : Fin (n+2) => i.val < k)).image f
  let E (k : ℕ) := if hk : 0 < k ∧ k ≤ n+2 then f ⟨k-1,by omega⟩ else ∅
  have step (k : ℕ) (hle : k ≤ n+2) :
      Reduced h F a (fun T => B k ⊆ T ∧ F ∈ T) := by
    induction k with
    | zero =>
      refine ⟨0,fun _ _ => rfl,?_⟩
      intro t ht hsub hn
      have heq := Finset.eq_of_subset_of_card_le hsub
        (show F.card ≤ (lastFace h t).card from hc.le.trans (rank_le ht))
      exact (hn ⟨by simp [B],heq ▸ last_node h t⟩).elim
    | succ k ih =>
      let i : Fin (n+2) := ⟨k,hle⟩
      have hE : E k = ∅ ∨ E k ∈ B k := by
        by_cases hz : k = 0
        · left; simp [E,hz]
        right
        rw [show E k = f ⟨k-1,by omega⟩ by simp [E,show 0 < k ∧ k ≤ n+2 by omega]]
        exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp; omega⟩,rfl⟩
      have hsub : E k ⊆ f i := by
        unfold E
        split
        · exact hf.monotone (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
        exact Finset.empty_subset _
      have hcard : (E k).card = k := by
        unfold E
        split
        · rw [(hk _).2]; simp; omega
        simp; omega
      have hci : (f i).card = k+1 := (hk i).2
      obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp (show ¬ f i ⊆ E k from fun h => by
        have := Finset.card_le_card h; omega)
      have hi : insert v (E k) = f i := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hv hsub) (by rw [Finset.card_insert_of_notMem hv',hcard,hci])
      have hb : B (k+1) = insert (insert v (E k)) (B k) := by
        rw [hi]
        unfold B
        rw [show (Finset.univ.filter (fun j : Fin (n+2) => j.val < k+1)) =
          insert i (Finset.univ.filter (fun j => j.val < k)) by
            ext j; simp [i,Fin.ext_iff]; omega,Finset.image_insert]
      rw [hb]
      refine advance (fun t _ => congrFun ha t) hE ?_ hv' ?_ (ih (by omega))
      · intro G hG
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hG
        have := (Finset.mem_filter.mp hj).2
        unfold E
        rw [dite_eq_left (by omega)]
        exact hf.monotone (Fin.le_def.mpr (by simp; omega))
      rw [hi,he]
      exact hf.monotone (Fin.le_last _)
  obtain ⟨d,hd,hr⟩ := step (n+2) le_rfl
  refine ⟨d,hd,?_⟩
  intro t ht het hne
  apply sub_eq_zero.mp
  apply hr t ht het.subset
  intro hn
  have hb : B (n+2) = nodes h u := by
    rw [nodes_eq h hf (fun t => funext (hblend t))]
    simp [B]
  exact hne (nodes_inj hsu ht (Finset.eq_of_subset_of_card_le
    (hb ▸ hn.1) (by rw [nodes_card hsu,nodes_card ht]))).symm

variable [CWStructure X] {b : X}
open FlagBasis

abbrev projS (s : S (IdSpace b) n) := post (down b) s
abbrev tip (s : S (IdSpace b) n) := eval s (last n)

omit [CWStructure X] in
lemma tips_eq {s : S (IdSpace b) (n+1)} (hs : simplex h (projS s)) (i : Fin (n+2))
    (he : lastFace h (projS (face i s)) = lastFace h (projS s)) :
    tip (face i s) = tip s := by
  have ht : simplex h (projS (face i s)) := by
    unfold projS post
    rw [P202.AlexanderWhitney.post_face]
    exact simplex_face hs i
  have e : eval (projS (face i s)) (last n) = eval (projS s) (last (n+1)) := by
    apply h.symm.injective
    apply Subtype.ext
    rw [last,last,last_coords ht,last_coords hs,he]
  exact congrArg (eval s) (simplex_inj hs
    (show eval (projS s) (faceInclusion i (last n)) = eval (projS s) (last (n+1)) from e))

lemma tip_inj {s t : S (IdSpace b) n} (e : projS s = projS t) (et : tip s = tip t) :
    s = t :=
  (simplexEquiv _ _).injective (unique_projection (eval s) (eval t) (last n)
    (fun x => congrArg (fun u : S X n => eval u x) e) et)

def sheet (p : IdSpace b) (d : Test X n) : Test (IdSpace b) n :=
  fun t => if tip t = p then (d (projS t) : ℤ) else 0

omit [CWStructure X] in
lemma sheet_delta {F : Finset V} (p : IdSpace b) (d : Test X n)
    (hd : ∀ t, F ∉ nodes h t → d t = 0)
    {s : S (IdSpace b) (n+1)} (hs : simplex h (projS s))
    (hc : (lastFace h (projS s)).card ≤ F.card) :
    δ (trivialSystem _ ℤ) (sheet p d) s =
      if tip s = p ∧ lastFace h (projS s) = F then
        (δ (trivialSystem X ℤ) d (projS s) : ℤ) else 0 := by
  have term (i : Fin (n+2)) :
      sheet p d (face i s) = if tip s = p ∧ lastFace h (projS s) = F then
        (d (face i (projS s)) : ℤ) else 0 := by
    have e : projS (face i s) = face i (projS s) := P202.AlexanderWhitney.post_face _ _ _
    unfold sheet
    rw [← e]
    by_cases hm : F ∈ nodes h (projS (face i s))
    · have ht := simplex_face hs i
      rw [← e] at ht
      have hl := lastFace_face h hs i
      rw [← e] at hl
      have sub := (node_data ht hm).2.2
      have eq := (Finset.eq_of_subset_of_card_le (sub.trans hl) hc).symm
      have eq' : lastFace h (projS (face i s)) = lastFace h (projS s) :=
        Finset.Subset.antisymm hl (eq ▸ sub)
      simp [tips_eq hs i eq',eq]
    simp [hd _ hm]
  by_cases he : tip s = p ∧ lastFace h (projS s) = F
  · rw [ite_eq_left he]
    apply Finset.sum_congr rfl
    intro i _
    rw [term,ite_eq_left he]
    rfl
  rw [ite_eq_right he]
  apply Finset.sum_eq_zero
  intro i _
  rw [term,ite_eq_right he]
  exact smul_zero _

omit [CWStructure X] in
lemma delta_pair (d : Test X n) (z : ZChain X (n+1)) :
    value d (integralD X n z) = value (δ (trivialSystem X ℤ) d) z := by
  rw [basis_expansion z,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul,map_zsmul,map_zsmul]
  exact congrArg (z s • ·) ((value_delta d s).trans (value_one _ s).symm)

omit [CWStructure X] in
lemma value_pair (d : Test X n) (z : ZChain X n) (s u : S X n) (m : ℤ)
    (hd : ∀ t ∈ z.support, @Eq ℤ (d t) ((if t = s then 1 else 0) -
      m * (if t = u then 1 else 0))) :
    value d z = z s - m * z u := by
  suffices ∀ y : ZChain X n, y.support ⊆ z.support → value d y = y s - m * y u from
    this z (Finset.Subset.refl _)
  intro y hy
  have e := basis_expansion y
  conv => lhs; rw [e,map_sum]
  have H (w : S X n) : y w = ∑ t ∈ y.support, y t * (if t = w then 1 else 0) := by
    simp [Finsupp.mem_support_iff]
  rw [H s,H u,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [map_zsmul,show value d (Finsupp.single t 1) = (d t : ℤ) from value_one d t,
    hd _ (hy ht),zsmul_eq_mul,Int.cast_id]
  ring

def Over (h : Triangulation K X) (m : ℕ) (z : ZChain (IdSpace b) n) : Prop :=
  ∀ t ∈ z.support, simplex h (projS t) ∧ (lastFace h (projS t)).card ≤ m

lemma delta_ratio {s u : S (IdSpace b) (n+1)}
    (hs : flag h (projS s)) (hu : flag h (projS u))
    (hf : lastFace h (projS s) = lastFace h (projS u)) (he : tip s = tip u) :
    ∃ m : ℤ, ∀ z : ZChain (IdSpace b) (n+1), Over h (n+2) z →
      Over h (n+1) (integralD _ n z) → z s = m * z u := by
  obtain ⟨a,ha,ha'⟩ := prefix_test (of_flag hs)
  obtain ⟨d,hd,hd'⟩ := focus_at hu a ha
  let m : ℤ := @Sub.sub ℤ _ (a (projS u))  (δ (trivialSystem X ℤ) d (projS u) : ℤ)
  refine ⟨m,fun z hz hb => ?_⟩
  have hv : value (sheet (tip u) d) (integralD _ n z) = 0 := by
    rw [basis_expansion (integralD _ n z),map_sum]
    apply Finset.sum_eq_zero
    intro t ht
    have hn : lastFace h (projS u) ∉ nodes h (projS t) := by
      intro hh
      have := (Finset.card_le_card (node_data (hb t ht).1 hh).2.2).trans (hb t ht).2
      rw [flag_card hu] at this
      omega
    erw [map_zsmul,show value (sheet (tip u) d) (Finsupp.single t 1) = (sheet (tip u) d t : ℤ)
      from value_one (sheet (tip u) d) t]
    simp [sheet,hd _ hn]
  rw [delta_pair] at hv
  apply sub_eq_zero.mp
  refine Eq.trans (value_pair _ z s u m ?_).symm hv
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := hz t ht
  rw [sheet_delta _ d hd ht₁ (ht₂.trans (flag_card hu).ge)]
  split
  · next H =>
      have ea := ha' _ ht₁ (H.2.trans hf.symm)
      have eq : projS t = projS s ↔ t = s :=
        ⟨fun e => tip_inj e (H.1.trans he.symm),congrArg projS⟩
      rw [eq] at ea
      by_cases et : t = u
      · subst t
        unfold m
        rw [ea,ite_eq_left rfl,mul_one]
        exact (sub_sub_cancel (if u = s then (1 : ℤ) else 0) (δ (trivialSystem X ℤ) d (projS u))).symm
      rw [← hd' _ ht₁ H.2 (fun e => et (tip_inj e H.1)),ea,ite_eq_right et,mul_zero,sub_zero]
  · next H =>
      have hts : t ≠ s := by rintro rfl; exact H ⟨he,hf⟩
      have htu : t ≠ u := by rintro rfl; exact H ⟨rfl,rfl⟩
      simp [hts,htu]

def Layer (h : Triangulation K X) : ∀ n : ℕ, ZChain (IdSpace b) n → Prop
  | 0, z => Over h 1 z
  | n+1, z => Over h (n+2) z ∧ Over h (n+1) (integralD _ n z)

omit [CWStructure X] in
lemma Layer.full {z : ZChain (IdSpace b) n} (hz : Layer h n z) {s} (hs : s ∈ z.support) :
    flag h (projS s) := by
  have ho : Over h (n+1) z := by cases n with
    | zero => exact hz
    | succ n => exact hz.1
  exact flag_of_rank (ho s hs).1 (ho s hs).2

omit [CWStructure X] in
lemma tip_face {s t : S (IdSpace b) n} (hs : flag h (projS s)) (ht : flag h (projS t)) :
    down b (tip s) = down b (tip t) ↔ lastFace h (projS s) = lastFace h (projS t) := by
  change eval (projS s) (last n) = eval (projS t) (last n) ↔ _
  rw [← h.symm.injective.eq_iff,← Subtype.val_injective.eq_iff,last,
    last_coords (of_flag hs),last_coords (of_flag ht)]
  refine ⟨fun he => ?_,congrArg bary⟩
  ext v
  constructor
  · intro hv
    by_contra hn
    have H := bary_pos hv
    rw [he] at H
    simp [bary,hn] at H
  intro hv
  by_contra hn
  have H := bary_pos hv
  rw [← he] at H
  simp [bary,hn] at H

lemma ratio {s u : S (IdSpace b) n} (hs : flag h (projS s)) (hu : flag h (projS u))
    (he : tip s = tip u) :
    ∃ m : ℤ, ∀ z : ZChain (IdSpace b) n, Layer h n z → z s = m * z u := by
  have hf := (tip_face hs hu).mp (congrArg (down b) he)
  cases n with
  | succ n =>
    obtain ⟨m,hm⟩ := delta_ratio hs hu hf he
    exact ⟨m,fun z hz => hm z hz.1 hz.2⟩
  | zero =>
    have one (t : S X 0) (ht : flag h t) : nodes h t = {lastFace h t} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (last_node h t))
        (by rw [nodes_card (of_flag ht),Finset.card_singleton])).symm
    have eq := tip_inj (nodes_inj (of_flag hs) (of_flag hu)
      (by rw [one _ hs,one _ hu,hf])) he
    exact ⟨1,fun z _ => by rw [eq,one_mul]⟩

lemma proportional {z y : ZChain (IdSpace b) n} (hz : Layer h n z) (hy : Layer h n y)
    (p : IdSpace b) (hp : ∀ t ∈ y.support, tip t = p) (s : S (IdSpace b) n)
    (hs : s ∈ y.support) :
    y s • z.filter (fun t => tip t = p) = z s • y := by
  ext t
  rw [Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.filter_apply,smul_eq_mul,smul_eq_mul]
  split
  · next ht =>
      by_cases h : t ∈ z.support ∨ t ∈ y.support
      · obtain ⟨m,hm⟩ := ratio (h.elim hz.full hy.full) (hy.full hs) (ht.trans (hp s hs).symm)
        rw [hm z hz,hm y hy]
        ring
      simp only [Finsupp.mem_support_iff] at h
      push Not at h
      rw [h.1,h.2,mul_zero,mul_zero]
  · next ht =>
      rw [Finsupp.notMem_support_iff.mp (fun hm => ht (hp t hm)),mul_zero,mul_zero]

end IndexGeometry.TOP08.SmoothCapTorsion.Cell
noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion.Cell
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy FlagCap
open scoped Classical MonoidAlgebra
open Set P202Specs.SingularChains
variable {X : Type} [TopologicalSpace X] {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
set_option backward.isDefEq.respectTransparency false
variable [CWStructure X] {b : X} {A : Subcomplex X} {C : SimpleMaps.Chains (Pi1 X b)}
variable (J : Subdivision.Tri X) (L : FlagBasis J.h b) (P : Model A b C)
open FlagBasis

lemma realization_support {x : L.Vec n} {t : S (IdSpace b) n}
    (ht : t ∈ (L.realize n x).support) :
    ∃ k, x k ≠ 0 ∧ projS t = (L.enum n k).val := by
  rw [L.realize_apply] at ht
  obtain ⟨k,_,hk⟩ := Finsupp.mem_support_finsetSum t ht
  refine ⟨k,fun e => ?_,(translate_projects _ _ _ hk).trans (L.projects n k)⟩
  rw [e,map_zero] at hk
  simp at hk

lemma low_over {m : ℕ} {x : L.Vec n} (hx : Low J L n m x) :
    Over J.h m (L.realize n x) := by
  intro t ht
  obtain ⟨k,hk,he⟩ := realization_support J L ht
  rw [he]
  exact ⟨(L.enum n k).property.1,hx k hk⟩

lemma layer_of_top {x : L.Vec n} (hx : TopCycle J L n x) :
    Layer J.h n (L.realize n x) := by
  cases n with
  | zero => exact low_over J L hx
  | succ n =>
    refine ⟨low_over J L hx.1,?_⟩
    rw [← L.comm]
    exact low_over J L hx.2

lemma face_index (ha : A.carrier = (connectedComponent b)ᶜ)
    {t : S (IdSpace b) n} (ht : flag J.h (projS t)) :
    letI := P.cw
    ∃ i, (J.cells n (P.enum.index n i).val).val = lastFace J.h (projS t) := by
  let _ := P.cw
  let F := lastFace J.h (projS t)
  have hs := of_flag ht
  have hn := (node_data hs (last_node _ _)).2.1
  obtain ⟨c,hc⟩ := (J.cells n).surjective ⟨F,lastFace_mem hs,flag_card ht⟩
  have e : (J.cells n c).val = F := congrArg Subtype.val hc
  have ho : down b (tip t) ∈ openCell X n c := by
    rw [J.interiors]
    have he : (J.h.symm (down b (tip t))).val = bary F := last_coords hs
    exact ⟨by rw [he,e]; exact bary_mem hn,fun v hv => by rw [he]; exact bary_pos (e ▸ hv)⟩
  have hr : c ∉ A.cells n := by
    intro hm
    have hm' : down b (tip t) ∈ A.carrier := mem_iUnion₂.mpr ⟨n,⟨c,hm⟩,ho⟩
    rw [ha] at hm'
    apply hm'
    have hj : Joined b (down b (tip t)) := by
      have he : down b (tip t) = SubgroupCover.endpoint ⊥ (tip t).val.2 := (tip t).property
      rw [he]
      exact ⟨(Quotient.out (tip t).val.2.2).out⟩
    let := JointTopology.CWTopology.localPaths X
    rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff]
    exact hj
  obtain ⟨i,hi⟩ := (P.enum.index n).surjective ⟨c,hr⟩
  exact ⟨i,by rw [hi]; exact e⟩

lemma section_tip (n : ℕ) (i : Fin (C.r n)) :
    letI := P.cw
    let y := L.realize n (sectionRows J L P n (Pi.single i 1))
    ∃ p : IdSpace b, (∀ u ∈ y.support, tip u = p) ∧
      (∀ t : S (IdSpace b) n, flag J.h (projS t) →
        (J.cells n (P.enum.index n i).val).val = lastFace J.h (projS t) →
          down b p = down b (tip t)) := by
  let _ := P.cw
  let x := sectionRows J L P n (Pi.single i 1)
  let y := L.realize n x
  have hn : y ≠ 0 := by
    intro hz
    have he := section_read J L P n (Pi.single i 1)
    rw [L.readRows_apply,show L.realize n x = 0 from hz,map_zero] at he
    simpa using (congrFun he i).symm
  obtain ⟨s,hs⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hy := layer_of_top J L (section_top J L P n (Pi.single i 1))
  have hall (t) (ht : t ∈ y.support) :
      lastFace J.h (projS t) = (J.cells n (P.enum.index n i).val).val := by
    obtain ⟨k,hk,he⟩ := realization_support J L ht
    rw [he]
    exact section_last J L P n i k hk
  refine ⟨tip s,?_,fun t ht he => (tip_face (hy.full hs) ht).mpr ((hall s hs).trans he)⟩
  obtain ⟨r,hr⟩ := (read_preimage J L P n i).choose_spec.2.2.2
  rw [← section_unit J L P n i] at hr
  intro t ht
  have e := (tip_face (hy.full ht) (hy.full hs)).mpr ((hall t ht).trans (hall s hs).symm)
  exact (hr t ht).symm.trans ((congrArg r e).trans (hr s hs))

lemma row_at (ha : A.carrier = (connectedComponent b)ᶜ)
    {t : S (IdSpace b) n} (ht : flag J.h (projS t)) :
    ∃ x : C.V n, x ≠ 0 ∧
      ∀ u ∈ (L.realize n (sectionRows J L P n x)).support, tip u = tip t := by
  let _ := P.cw
  obtain ⟨i,hi⟩ := face_index J P ha ht
  obtain ⟨p,hp,he⟩ := section_tip J L P n i
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive p.val.2 (tip t).val.2
    (p.property.symm.trans ((he t ht hi).trans (tip t).property))
  have hm : DeckSpec.move g p = tip t := Subtype.ext (Prod.ext (he t ht hi) hg)
  refine ⟨LocalSpec.unitG b g • Pi.single i 1,?_,?_⟩
  · intro hz
    have eq := congrArg (fun v : C.V n => (v i).coeff g) hz
    simp [LocalSpec.unitG,MonoidAlgebra.coeff_single] at eq
  rw [map_smul,L.realize_smul,LocalSpec.unitG,action_single,one_smul]
  intro u hu
  obtain ⟨s,hs,hu'⟩ := map_support _ _ hu
  rw [push_single] at hu'
  have e := Finset.mem_singleton.mp (Finsupp.support_single_subset hu')
  subst u
  exact (congrArg (DeckSpec.move g) (hp s hs)).trans hm

def restore (n : ℕ) : ZChain (IdSpace b) n →ₗ[ℤ] ZChain (IdSpace b) n :=
  (L.realize n).comp (((sectionRows J L P n).toAddMonoidHom.toIntLinearMap).comp (P.read n))

lemma restore_row (n : ℕ) (x : C.V n) :
    restore J L P n (L.realize n (sectionRows J L P n x)) =
      L.realize n (sectionRows J L P n x) := by
  change L.realize n (sectionRows J L P n (P.read n _)) = _
  rw [← L.readRows_apply,section_read]

lemma restore_part (ha : A.carrier = (connectedComponent b)ᶜ)
    (z : ZChain (IdSpace b) n) (hz : Layer J.h n z) (t) (ht : t ∈ z.support) :
    restore J L P n (z.filter (fun s => tip s = tip t)) = z.filter (fun s => tip s = tip t) := by
  obtain ⟨x,hx,hp⟩ := row_at J L P ha (hz.full ht)
  let y := L.realize n (sectionRows J L P n x)
  have hn : y ≠ 0 := by
    intro he
    have h := section_read J L P n x
    rw [L.readRows_apply,show L.realize n (sectionRows J L P n x) = 0 from he,map_zero] at h
    exact hx h.symm
  obtain ⟨s,hs⟩ := Finsupp.support_nonempty_iff.mpr hn
  have e := proportional hz (layer_of_top J L (section_top J L P n x)) (tip t) hp s hs
  have eq := congrArg (restore J L P n) e
  rw [map_smul,map_smul,restore_row,← e] at eq
  ext u
  have hu := congrArg (fun c : ZChain (IdSpace b) n => c u) eq
  simp only [Finsupp.smul_apply,smul_eq_mul] at hu
  exact mul_left_cancel₀ (Finsupp.mem_support_iff.mp hs) hu

theorem restore_layer (ha : A.carrier = (connectedComponent b)ᶜ)
    (z : ZChain (IdSpace b) n) (hz : Layer J.h n z) : restore J L P n z = z := by
  have he : z = ∑ p ∈ z.support.image tip, z.filter (fun t => tip t = p) := by
    ext t
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.filter_apply,Finset.sum_ite_eq,Finset.mem_image]
    split
    · rfl
    · next hn => exact Finsupp.notMem_support_iff.mp fun ht => hn ⟨t,ht,rfl⟩
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  exact restore_part J L P ha z hz t ht

theorem faithful (ha : A.carrier = (connectedComponent b)ᶜ) : Faithful J L P := by
  intro n x hx y hy e
  apply L.injective n
  rw [← restore_layer J L P ha _ (layer_of_top J L hx),
    ← restore_layer J L P ha _ (layer_of_top J L hy)]
  change L.realize n (sectionRows J L P n (P.read n (L.realize n x))) =
    L.realize n (sectionRows J L P n (P.read n (L.realize n y)))
  rw [← L.readRows_apply,← L.readRows_apply,e]

def anchor (n : ℕ) (i : Fin (C.r n)) : IdSpace b :=
  let _ := P.cw
  (section_tip J L P n i).choose

def cellWeight (n : ℕ) (i : Fin (C.r n)) : Transport.Weight (Pi1 X b) :=
  (1,adjust (anchor J L P n i))

lemma section_integral (n : ℕ) (i : Fin (C.r n)) (k : Fin (L.rank n)) :
    ∃ z : ℤ[Unit],
      Transport.unit (cellWeight J L P n i) * sectionRows J L P n (Pi.single i 1) k =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b) z *
        Transport.unit (L.weight last n k) := by
  let _ := P.cw
  let a := sectionRows J L P n (Pi.single i 1)
  let p := anchor J L P n i
  let q := tip (L.lift n k)
  let g := (adjust p)⁻¹ * adjust q
  have e : a k = MonoidAlgebra.single g ((a k).coeff g) := by
    ext r
    rw [MonoidAlgebra.coeff_single,Finsupp.single_apply]
    split
    · next h => rw [h]
    by_contra hn
    have ht := Finsupp.mem_support_iff.mpr ((L.coefficient a k r).symm ▸ hn :
      L.realize n a (post (shift b r) (L.lift n k)) ≠ 0)
    have hm : DeckSpec.move r q = p := (section_tip J L P n i).choose_spec.1 _ ht
    have he : adjust p * r = adjust q := hm ▸ adjust_move q r
    have : g = r := by unfold g; rw [← he,inv_mul_cancel_left]
    contradiction
  refine ⟨MonoidAlgebra.single () ((a k).coeff g),?_⟩
  have m (v : ℤ) : MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* Pi1 X b)
      (MonoidAlgebra.single () v) = MonoidAlgebra.single 1 v :=
    MonoidAlgebra.mapDomain_single (f := ⇑(1 : Unit →* Pi1 X b))
  rw [m]
  change MonoidAlgebra.single (adjust p) (1 : ℤ) * a k =
    _ * MonoidAlgebra.single (adjust q) (1 : ℤ)
  conv => lhs; rw [e]
  simp [MonoidAlgebra.single_mul_single,g]

theorem section_degree (n : ℕ) (i : Fin (C.r n)) {s : S (IdSpace b) n}
    (hs : flag J.h (projS s)) (hp : tip s = anchor J L P n i) :
    let y := L.realize n (sectionRows J L P n (Pi.single i 1))
    y s = 1 ∨ y s = -1 := by
  let _ := P.cw
  let y := L.realize n (sectionRows J L P n (Pi.single i 1))
  have hy := layer_of_top J L (section_top J L P n (Pi.single i 1))
  have div (t) (ht : t ∈ y.support) : ∃ m : ℤ, y t = y s * m := by
    have he : tip t = anchor J L P n i := (section_tip J L P n i).choose_spec.1 t ht
    obtain ⟨m,hm⟩ := ratio (hy.full ht) hs (he.trans hp.symm)
    exact ⟨m,(hm y hy).trans (mul_comm _ _)⟩
  have he : P.read n y = Pi.single i 1 := by
    unfold y
    rw [← L.readRows_apply,section_read]
  have hd : y s ∣ (P.read n y i).coeff 1 := by
    have hsum : P.read n y i = ∑ t ∈ y.support, y t • P.read n (Finsupp.single t 1) i := by
      conv => lhs; rw [basis_expansion y,map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul,Pi.smul_apply]
    rw [hsum,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    apply Finset.dvd_sum
    intro t ht
    rw [MonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_left (div t ht) _
  rw [he,Pi.single_eq_same,MonoidAlgebra.one_def,MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hd
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)


/-- Relative cycles of prefixes on a chosen lift have exactly the cellular
coordinate dictated by the coefficient at a single full flag. -/
theorem read_layer (i : Fin (C.r n)) {z : ZChain (IdSpace b) n}
    (hz : Layer J.h n z) (hp : ∀ t ∈ z.support, tip t = anchor J L P n i)
    {s : S (IdSpace b) n} (hs : flag J.h (projS s)) (he : tip s = anchor J L P n i) :
    P.read n z = z s • (Pi.single i 1 : C.V n) ∨
      P.read n z = -(z s • (Pi.single i 1 : C.V n)) := by
  let _ := P.cw
  let y := L.realize n (sectionRows J L P n (Pi.single i 1))
  have hy := layer_of_top J L (section_top J L P n (Pi.single i 1))
  have hd : y s = 1 ∨ y s = -1 := section_degree J L P n i hs he
  have hn : s ∈ y.support := Finsupp.mem_support_iff.mpr (by omega)
  have eq := proportional hz hy (anchor J L P n i) (section_tip J L P n i).choose_spec.1 s hn
  have hf : z.filter (fun t => tip t = anchor J L P n i) = z := by
    ext t
    rw [Finsupp.filter_apply]
    split
    · rfl
    · next h => exact (Finsupp.notMem_support_iff.mp (fun ht => h (hp t ht))).symm
  rw [hf] at eq
  have hr := congrArg (P.read n) eq
  rw [map_smul,map_smul,← L.readRows_apply,section_read] at hr
  rcases hd with hd|hd
  · left
    rw [show L.realize n (sectionRows J L P n (Pi.single i 1)) s = 1 from hd,one_smul] at hr
    exact hr
  right
  rw [show L.realize n (sectionRows J L P n (Pi.single i 1)) s = -1 from hd,neg_one_smul] at hr
  rw [← hr,neg_neg]

/-- At an omitted face the lower axiom kills the entire lifted prefix. -/
theorem read_omitted {z : ZChain (IdSpace b) n} (hz : Layer J.h n z)
    (ha : faceClosed J.h A.carrier) (hp : ∀ t ∈ z.support, down b (tip t) ∈ A.carrier) :
    P.read n z = 0 := by
  rw [basis_expansion z,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have hs := of_flag (hz.full ht)
  have h (x) : down b (eval t x) ∈ A.carrier := by
    apply ha _ (hp t ht)
    intro v hv
    change (J.h.symm (eval (projS t) (last n))).val v = 0 at hv
    rw [last,last_coords hs] at hv
    exact coords_zero hs (fun h => (bary_pos h).ne' hv) x
  rw [map_smul,P.lower n t (fun x => Or.inl (h x)),smul_zero]

end IndexGeometry.TOP08.SmoothCapTorsion.Cell
noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion.Cell
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy FlagCap
open scoped Classical MonoidAlgebra
open Set P202Specs.SingularChains
variable {X : Type} [TopologicalSpace X] {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
set_option backward.isDefEq.respectTransparency false

variable {F : Finset V} {Z : Type} [AddCommGroup Z]
local notation "I" => trivialSystem X Z

lemma last_remaining {s : S X (n+1)} (hs : simplex h s) (he : lastFace h s = F)
    {i : Fin (n+2)} (hi : nodeAt h s i = F) {j : Fin (n+2)} (hj : j ≠ i) :
    lastFace h (face j s) = F := by
  have hm : F ∈ nodes h (face j s) := by
    rw [nodes_face hs,← hi]
    exact Finset.mem_erase.mpr ⟨(nodeAt_inj hs).ne (Ne.symm hj),node_mem _ _ _⟩
  exact Finset.Subset.antisymm ((lastFace_face h hs j).trans he.subset)
    (node_data (simplex_face hs j) hm).2.2

/-- Coning over the terminal face extends a local cocycle to a global
coboundary. Only its values inside that face are prescribed. -/
lemma cone_extend (hF : F ∈ K.faces) (a : Co I (n+1))
    (ha : ∀ t, simplex h t → lastFace h t = F → δ I a t = 0) :
    ∃ b : Co I n, ∀ s : S X (n+1), simplex h s → lastFace h s ⊆ F →
      δ I b s = a s := by
  obtain ⟨c,hc⟩ := match_rows h F a
  let b : Co I n := fun t => if F ∈ nodes h t then 0 else c t
  have top (s : S X (n+1)) (hs : simplex h s) (he : lastFace h s = F) :
      δ I b s = a s := by
    let i := Fin.last (n+1)
    have hi : nodeAt h s i = F := he
    rw [row_only b s i]
    · rw [← hc s hs i hi]
      have hn : F ∉ nodes h (face i s) := by rw [nodes_face hs,hi]; simp
      simp [row,b,hn]
    intro j hj
    have hm := last_node h (face j s)
    rw [last_remaining hs he hi hj] at hm
    simp [b,hm]
  refine ⟨b,?_⟩
  intro s hs hsub
  by_cases he : lastFace h s = F
  · exact top _ hs he
  have hn : F ∉ nodes h s := fun hm =>
    he (Finset.Subset.antisymm hsub (node_data hs hm).2.2)
  obtain ⟨t,ht,i,hi,hs'⟩ := join_node hs hn hF
    ((node_data hs (last_node _ _)).2.1.mono hsub)
    (fun G hG => Or.inl ((node_data hs hG).2.2.trans hsub))
  have htF : lastFace h t = F := by
    have hm := node_data ht (node_mem h t i)
    rw [hi] at hm
    refine Finset.Subset.antisymm ?_ hm.2.2
    have he' := last_node h t
    rw [← insert_face_nodes ht i,hi,hs'] at he'
    rcases Finset.mem_insert.mp he' with e|h'
    · exact e.subset
    exact (node_data hs h').2.2.trans hsub
  rw [← hs']
  apply sub_eq_zero.mp
  apply row_injective (δ I b - a) t i
  rw [← row_only]
  · rw [delta_sub,δ_squared,Pi.sub_apply,ha _ ht htF]
    simp
  intro j hj
  exact sub_eq_zero.mpr (top _ (simplex_face ht j) (last_remaining ht htF hi hj))

lemma reduce_local (a : Co I (n+1)) (ha : δ I a = 0)
    (hb : ∀ s, simplex h s → lastFace h s ⊂ F → a s = 0)
    (hc : n+2 < F.card) :
    ∃ d : Co I n, (∀ t, F ∉ nodes h t → d t = 0) ∧
      ∀ s, simplex h s → lastFace h s ⊆ F → a s = δ I d s := by
  let done (T : Finset (Finset V)) := Reduced h F a (fun U => T ⊆ U ∧ F ∈ U)
  let rec loop (E : Finset V) (he : E ⊆ F) (T : Finset (Finset V))
      (hT : T.card = E.card) (ht : ∀ G ∈ T, G ⊆ E) (hm : E = ∅ ∨ E ∈ T)
      (hd : done T) : ∃ U, U.card = F.card ∧ done U := by
    by_cases eq : E = F
    · exact ⟨T,by rw [hT,eq],hd⟩
    obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp
      (show ¬ F ⊆ E from fun h => eq (Finset.Subset.antisymm he h))
    let W := insert v E
    have hw : W ⊆ F := Finset.insert_subset hv he
    have hn : W ∉ T := fun h => hv' (ht _ h (Finset.mem_insert_self _ _))
    refine loop W hw (insert W T) ?_ ?_ (.inr (Finset.mem_insert_self _ _))
      (advance (fun t _ => congrFun ha t) hm ht hv' hw hd)
    · rw [Finset.card_insert_of_notMem hn,hT,Finset.card_insert_of_notMem hv']
    intro G hG
    rcases Finset.mem_insert.mp hG with e|hG
    · exact e.subset
    exact (ht _ hG).trans (Finset.subset_insert _ _)
  termination_by F.card - E.card
  decreasing_by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he,eq⟩)
    rw [Finset.card_insert_of_notMem hv']
    omega
  have base : done ∅ := by
    refine ⟨0,fun _ _ => rfl,?_⟩
    intro s hs hsub hn
    have hlt := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun e => hn ⟨Finset.empty_subset _,e ▸ last_node h s⟩⟩
    simp [hb s hs hlt,δ]
  obtain ⟨U,hu,d,hd,he⟩ := loop ∅ (Finset.empty_subset _) ∅ rfl (by simp) (.inl rfl) base
  refine ⟨d,hd,fun s hs hsub => sub_eq_zero.mp (he s hs hsub ?_)⟩
  intro hn
  have := Finset.card_le_card hn.1
  rw [hu,nodes_card hs] at this
  omega

lemma local_primitive (hF : F ∈ K.faces) (a : Co I (n+1))
    (ha : ∀ t, simplex h t → lastFace h t = F → δ I a t = 0)
    (hb : ∀ t, simplex h t → lastFace h t ⊂ F → a t = 0)
    (hc : n+2 < F.card) :
    ∃ d : Co I n, (∀ t, F ∉ nodes h t → d t = 0) ∧
      ∀ t, simplex h t → lastFace h t ⊆ F → a t = δ I d t := by
  obtain ⟨b,he⟩ := cone_extend hF a ha
  obtain ⟨d,hd,hb'⟩ := reduce_local (δ I b) (δ_squared I b)
    (fun t ht hlt => (he _ ht hlt.1).trans (hb t ht hlt)) hc
  exact ⟨d,hd,fun t ht hsub => (he _ ht hsub).symm.trans (hb' _ ht hsub)⟩

lemma local_zero (hF : F ∈ K.faces) (a : Co I 0)
    (ha : ∀ t, simplex h t → lastFace h t = F → δ I a t = 0)
    (hb : ∀ t, simplex h t → lastFace h t ⊂ F → a t = 0)
    (hc : 1 < F.card) (s : S X 0) (hs : simplex h s) (he : lastFace h s = F) :
    a s = 0 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hn : {v} ∉ nodes h s := by
    have h1 := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (last_node h s))
      (by rw [nodes_card hs,Finset.card_singleton])
    rw [← h1,he,Finset.mem_singleton]
    intro e
    rw [← e,Finset.card_singleton] at hc
    omega
  have sub : ({v} : Finset V) ⊆ F := Finset.singleton_subset_iff.mpr hv
  obtain ⟨t,ht,i,hi,hs'⟩ := join_node hs hn (K.down hF sub) (Finset.singleton_nonempty v)
    (fun G hG => Or.inr (by
      have h1 := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (last_node h s))
        (by rw [nodes_card hs,Finset.card_singleton])
      rw [← h1,he,Finset.mem_singleton] at hG
      exact hG.symm ▸ sub))
  have htF : lastFace h t = F := by
    refine Finset.Subset.antisymm ?_ (he ▸ (hs' ▸ lastFace_face h ht i))
    have hm := last_node h t
    rw [← insert_face_nodes ht i,hi,hs'] at hm
    rcases Finset.mem_insert.mp hm with hm|hm
    · rw [hm]; exact sub
    exact (node_data hs hm).2.2.trans he.subset
  rw [← hs']
  apply row_injective a t i
  rw [← row_only]
  · exact ha _ ht htF
  intro j hj
  have hm : ({v} : Finset V) ∈ nodes h (face j t) := by
    rw [nodes_face ht,← hi]
    exact Finset.mem_erase.mpr ⟨(nodeAt_inj ht).ne (Ne.symm hj),node_mem _ _ _⟩
  have h1 := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm)
    (by rw [nodes_card (simplex_face ht j),Finset.card_singleton])
  have hu := last_node h (face j t)
  rw [← h1,Finset.mem_singleton] at hu
  apply hb _ (simplex_face ht j)
  rw [hu]
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by
    rw [← e,Finset.card_singleton] at hc; omega⟩

def faceChains (h : Triangulation K X) (P : Finset V → Prop) (n : ℕ) :
    Submodule ℤ (ZChain X n) :=
  Finsupp.supported ℤ ℤ {s | simplex h s ∧ P (lastFace h s)}

lemma mem_faceChains {P : Finset V → Prop} {z : ZChain X n} :
    z ∈ faceChains h P n ↔ ∀ s ∈ z.support, simplex h s ∧ P (lastFace h s) := by
  rw [faceChains,Finsupp.mem_supported]
  rfl

lemma gen_face {P : Finset V → Prop} {s : S X n} (hs : simplex h s)
    (hP : P (lastFace h s)) : generator s ∈ faceChains h P n := by
  apply mem_faceChains.mpr
  intro t ht
  have e := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  exact e.symm ▸ ⟨hs,hP⟩

def faceCycle (h : Triangulation K X) (F : Finset V) : ∀ n : ℕ, ZChain X n → Prop
  | 0, z => z ∈ faceChains h (· ⊆ F) 0
  | k+1, z => z ∈ faceChains h (· ⊆ F) (k+1) ∧
      integralD X k z ∈ faceChains h (· ⊂ F) k

lemma face_vanish (hF : F ∈ K.faces) (a : Co I n)
    (ha : ∀ t, simplex h t → lastFace h t = F → δ I a t = 0)
    (hb : ∀ t, simplex h t → lastFace h t ⊂ F → a t = 0)
    (hc : n+1 < F.card) (z : ZChain X n) (hz : faceCycle h F n z) : value a z = 0 := by
  cases n with
  | zero =>
    rw [basis_expansion z,map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨ht,he⟩ := mem_faceChains.mp (show z ∈ faceChains h (· ⊆ F) 0 from hz) s hs
    have e : a s = 0 := by
      rcases he.eq_or_ssubset with e|e
      · exact local_zero hF a ha hb hc s ht e
      exact hb s ht e
    rw [map_zsmul,show value a (Finsupp.single s 1) = a s from value_one a s,e,smul_zero]
  | succ k =>
    obtain ⟨d,hd,he⟩ := local_primitive hF a ha hb hc
    have eq : value a z = value d (integralD X k z) := by
      rw [basis_expansion z,map_sum,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨ht,hsub⟩ := mem_faceChains.mp hz.1 s hs
      rw [map_zsmul,map_zsmul,map_zsmul]
      exact congrArg (z s • ·) (((value_one a s).trans (he s ht hsub)).trans (value_delta d s).symm)
    rw [eq,basis_expansion (integralD X k z),map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨ht,hsub⟩ := mem_faceChains.mp hz.2 s hs
    have hn : F ∉ nodes h s := fun hm => hsub.2 (node_data ht hm).2.2
    rw [map_zsmul,show value d (Finsupp.single s 1) = d s from value_one d s,hd _ hn,smul_zero]

/-- The integral relative complex of flags in F is exact below its
dimension. The universal cochain takes values in the quotient by
proper faces and boundaries of flags in F. -/
theorem fill_face (hF : F ∈ K.faces) (hc : n+1 < F.card) (z : ZChain X n)
    (hz : faceCycle h F n z) :
    ∃ w ∈ faceChains h (· ⊆ F) (n+1), z - integralD X n w ∈ faceChains h (· ⊂ F) n := by
  let A := faceChains h (· ⊂ F) n
  let B := faceChains h (· ⊆ F) (n+1)
  let R := A ⊔ B.map (integralD X n)
  let L := trivialSystem X (ZChain X n ⧸ R)
  let a : Co L n := fun t => R.mkQ (generator t)
  have he : value a = R.mkQ := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact value_one a s
  have ha (t : S X (n+1)) (ht : simplex h t) (het : lastFace h t = F) :
      δ L a t = 0 := by
    change δ (trivialSystem X (ZChain X n ⧸ R)) a t = 0
    rw [← value_delta,he]
    apply (Submodule.Quotient.mk_eq_zero R).mpr
    exact (show B.map (integralD X n) ≤ R from le_sup_right)
      ⟨generator t,gen_face ht het.subset,rfl⟩
  have hb (t : S X n) (ht : simplex h t) (het : lastFace h t ⊂ F) : a t = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr ((show A ≤ R from le_sup_left) (gen_face ht het))
  have hzero := face_vanish hF a ha hb hc z hz
  rw [he] at hzero
  obtain ⟨x,hx,_,⟨w,hw,rfl⟩,hxw⟩ := Submodule.mem_sup.mp
    ((Submodule.Quotient.mk_eq_zero R).mp hzero)
  exact ⟨w,hw,by rw [← hxw,add_sub_cancel_right]; exact hx⟩

end IndexGeometry.TOP08.SmoothCapTorsion.Cell
noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion.Cell
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy FlagCap
open scoped Classical MonoidAlgebra
open Set P202Specs.SingularChains
variable {X : Type} [TopologicalSpace X] {p q n : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}
set_option backward.isDefEq.respectTransparency false
variable {b : X} {F : Finset V} {m : ℕ}

lemma face_of_boundary {z : ZChain (IdSpace b) (n+1)} {t}
    (ht : t ∈ (integralD _ n z).support) :
    ∃ s ∈ z.support, ∃ i, face i s = t := by
  obtain ⟨s,hs,ht'⟩ := map_support _ _ ht
  rw [integralD_one] at ht'
  obtain ⟨i,_,hi⟩ := Finsupp.mem_support_finsetSum t ht'
  exact ⟨s,hs,i,(Finset.mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.support_smul hi))).symm⟩

lemma proj_face {s : S (IdSpace b) (n+1)} (hs : simplex h (projS s)) (i : Fin (n+2)) :
    simplex h (projS (face i s)) ∧ lastFace h (projS (face i s)) ⊆ lastFace h (projS s) := by
  have e : projS (face i s) = face i (projS s) := P202.AlexanderWhitney.post_face _ _ _
  rw [e]
  exact ⟨simplex_face hs i,lastFace_face h hs i⟩

def graded (h : Triangulation K X) (m : ℕ) : ∀ n : ℕ, ZChain (IdSpace b) n → Prop
  | 0, z => Over h (m+1) z
  | n+1, z => Over h (m+1) z ∧ Over h m (integralD _ n z)

lemma graded.over {z : ZChain (IdSpace b) n} (hz : graded h m n z) : Over h (m+1) z := by
  cases n with
  | zero => exact hz
  | succ n => exact hz.1

lemma graded.slice {z : ZChain (IdSpace b) n} (hz : graded h m n z) (p : IdSpace b) :
    graded h m n (z.filter (fun t => tip t = p)) := by
  have ho : Over h (m+1) (z.filter (fun t => tip t = p)) :=
    fun t ht => hz.over t (Finset.mem_filter.mp ht).1
  cases n with
  | zero => exact ho
  | succ n =>
    refine ⟨ho,?_⟩
    intro t ht
    obtain ⟨s,hs,i,rfl⟩ := face_of_boundary ht
    obtain ⟨h₁,h₂⟩ := ho s hs
    obtain ⟨h₃,h₄⟩ := proj_face h₁ i
    refine ⟨h₃,?_⟩
    by_contra! hn
    have he := tips_eq h₁ i (Finset.eq_of_subset_of_card_le h₄ (h₂.trans hn))
    have hp := he.trans (Finset.mem_filter.mp hs).2
    let y := z.filter (fun t => tip t = p)
    have hzero : (integralD _ n z) (face i s) = 0 := by
      by_contra hne
      exact hn.not_ge (hz.2 _ (Finsupp.mem_support_iff.mpr hne)).2
    have hd : face i s ∈ (integralD _ n (y-z)).support := by
      rw [map_sub,Finsupp.mem_support_iff,Finsupp.sub_apply,hzero,sub_zero]
      exact Finsupp.mem_support_iff.mp ht
    obtain ⟨u,hu,j,hj⟩ := face_of_boundary hd
    have hm : u ∈ z.support ∧ tip u ≠ p := by
      by_cases hu' : tip u = p
      · simp [y,Finsupp.mem_support_iff,hu'] at hu
      simpa [y,Finsupp.mem_support_iff,Finsupp.filter_apply,hu'] using hu
    obtain ⟨hsu,hcu⟩ := hz.over _ hm.1
    have hj' := (proj_face hsu j).2
    have htip := tips_eq hsu j (Finset.eq_of_subset_of_card_le hj'
      (hcu.trans (by rw [hj]; exact hn)))
    rw [hj] at htip
    exact hm.2 (htip.symm.trans hp)

lemma push_source {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    (a : C(Y,W)) {z : ZChain Y n} {t} (ht : t ∈ (pushL a n z).support) :
    ∃ s ∈ z.support, post a s = t := by
  obtain ⟨s,hs,ht'⟩ := map_support _ _ ht
  rw [push_single] at ht'
  exact ⟨s,hs,(Finset.mem_singleton.mp (Finsupp.support_single_subset ht')).symm⟩

lemma slice_cycle {z : ZChain (IdSpace b) n} (hz : graded h m n z)
    (hf : F.card = m+1) (hs : ∀ t ∈ z.support, lastFace h (projS t) = F) :
    faceCycle h F n (pushL (down b) n z) := by
  have ho : pushL (down b) n z ∈ faceChains h (· ⊆ F) n := by
    apply mem_faceChains.mpr
    intro t ht
    obtain ⟨s,hs',rfl⟩ := push_source _ ht
    exact ⟨(hz.over _ hs').1,(hs _ hs').subset⟩
  cases n with
  | zero => exact ho
  | succ n =>
    refine ⟨ho,?_⟩
    rw [push_boundary]
    apply mem_faceChains.mpr
    intro t ht
    obtain ⟨u,hu,rfl⟩ := push_source _ ht
    obtain ⟨hsu,hcu⟩ := hz.2 _ hu
    obtain ⟨s,hs',i,rfl⟩ := face_of_boundary hu
    refine ⟨hsu,Finset.ssubset_iff_subset_ne.mpr
      ⟨(proj_face (hz.1 s hs').1 i).2.trans (hs _ hs').subset,?_⟩⟩
    intro he
    change lastFace h (projS (face i s)) = F at he
    rw [he,hf] at hcu
    omega
end IndexGeometry.TOP08.SmoothCapTorsion.Cell

noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsion
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures JointTopology.Homotopy
open CapFlagFactorSpec (Presentation)

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X}

def FlagBasis.presentation (L : FlagBasis h b) : Presentation h b where
  Y := L.chains
  neg := L.neg
  enum := L.enum
  lift := L.lift
  projects := L.projects
  deck := shift b
  acts := fun _ _ => rfl
  comm := L.comm

/-- The entire presentation is recovered, so substitution also transports
maps whose source or target depends on the differential. -/
theorem presentation_eq (J : Presentation h b) :
    ∃ L : FlagBasis h b, J = L.presentation := by
  rcases J with ⟨⟨r,bd,d,dd⟩,neg,en,lift,proj,deck,acts,comm⟩
  have de : deck = shift b := by
    funext g
    exact ContinuousMap.ext (acts g)
  subst deck
  have bound : ∃ m : ℤ, ∀ i, m < i → r i = 0 := by
    obtain ⟨_,m,hm⟩ := bd
    exact ⟨m,fun i hi => hm i (.inr hi)⟩
  let L : FlagBasis h b := ⟨r,neg,bound,en,lift,proj⟩
  have hd : d = L.diff := by
    funext i
    apply LinearMap.ext
    intro x
    cases i with
    | ofNat q =>
      apply L.injective q
      exact (Eq.trans (comm q x) (L.comm q x).symm)
    | negSucc q =>
      funext j
      have hj : j.val < r (.negSucc q) := j.isLt
      have hz : r (.negSucc q) = 0 := neg _ (by omega)
      omega
  refine ⟨L,?_⟩
  unfold FlagBasis.presentation FlagBasis.chains
  congr 2 <;> first | exact hd | exact heq_of_eq hd | exact proof_irrel_heq _ _

theorem factor : CapFlagFactorSpec.statement := by
  intro M _ P
  let := P.cw
  intro z hz b R T hr _ C D U P₁ P₂ E f w hw hf
  obtain ⟨y,l,hy,hc,he,hs,hl,ha⟩ :=
    based_factorization M P z.val hz b R T hr C D U P₁ P₂ E f w hw hf
  obtain ⟨L⟩ := flag_basis P.h P.finite b
  obtain ⟨a,hblock,hh,_⟩ := ha L
  exact ⟨L.presentation,y,l,a,L.readMap P₂,hy,hc,he,hs,hl,hblock,L.readRows_apply P₂,hh⟩

end IndexGeometry.TOP08.SmoothCapTorsion
