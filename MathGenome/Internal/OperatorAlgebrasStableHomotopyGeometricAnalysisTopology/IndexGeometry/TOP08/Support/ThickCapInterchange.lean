import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCapInterchange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
open Classical CategoryTheory P202Specs.SingularChains P202Specs.AlexanderWhitney
open P202Specs.CupProduct
open scoped TensorProduct Simplicial
namespace IndexGeometry.TOP08.ThickCap
open LocalSpec DualCells FlagComparison FlagCap
universe v
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {n k j q p m : ℕ}
variable (f : C(N,X)) (L : System.{0,v} X)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace CapSwap

/- Evaluate the integral and local factors in the same parameter simplex.
The second factor is transported to the initial vertex before pairing. -/
variable (U : Co (integers N) k) (a : Co L p)

abbrev modelSpace (n : ℕ) := TopCat.of (D n)
abbrev tensors (n m : ℕ) := Total ℤ (modelSpace n) (modelSpace n) m

def pairing (s : S N n) :
    Summand ℤ (modelSpace n) (modelSpace n) k p →ₗ[ℤ] L.F (pt (mapped f s)) :=
  TensorProduct.lift ((through (integers N) s U).smulRight (through L (mapped f s) a))

lemma pairing_pure (s : S N n) (c : ZChain (D n) k) (b : ZChain (D n) p) :
    pairing f L U a s (c ⊗ₜ[ℤ] b) =
      (through (integers N) s U c : ℤ) • through L (mapped f s) a b := rfl

def atDegree (s : S N n) (h : k+p=m) :
    tensors n m →ₗ[ℤ] L.F (pt (mapped f s)) :=
  (pairing f L U a s).comp (LinearMap.proj (R := ℤ)
    (φ := fun i : Diagonal m => Summand ℤ (modelSpace n) (modelSpace n) i.val.1 i.val.2)
    ⟨(k,p),h⟩)

lemma killsBoundary (s : S N n) (h : k+p=m) (hU : δ (integers N) U = 0)
    (ha : δ L a = 0) (z : tensors n (m+1)) :
    atDegree f L U a s h (totalBoundary ℤ (modelSpace n) (modelSpace n) m z) = 0 := by
  let Y := modelSpace n
  change pairing f L U a s (leftBoundary ℤ Y Y k p (z ⟨(k+1,p),by omega⟩) +
    (-1 : ℤ)^k • rightBoundary ℤ Y Y k p (z ⟨(k,p+1),by omega⟩)) = 0
  rw [map_add, map_zsmul]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : L.F (pt (mapped f s))))
  · suffices ∀ t, pairing f L U a s (leftBoundary ℤ Y Y k p t) = 0 from this _
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c b =>
      change (through (integers N) s U (integralD (D n) k c) : ℤ) • through L (mapped f s) a b = 0
      rw [through_boundary _ hU, zero_smul]
    | add _ _ ih ih' => rw [map_add,map_add,ih,ih',add_zero]
  · suffices ∀ t, pairing f L U a s (rightBoundary ℤ Y Y k p t) = 0 by rw [this,smul_zero]
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c b =>
      change (through (integers N) s U c : ℤ) • through L (mapped f s) a (integralD (D n) p b) = 0
      rw [through_boundary _ ha, smul_zero]
    | add _ _ ih ih' => rw [map_add,map_add,ih,ih',add_zero]

lemma pairing_face (s : S N (n+1)) (i : Fin (n+2)) (h : k+p=m) (z : tensors n m) :
    (edge L (mapped f s) i).symm (atDegree f L U a (face i s) h z) =
      atDegree f L U a s h (totalMap ℤ (TopCat.ofHom (faceInclusion i))
        (TopCat.ofHom (faceInclusion i)) m z) := by
  suffices ∀ t, (edge L (mapped f s) i).symm (pairing f L U a (face i s) t) =
      pairing f L U a s (TensorProduct.map (pushZ (faceInclusion i) k)
        (pushZ (faceInclusion i) p) t) from this _
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul c b =>
    rw [TensorProduct.map_tmul, pairing_pure, pairing_pure, map_zsmul]
    exact congrArg₂ (fun (r : ℤ) (x : L.F (pt (mapped f s))) => r • x)
      (through_face (L := integers N) s i U c) (through_face (L := L) (mapped f s) i a b)
  | add _ _ ih ih' => rw [map_add,map_add,map_add,map_add,ih,ih']

abbrev diag (m : ℕ) := chainDiagonal ℤ (modelSpace m) m (unitChain (standard m))

def ordered (h : k+p=m) : Co (pull f L) m := fun s => atDegree f L U a s h (diag m)
def swapped (h : k+p=m) : Co (pull f L) m := fun s =>
  atDegree f L U a s h (P202Specs.CupProduct.interchange ℤ (modelSpace m) m (diag m))

def primitive (H : DiagonalHomotopy.{0,0} ℤ) (h : k+p=n+1) : Co (pull f L) n :=
  fun s => atDegree f L U a s h (H.hom (modelSpace n) n (unitChain (standard n)))

lemma primitive_rel (H : DiagonalHomotopy.{0,0} ℤ) (h : k+p=n+1) {B : Set N}
    (hU : vanishes (integers N) B U) : vanishes (pull f L) B (primitive f L U a H h) := by
  intro s hs
  suffices ∀ t, pairing f L U a s t = 0 from this _
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul c b =>
    have E : through (integers N) s U c = 0 := by
      apply evaluate_zero
      intro t _
      rw [through_unit,hU _ (fun u => hs (eval t u)),map_zero]
    rw [pairing_pure,E,zero_smul]
  | add _ _ ih ih' => rw [map_add,ih,ih',add_zero]

lemma primitive_delta (H : DiagonalHomotopy.{0,0} ℤ) (h : k+p=n+1) (s : S N (n+1)) :
    δ (pull f L) (primitive f L U a H h) s =
    atDegree f L U a s h (H.hom (modelSpace (n+1)) n
      (integralD (D (n+1)) n (unitChain (standard (n+1))))) := by
  rw [δ,unitChain,integralD_one,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul]
  apply congrArg ((-1 : ℤ)^i.val • ·)
  refine (pairing_face f L U a s i h (H.hom _ n (unitChain (standard n)))).trans ?_
  apply congrArg (atDegree f L U a s h)
  refine (LinearMap.congr_fun (H.naturality (TopCat.ofHom (faceInclusion i)) n)
    (unitChain (standard n))).trans ?_
  exact congrArg (H.hom (modelSpace (n+1)) n) (pushZ_unit (faceInclusion i) (standard n))

/-- The natural diagonal homotopy gives a relative primitive because U
vanishes on every simplex carried by the specified subset. -/
lemma commutator (h : k+p=m) {B : Set N} (hU : cocycle (integers N) B U)
    (ha : δ L a = 0) :
    exactCo (pull f L) B (ordered f L U a h - swapped f L U a h) := by
  obtain ⟨H⟩ := P202.CupProduct.diagonalHomotopy.{0,0} ℤ
  cases m with
  | zero =>
    change ordered f L U a h - swapped f L U a h = 0
    funext s
    have E := congrArg (atDegree f L U a s h)
      (LinearMap.congr_fun (H.zero (modelSpace 0)) (unitChain (standard 0)))
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,
      killsBoundary f L U a s h hU.2 ha] at E
    exact E
  | succ n =>
    refine ⟨primitive f L U a H h, primitive_rel f L U a H h hU.1, ?_⟩
    funext s
    rw [primitive_delta]
    have E := congrArg (atDegree f L U a s h)
      (LinearMap.congr_fun (H.succ (modelSpace (n+1)) n) (unitChain (standard (n+1))))
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,map_sub,map_add,
      killsBoundary f L U a s h hU.2 ha, zero_add] at E
    exact E.symm

def push (n : ℕ) : Cn (pull f L) n →ₗ[ℤ] Cn L n :=
  DirectSum.toModule ℤ _ _ fun s => incl L (mapped f s)

lemma push_incl (s : S N n) (x : (pull f L).F (pt s)) :
    push f L n (incl (pull f L) s x) = incl L (mapped f s) x := by
  unfold push incl insertCoeff
  rw [DirectSum.toModule_lof]
  rfl

lemma push_d (y : Cn (pull f L) (n+1)) :
    push f L n (d (pull f L) n y) = d L n (push f L (n+1) y) := by
  suffices (push f L n).comp (d (pull f L) n) = (d L n).comp (push f L (n+1)) from
    LinearMap.congr_fun this y
  apply DirectSum.linearMap_ext
  intro s
  apply LinearMap.ext
  intro x
  change push f L n (d (pull f L) n (incl (pull f L) s x)) =
    d L n (push f L (n+1) (incl (pull f L) s x))
  simp only [push_incl,d_incl,map_sum,map_zsmul]
  rfl

lemma reverse_push {y : Cn (pull f L) n} (hy : bounds (pull f L) ∅ y) :
    bounds L ∅ (-push f L n y) := by
  obtain ⟨c,hc⟩ := hy
  have E : y - d (pull f L) n c = 0 := by
    ext s
    exact hc s (fun h => h (base n))
  refine ⟨-push f L (n+1) c, ?_⟩
  rw [sub_eq_zero.mp E,push_d,map_neg,sub_self]
  intro s _
  rfl

abbrev block (n i r : ℕ) (h : i+r ≤ n) := affine (intervalInclusion i r n h)

lemma ordered_value (h : k+p=m) (s : S N m) :
    ordered f L U a h s = (U (front h s) : ℤ) •
      (move L (mapped f s) (base m) (block m k p h.le (base p))).symm
        (a (mapped f (back h s))) := by
  change pairing f L U a s (diag m ⟨(k,p),h⟩) = _
  rw [diag,unitChain,P202.CupProduct.chainDiagonal_single,one_smul,pairing_pure]
  erw [through_unit,through_unit]
  rfl

lemma swapped_value (h : k+p=m) (s : S N m) (g : p+k=m) :
    swapped f L U a h s = (-1 : ℤ)^(k*p) • ((U (back g s) : ℤ) •
      (move L (mapped f s) (base m) (block m 0 p (by omega) (base p))).symm
        (a (mapped f (front g s)))) := by
  change pairing f L U a s ((-1 : ℤ)^(k*p) • TensorProduct.comm ℤ _ _
    (diag m ⟨(p,k),g⟩)) = _
  rw [diag,unitChain,P202.CupProduct.chainDiagonal_single,one_smul,
    TensorProduct.comm_tmul,map_zsmul,pairing_pure]
  erw [through_unit,through_unit]
  rfl

lemma block_comp {i r t l : ℕ} (h : i+r ≤ m) (g : t+l ≤ r) :
    (block m i r h).comp (block r t l g) = block m (i+t) l (by omega) := by
  unfold block
  rw [← affine_comp]
  congr 1
  ext j
  simp [intervalInclusion, Nat.add_assoc]

lemma nested_interval (s : S N m) {i r t l : ℕ} (h : i+r ≤ m) (g : t+l ≤ r) :
    interval (interval s i r h) t l g = interval s (i+t) l (by omega) :=
  congrArg (fun c : C(D l,D m) => restrict s c) (block_comp h g)

lemma pair_nested (s : S X m) (b : C(D n,D m)) (c : C(D p,D n)) (d : C(D q,D n)) :
    pairTerm L a (restrict s b) c d = pairTerm L a s (b.comp c) (b.comp d) := by
  unfold pairTerm
  rw [move_inside]
  rfl

lemma retract_move (s : S X m) (b : C(D n,D m)) (c : C(D p,D n)) (y : D m)
    (x : L.F (eval s (b (c (base p))))) :
    move L s (b (base n)) y
      ((move L (restrict s b) (base n) (c (base p))).symm x) =
      move L s (b (c (base p))) y x := by
  rw [move_inside]
  obtain ⟨z,rfl⟩ := (move L s (b (base n)) (b (c (base p)))).surjective x
  erw [AddEquiv.symm_apply_apply,move_triangle]

lemma push_term (s : S N m) (e : n+q=m) (b : Co (pull f L) n)
    (c : C(D p,D n)) (r : ℤ)
    (hb : b (front e s) = r •
      (move L (mapped f (front e s)) (base n) (c (base p))).symm
        (a (restrict (mapped f (front e s)) c))) :
    push f L q (term (pull f L) e b s) =
    r • pairTerm L a (mapped f s) ((block m 0 n (by omega)).comp c) (block m n q e.le) := by
  unfold term
  rw [push_incl,hb,map_zsmul,map_zsmul]
  exact congrArg (fun x => r • incl L (mapped f (back e s)) x)
    (retract_move L (mapped f s) (block m 0 n (by omega)) c
      (block m n q e.le (base q)) (a (restrict (mapped f (front e s)) c)))

variable {l : ℕ}
/- Identify the two bidegree evaluations with the iterated caps before
summing over the relative fundamental chain. -/
lemma ordered_term (s : S N m) (h : k+p=l) (t : l+q=m) (e : k+n=m) (w : p+q=n) :
    push f L q (term (pull f L) t (ordered f L U a h) s) =
      (U (front e s) : ℤ) • term L w a (mapped f (back e s)) := by
  rw [push_term f L a s t _ (block l k p h.le) _ (ordered_value f L U a h (front t s))]
  change (U (front h (front t s)) : ℤ) • _ =
    (U (front e s) : ℤ) • pairTerm L a (restrict (mapped f s) (block m k n e.le))
      (block n 0 p (by omega)) (block n p q w.le)
  rw [pair_nested]
  have he : front h (front t s) = front e s :=
    nested_interval s (i := 0) (r := l) (t := 0) (l := k) (by omega) (by omega)
  rw [he]
  simp only [block_comp,Nat.zero_add,Nat.add_zero,h]

lemma project_term (s : S N m) (u : k+q=j) (v : p+j=m) :
    project f L u U (term (pull f L) v (signedPull f L k a) s) =
    (U (front u (back v s)) : ℤ) • ((-1 : ℤ)^(k*p) •
      pairTerm L a (mapped f s) (block m 0 p (by omega))
        ((block m p j v.le).comp (block j k q u.le))) := by
  unfold project term incl insertCoeff
  rw [DirectSum.toModule_lof]
  let b := block m p j v.le
  let c := block j k q u.le
  let g := block m 0 p (by omega)
  let y := a (mapped f (front v s))
  change (U (front u (back v s)) : ℤ) • incl L (mapped f (back u (back v s)))
    (move L (restrict (mapped f s) b) (base j) (c (base q))
      (move L (mapped f s) (g (base p)) (b (base j)) ((-1 : ℤ)^(k*p) • y))) = _
  erw [move_inside,move_triangle,map_zsmul,map_zsmul]
  rfl

lemma swapped_term (s : S N m) (h : k+p=l) (t : l+q=m) (u : k+q=j) (v : p+j=m) :
    push f L q (term (pull f L) t (swapped f L U a h) s) =
      project f L u U (term (pull f L) v (signedPull f L k a) s) := by
  have g : p+k=l := by omega
  have E := swapped_value f L U a h (front t s) g
  rw [← mul_smul] at E
  rw [push_term f L a s t _ (block l 0 p (by omega)) _ E,project_term,mul_smul,smul_comm]
  have he : back g (front t s) = front u (back v s) := by
    have left := nested_interval s (i := 0) (r := l) (t := p) (l := k) (by omega) g.le
    have right := nested_interval s (i := p) (r := j) (t := 0) (l := k) v.le (by omega)
    simp only [Nat.zero_add] at left
    exact left.trans right.symm
  rw [he]
  simp only [block_comp,Nat.add_zero,g]

lemma ordered_cap (z : ZChain N m) (h : k+p=l) (t : l+q=m) (e : k+n=m) (w : p+q=n) :
    push f L q (cap (pull f L) t (ordered f L U a h) z) =
      cap L w a (integralImage f e U z) := by
  change push f L q _ = capLinear L w a _
  unfold cap integralImage Finsupp.sum
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul,ordered_term f L U a s h t e w,capLinear,
    Finsupp.linearCombination_single,mul_smul]

lemma swapped_cap (z : ZChain N m) (h : k+p=l) (t : l+q=m) (u : k+q=j) (v : p+j=m) :
    push f L q (cap (pull f L) t (swapped f L U a h) z) =
      project f L u U (cap (pull f L) v (signedPull f L k a) z) := by
  unfold cap Finsupp.sum
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul,map_zsmul,swapped_term f L U a s h t u v]

end CapSwap
open CapSwap

theorem interchange : capComparison.{v} := by
  intro N X _ _ f L B m n k p j q e u v w z x U hz hU a ha
  have t : k+p+q=m := by omega
  have H := reverse_push f L (cap_congr (B := ∅) (Or.inl (Set.Subset.rfl)) t z hz
    (commutator f L U a rfl hU.1 ha.2))
  rw [map_sub,neg_sub,ordered_cap f L U a z rfl t e w, swapped_cap f L U a z rfl t u v] at H
  have G := cap_homologous L (B := ∅) (Or.inl Set.Subset.rfl) w a ha _ x hU.2
  simpa only [sub_add_sub_cancel] using bounds_add H G

end IndexGeometry.TOP08.ThickCap
