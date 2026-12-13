import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiComplexShuffle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleTriangulation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.SpheresDisks P202.SpheresDisks
open P202Specs.PrismHomotopy P202Specs.ShuffleModel P202.ShuffleTriangulation
namespace GeoVolumeTwo.Betti.ComplexShuffle
open Relative Shuffles
variable {n d e p q : ℕ}

def center (n : ℕ) : StdSimplex n where
  weights := Finsupp.onFinset Finset.univ (fun _ => ((n:ℝ)+1)⁻¹) (by simp)
  nonneg := by intro i; change 0 ≤ ((n:ℝ)+1)⁻¹; positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ _ : Fin (n+1), ((n:ℝ)+1)⁻¹) = 1
    simp [mul_inv_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)]

lemma center_pos (n : ℕ) (i : Fin (n+1)) : 0 < (center n).weights i := by
  change 0 < ((n:ℝ)+1)⁻¹
  positivity

lemma unique_path (s t : LatticePath p q) (z : StdSimplex (p+q))
    (h : parametrization s (center _) = parametrization t z) : s = t := by
  have hz := same_barycentric_coordinates s t _ _ h
  subst z
  have hv := fun k => positive_weight_vertex_eq s t _ h k (center_pos _ k)
  apply Subtype.ext
  apply Prod.ext
  · apply OrderHom.ext
    funext i
    by_contra hn
    have eq := congrFun (congrArg Prod.fst (hv i)) (s.horizontal i)
    change (Finsupp.single (s.horizontal i) (1:ℝ)) (s.horizontal i) =
      (Finsupp.single (t.horizontal i) (1:ℝ)) (s.horizontal i) at eq
    change s.horizontal i ≠ t.horizontal i at hn
    simp [hn.symm] at eq
  · apply OrderHom.ext
    funext i
    by_contra hn
    have eq := congrFun (congrArg Prod.snd (hv i)) (s.vertical i)
    change (Finsupp.single (s.vertical i) (1:ℝ)) (s.vertical i) =
      (Finsupp.single (t.vertical i) (1:ℝ)) (s.vertical i) at eq
    change s.vertical i ≠ t.vertical i at hn
    simp [hn.symm] at eq

abbrev firstPath (p q : ℕ) : LatticePath p q := extendPath p q (zeroLeft 0)

lemma sign_first (p q : ℕ) : (firstPath p q).sign = 1 := by
  rw [firstPath, extend_sign, P202.ShuffleModel.zeroLeft_sign, mul_zero, pow_zero, one_mul]

lemma affine_rep (n : ℕ) :
    Represents (simplexPair n) n (Finsupp.single (affineSimplex n) 1) (affineClassLinear ℚ ℚ n 1) := by
  refine ⟨affineCycleMap ℚ ℚ n 1,?_,rfl⟩
  change _ = (affineCycleMap ℚ ℚ n ≫ (ordinary ℚ ℚ (simplexPair n)).iCycles _) 1
  rw [affineCycleMap,HomologicalComplex.liftCycles_i]
  rfl

lemma affine_image {Q : Pair.{0}} (f : simplexPair n ⟶ Q)
    (σ : Simplex Q.space n) (he : ∀ x, f.map x = simplexEquiv Q.space n σ x) :
    Represents Q n (Finsupp.single σ 1) (Betti.push f n (affineClassLinear ℚ ℚ n 1)) := by
  have h := Relative.rep_push f (affine_rep n)
  have eq : ((chainMap ℚ ℚ f.map).f n).hom (Finsupp.single (affineSimplex n) 1) =
      Finsupp.single σ 1 := by
    erw [P202.SingularChains.chainMap_single]
    congr 1
    apply (simplexEquiv Q.space n).injective
    erw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [affineSimplex]
    exact ContinuousMap.ext he
  rw [eq] at h
  exact h


abbrev Sim (d n : ℕ) := Simplex (TopCat.of (Space d)) n
abbrev ev {d n : ℕ} (σ : Sim d n) := simplexEquiv (TopCat.of (Space d)) n σ

def blend (t : unitInterval) (u v : ℂ) : ℂ :=
  (1 - (t.val : ℂ)) * u + (t.val : ℂ) * v

/-- A straight homotopy preserves the local class if every preimage of the
center has strictly positive barycentric coordinates. -/
lemma deform {a : Space d} {σ τ : Sim d n} {x : H (localPair _ a) n}
    (hx : Represents (localPair _ a) n (Finsupp.single σ 1) x)
    (h : ∀ (t : unitInterval) (z : StdSimplex n),
      (∀ i, blend t (ev σ z i) (ev τ z i) = a i) → ∀ j, 0 < z.weights j) :
    Represents (localPair _ a) n (Finsupp.single τ 1) x := by
  let f : simplexPair n ⟶ localPair _ a :=
    ⟨TopCat.ofHom (ev σ), by
      rintro z ⟨j,hj⟩ he
      exact (h 0 z (fun i => by simpa [blend] using congrFun (show ev σ z = a from he) i) j).ne' hj⟩
  let g : simplexPair n ⟶ localPair _ a :=
    ⟨TopCat.ofHom (ev τ), by
      rintro z ⟨j,hj⟩ he
      exact (h 1 z (fun i => by simpa [blend] using congrFun (show ev τ z = a from he) i) j).ne' hj⟩
  have hc : Continuous (fun u : unitInterval × StdSimplex n =>
      fun i => blend u.1 (ev σ u.2 i) (ev τ u.2 i)) := by
    unfold blend
    fun_prop
  have L : PairHomotopy f g := by
    refine ⟨⟨⟨_,hc⟩,?_,?_⟩,?_⟩
    · intro z; funext i; simp [blend]; rfl
    · intro z; funext i; simp [blend]; rfl
    · intro t z he
      obtain ⟨j,hj⟩ := z.property
      exact (h t z.val (congrFun he) j).ne' hj
  have ex := rep_unique hx (affine_image f σ (fun _ => rfl))
  rw [ex,Betti.push,(P202.PrismHomotopy.relativeHomology ℚ ℚ L n).1]
  exact affine_image g τ (fun _ => rfl)

def shifted (a : Space d) (w : StdSimplex (2*d)) : Sim d (2*d) :=
  (simplexEquiv _ _).symm
    ⟨fun z i => a i +
      ((z.weights ⟨2*i.val+1, by omega⟩ - w.weights ⟨2*i.val+1, by omega⟩ : ℝ) : ℂ) +
      ((z.weights ⟨2*i.val+2, by omega⟩ - w.weights ⟨2*i.val+2, by omega⟩ : ℝ) : ℂ) * Complex.I,
     by
       apply continuous_pi
       intro i
       have hw := Convexity.StdSimplex.continuous_weights_apply ℝ (M := Fin (2*d+1))
       exact (continuous_const.add (Complex.continuous_ofReal.comp
         ((hw _).sub continuous_const))).add
           ((Complex.continuous_ofReal.comp ((hw _).sub continuous_const)).mul continuous_const)⟩

lemma centered_eq {a : Space d} {σ : Sim d (2*d)} (hs : Centered a σ) :
    σ = shifted a (center _) := by
  apply (simplexEquiv _ _).injective
  rw [shifted, Equiv.apply_symm_apply]
  ext1 z
  funext i
  rw [hs]
  simp [center]

lemma blend_weights (a : Space d) (u v z w : StdSimplex (2*d)) (t : unitInterval)
    (h : ∀ i, blend t (ev (shifted a u) z i) (ev (shifted a v) w i) = a i)
    (j : Fin (2*d)) :
    (1-t.val)*(z.weights j.succ - u.weights j.succ) +
      t.val*(w.weights j.succ - v.weights j.succ) = 0 := by
  let i : Fin d := ⟨j.val / 2, by omega⟩
  have he := h i
  simp only [ev,shifted,Equiv.apply_symm_apply,ContinuousMap.coe_mk,blend] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re,Complex.mul_im] at hr hi
  by_cases hj : j.succ = ⟨2*i.val+1, by omega⟩
  · rw [hj]; linarith only [hr]
  · have hj' : j.succ = ⟨2*i.val+2, by omega⟩ := by
      apply Fin.ext; simp [Fin.ext_iff,i] at *; omega
    rw [hj']; linarith only [hi]

lemma total (z : StdSimplex n) : z.weights 0 + ∑ j : Fin n, z.weights j.succ = 1 := by
  rw [← Fin.sum_univ_succ]
  exact (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans z.total

lemma eq_of_succ (u z : StdSimplex n) (h : ∀ j : Fin n, z.weights j.succ = u.weights j.succ) :
    z = u := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  refine Fin.cases ?_ h
  have hz := total z
  simp only [h] at hz
  linarith [total u]

lemma shifted_hit (a : Space d) (u z : StdSimplex (2*d)) (h : ev (shifted a u) z = a) :
    z = u := by
  apply eq_of_succ
  intro j
  exact sub_eq_zero.mp (by simpa [blend] using blend_weights a u u z z 0 (fun i => by simp [blend,h]) j)

lemma move_center {a : Space d} {x : H (localPair _ a) (2*d : ℕ)}
    (hx : Represents (localPair _ a) (2*d) (Finsupp.single (shifted a (center _)) 1) x)
    (u : StdSimplex (2*d)) (hu : ∀ i, 0 < u.weights i) :
    Represents (localPair _ a) (2*d) (Finsupp.single (shifted a u) 1) x := by
  apply deform hx
  intro t z h
  have he (j : Fin (2*d)) : z.weights j.succ =
      (1-t.val)*(center _).weights j.succ + t.val*u.weights j.succ := by
    linarith [blend_weights a (center _) u z z t h j]
  have hall (i : Fin (2*d+1)) : z.weights i =
      (1-t.val)*(center _).weights i + t.val*u.weights i := by
    refine Fin.cases ?_ he i
    have ht := total z
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum] at ht
    linarith [congrArg (fun r : ℝ => (1-t.val)*r) (total (center (2*d))),
      congrArg (fun r : ℝ => t.val*r) (total u)]
  intro i
  rw [hall]
  by_cases ht : t.val = 0
  · simpa [ht] using center_pos (2*d) i
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (center_pos _ _).le)
    (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (hu i))


lemma map_weight {m : ℕ} (f : Fin (n+1) → Fin (m+1)) (z : StdSimplex n) (j : Fin (m+1)) :
    (z.map f).weights j = ∑ i, if f i = j then z.weights i else 0 := by
  rw [← Finset.sum_filter]; exact congrFun (P202.ShuffleModel.ambientMap_weights f z).symm j

lemma map_pos {m : ℕ} (f : Fin (n+1) → Fin (m+1)) (j : Fin (m+1))
    (i : Fin (n+1)) (hi : f i = j) : 0 < ((center n).map f).weights j := by
  rw [map_weight]
  apply Finset.sum_pos'
  · intro k _
    split
    · exact (center_pos _ _).le
    · exact le_rfl
  · exact ⟨i, Finset.mem_univ _, by rw [ite_eq_left hi]; exact center_pos _ _⟩

lemma first_coords (i : Fin (p+q+1)) :
    ((firstPath p q).horizontal i).val = min i.val p ∧
    ((firstPath p q).vertical i).val = i.val-p := by
  have hr := (firstPath p q).rank i
  have hg : Good p q (k:=0) (l:=0) (firstPath p q) := extend_good _ _ _
  by_cases h : i.val ≤ p
  · have hh := hg.1 i h
    omega
  · have hv := hg.2 i (by omega) (by omega)
    omega

abbrev leftCenter (p q : ℕ) := (parametrization (firstPath p q) (center _)).1
abbrev rightCenter (p q : ℕ) := (parametrization (firstPath p q) (center _)).2

lemma left_pos (p q : ℕ) (i : Fin (p+1)) : 0 < (leftCenter p q).weights i := by
  apply map_pos (firstPath p q).horizontal i ⟨i.val,by omega⟩
  apply Fin.ext
  rw [(first_coords _).1]; simp; omega

lemma right_pos (p q : ℕ) (i : Fin (q+1)) : 0 < (rightCenter p q).weights i := by
  apply map_pos (firstPath p q).vertical i ⟨p+i.val,by omega⟩
  apply Fin.ext
  rw [(first_coords _).2]; simp

lemma vertical_weight (z : StdSimplex (p+q)) (i : Fin (q+1)) (hi : i.val ≠ 0) :
    (parametrization (firstPath p q) z).2.weights i = z.weights ⟨p+i.val,by omega⟩ := by
  change (z.map (firstPath p q).vertical).weights i = _
  rw [map_weight, Finset.sum_eq_single (⟨p+i.val,by omega⟩ : Fin (p+q+1))]
  · rw [ite_eq_left (Fin.ext (by rw [(first_coords _).2]; simp))]
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    apply hj
    apply Fin.ext
    have := (first_coords j).2
    rw [h] at this
    simp; omega
  · simp

lemma horizontal_diff (z w : StdSimplex (p+q))
    (h : ∀ i : Fin (p+q+1), p < i.val → z.weights i = w.weights i)
    (j : Fin (p+1)) :
    (parametrization (firstPath p q) z).1.weights j -
      (parametrization (firstPath p q) w).1.weights j =
    z.weights ⟨j.val,by omega⟩ - w.weights ⟨j.val,by omega⟩ := by
  change (z.map (firstPath p q).horizontal).weights j -
    (w.map (firstPath p q).horizontal).weights j = _
  rw [map_weight,map_weight,← Finset.sum_sub_distrib,
    Finset.sum_eq_single (⟨j.val,by omega⟩ : Fin (p+q+1))]
  · have he : (firstPath p q).horizontal ⟨j.val,by omega⟩ = j := by
      apply Fin.ext; rw [(first_coords _).1]; simp; omega
    rw [ite_eq_left he,ite_eq_left he]
  · intro i _ hi
    split
    next he =>
      have := (first_coords i).1
      rw [he] at this
      rw [h i (by simp [Fin.ext_iff] at hi; omega),sub_self]
    exact sub_self _
  · simp

lemma off_zero {P : Pair.{0}} (σ : Simplex P.space n)
    (h : ∀ z, simplexEquiv _ _ σ z ∈ P.subspace) :
    project (rel P) n (Finsupp.single σ 1) = 0 := by
  let τ := (simplexEquiv P.sub n).symm
    ⟨fun z => ⟨simplexEquiv _ _ σ z,h z⟩,(simplexEquiv _ _ σ).continuous.subtype_mk _⟩
  have he : ((chainMap ℚ ℚ P.inclusion).f n).hom (Finsupp.single τ 1) =
      Finsupp.single σ 1 := by
    erw [P202.SingularChains.chainMap_single]
    congr 1
  rw [← he]
  exact project_map _ _ (CategoryTheory.Limits.cokernel.condition _) _


abbrev leftSim (a : Space d) (e : ℕ) := shifted a (leftCenter (2*d) (2*e))
abbrev rightSim (d : ℕ) (b : Space e) := shifted b (rightCenter (2*d) (2*e))

abbrev boxPair (a : Space d) (b : Space e) :=
  (box (localPair _ a) (localPair _ b)).unionPair

abbrev piece (a : Space d) (b : Space e) (s : LatticePath (2*d) (2*e)) :
    Simplex (boxPair a b).space (2*d+2*e) :=
  shuffleSimplex s (leftSim a e) (rightSim d b)

lemma piece_zero (a : Space d) (b : Space e) (s : LatticePath (2*d) (2*e))
    (hs : s ≠ firstPath (2*d) (2*e)) :
    project (rel (boxPair a b)) (2*d+2*e) (Finsupp.single (piece a b s) 1) = 0 := by
  apply off_zero
  intro z
  let v := parametrization s z
  change ev (leftSim a e) v.1 ≠ a ∨ ev (rightSim d b) v.2 ≠ b
  by_contra! h
  exact hs (unique_path _ s z (Prod.ext (shifted_hit _ _ _ h.1).symm
    (shifted_hit _ _ _ h.2).symm)).symm

/-- After moving the two centers to the marginals of the first path barycenter,
all other shuffles vanish in the relative quotient. The first path has sign +1. -/
lemma first_rep (C : Cross.{0}) (a : Space d) (b : Space e)
    {x : H (localPair _ a) (2*d : ℕ)} {y : H (localPair _ b) (2*e : ℕ)}
    (hx : Represents (localPair _ a) (2*d) (Finsupp.single (leftSim a e) 1) x)
    (hy : Represents (localPair _ b) (2*e) (Finsupp.single (rightSim d b) 1) y) :
    Represents (boxPair a b) (2*d+2*e)
      (Finsupp.single (piece a b (firstPath _ _)) 1)
      (cross C _ _ (2*d) (2*e) x y) := by
  obtain ⟨z,hz,hx'⟩ := C.shuffle _ _ _ _ _ _ _ _ hx hy
  refine ⟨z,?_,hx'⟩
  refine Eq.trans ?_ hz
  change project (rel (boxPair a b)) _ _ = project (rel (boxPair a b)) _ _
  rw [P202.ShuffleBoundary.component_basis,shuffleGenerator,map_sum,
    Finset.sum_eq_single (firstPath (2*d) (2*e))]
  · rw [sign_first,one_smul]
  · intro s _ hs
    rw [map_zsmul, piece_zero a b s hs, smul_zero]
  · simp

def joined (a : Space d) (b : Space e) : Sim (d+e) (2*d+2*e) :=
  (TopCat.toSSet.map (concat a b).map).app _ (piece a b (firstPath _ _))

lemma joined_ev (a : Space d) (b : Space e) (z : StdSimplex (2*d+2*e)) :
    ev (joined a b) z = Fin.append
      (ev (leftSim a e) (parametrization (firstPath _ _) z).1)
      (ev (rightSim d b) (parametrization (firstPath _ _) z).2) := by
  rfl

def reindex {m : ℕ} (h : n = m) (z : StdSimplex n) : StdSimplex m := h ▸ z

lemma reindex_weights {m : ℕ} (h : n = m) (z : StdSimplex n) (i : Fin (m+1)) :
    (reindex h z).weights i = z.weights ⟨i.val,by omega⟩ := by subst m; rfl

lemma reindex_rep {m : ℕ} (h : n = m) (a : Space d) (σ : Sim d n)
    {x : H (localPair _ a) n} (hx : Represents (localPair _ a) n (Finsupp.single σ 1) x) :
    ∃ τ : Sim d m, Represents (localPair _ a) m (Finsupp.single τ 1) (h ▸ x) ∧
      ∀ z, ev τ z = ev σ (reindex h.symm z) := by
  subst m
  exact ⟨σ,hx,fun _ => rfl⟩


lemma right_eq (a : Space d) (b : Space e) (z : StdSimplex (2*(d+e)))
    (i : Fin e) :
    ev (joined a b) (reindex (by omega) z) (Fin.natAdd d i) =
    ev (shifted (Fin.append a b) (center _)) z (Fin.natAdd d i) := by
  rw [joined_ev,Fin.append_right]
  simp only [rightSim,rightCenter,ev,shifted,Equiv.apply_symm_apply,
    ContinuousMap.coe_mk,Fin.append_right,Fin.val_natAdd]
  rw [vertical_weight _ _ (by simp),vertical_weight _ _ (by simp),
    vertical_weight _ _ (by simp),vertical_weight _ _ (by simp),reindex_weights,
    reindex_weights]
  simp [center,Nat.mul_add,Nat.add_assoc]

lemma left_eq (a : Space d) (b : Space e) (z : StdSimplex (2*(d+e)))
    (h : ∀ i : Fin (2*d+2*e+1), 2*d < i.val →
      (reindex (by omega) z : StdSimplex (2*d+2*e)).weights i = (center _).weights i)
    (i : Fin d) :
    ev (joined a b) (reindex (by omega) z) (Fin.castAdd e i) =
    ev (shifted (Fin.append a b) (center _)) z (Fin.castAdd e i) := by
  rw [joined_ev,Fin.append_left]
  simp only [leftSim,leftCenter,ev,shifted,Equiv.apply_symm_apply,
    ContinuousMap.coe_mk,Fin.append_left,Fin.val_castAdd]
  rw [horizontal_diff _ _ h,horizontal_diff _ _ h,reindex_weights,reindex_weights]
  simp [center,Nat.mul_add]

lemma blend_same (t : unitInterval) (u : ℂ) : blend t u u = u := by
  unfold blend
  ring

/-- The vertical coordinates agree throughout the straight homotopy. At a hit
they fix the tail weights, so the extra tail contribution to the last horizontal
weight cancels. Hence a hit must be the barycenter. -/
lemma joined_positive (a : Space d) (b : Space e) (z : StdSimplex (2*(d+e)))
    (t : unitInterval)
    (h : ∀ i, blend t (ev (joined a b) (reindex (by omega) z) i)
      (ev (shifted (Fin.append a b) (center _)) z i) = Fin.append a b i) :
    ∀ i, 0 < z.weights i := by
  let w : StdSimplex (2*d+2*e) := reindex (by omega) z
  have hr : ev (rightSim d b) (parametrization (firstPath _ _) w).2 = b := by
    funext i
    have he := h (Fin.natAdd d i)
    rw [← right_eq,blend_same,joined_ev,Fin.append_right,Fin.append_right] at he
    exact he
  have hv := shifted_hit b (rightCenter (2*d) (2*e)) _ hr
  have ht (i : Fin (2*d+2*e+1)) (hi : 2*d < i.val) :
      w.weights i = (center _).weights i := by
    let j : Fin (2*e+1) := ⟨i.val-2*d,by omega⟩
    have hj : j.val ≠ 0 := by dsimp [j]; omega
    have he := congrArg (fun u : StdSimplex (2*e) => u.weights j) hv
    change (parametrization (firstPath (2*d) (2*e)) w).2.weights j =
      (parametrization (firstPath (2*d) (2*e)) (center _)).2.weights j at he
    rw [vertical_weight _ _ hj,vertical_weight _ _ hj] at he
    have ei : (⟨2*d+j.val,by omega⟩ : Fin (2*d+2*e+1)) = i := by
      apply Fin.ext; dsimp [j]; omega
    rwa [ei] at he
  have he : ev (shifted (Fin.append a b) (center _)) z = Fin.append a b := by
    funext i
    specialize h i
    cases i using Fin.addCases with
    | left i => rwa [left_eq a b z ht,blend_same] at h
    | right i => rwa [right_eq,blend_same] at h
  rw [shifted_hit _ _ _ he]
  exact center_pos _

theorem productThm : product := by
  intro C d e a b σ τ υ hσ hτ hυ x y hx hy
  rw [centered_eq hσ] at hx
  rw [centered_eq hτ] at hy
  rw [centered_eq hυ]
  have hr := rep_push (concat a b) (first_rep C a b
    (move_center hx _ (left_pos _ _)) (move_center hy _ (right_pos _ _)))
  erw [P202.SingularChains.chainMap_single] at hr
  obtain ⟨ρ,hρ,he⟩ := reindex_rep (show 2*d+2*e = 2*(d+e) by omega)
    (Fin.append a b) (joined a b) hr
  apply deform hρ
  intro t z h
  rw [he] at h
  exact joined_positive a b z t h

end GeoVolumeTwo.Betti.ComplexShuffle

