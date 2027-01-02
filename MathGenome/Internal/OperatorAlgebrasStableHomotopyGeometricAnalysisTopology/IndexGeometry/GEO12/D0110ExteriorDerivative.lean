import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110ExteriorDerivative
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity

noncomputable section
namespace IndexGeometry.GEO12.D0110ExteriorDerivative
open Geometry Forms Spin Kahler C0504.Direct.Local D01_10 SupertraceDensity Getzler Filter
open scoped _root_.Manifold ContDiff Topology Kronecker Matrix
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {n r : ℕ}

private abbrev G (r : ℕ) (a : Fin n) := generator n a ⊗ₖ (1 : Coef r)

private lemma read_insert (I : Word n) (j : Fin (n/2)) (hj : j ∉ I) (k : Fin r) :
    ∃ c : ℂ, ∀ u : Fiber n r, u (insert j I,k) =
      c * (G r (first j)).mulVec u (I,k) := by
  let c := -(-1 : ℂ) ^ (I.filter (· < j)).card
  have e (J : Word n) : generator n (first j) I J = if J = insert j I then c else 0 := by
    have ne : I ≠ insert j J := fun h => hj (h.symm ▸ Finset.mem_insert_self j J)
    by_cases he : J = insert j I <;> simp [he,generator,first,show 2*j.val < 2*(n/2) by omega,paired,creation,j.isLt,
      Matrix.conjTranspose_apply,ne,hj,c]
  refine ⟨c, fun u => ?_⟩
  have hc : c*c = 1 := by unfold c; rw [neg_mul_neg,← mul_pow]; simp
  simp [G, Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,e,ite_mul,mul_ite,← mul_assoc,hc]

private lemma propagate {α : Type*} (u : α → X n → Fiber n r)
    (d : α → Fin n → Fiber n r) (z : X n)
    (base : ∀ s k, ContDiffAt ℝ ∞ (fun x => u s x (∅,k)) z ∧
      ∀ i, d s i (∅,k) = pd i (fun x => u s x (∅,k)) z)
    (step : ∀ s a, ∃ t, (∀ᶠ x in 𝓝 z, u t x = (G r a).mulVec (u s x)) ∧
      ∀ i, d t i = (G r a).mulVec (d s i)) (s : α) :
    ContDiffAt ℝ ∞ (u s) z ∧ ∀ i, d s i = pd i (u s) z := by
  have aux (I : Word n) (k : Fin r) (t : α) :
      ContDiffAt ℝ ∞ (fun x => u t x (I,k)) z ∧
      ∀ i, d t i (I,k) = pd i (fun x => u t x (I,k)) z := by
    induction I using Finset.induction_on generalizing t with
    | empty => exact base t k
    | @insert j I hj ih =>
      obtain ⟨w,hw,hd⟩ := step t (first j)
      obtain ⟨c,hc⟩ := read_insert I j hj k
      have eq : (fun x => u t x (insert j I,k)) =ᶠ[𝓝 z]
          fun x => c * u w x (I,k) := by
        filter_upwards [hw] with x hx
        rw [hx,hc (u t x)]
      obtain ⟨sm,der⟩ := ih w
      refine ⟨(contDiffAt_const.mul sm).congr_of_eventuallyEq eq, fun i => ?_⟩
      rw [hc (d t i),← hd,der]
      unfold pd
      rw [eq.fderiv_eq, fderiv_const_mul (sm.differentiableAt (by simp))]
      rfl
  have sm : ContDiffAt ℝ ∞ (u s) z := contDiffAt_pi.mpr fun ⟨I,k⟩ => (aux I k s).1
  refine ⟨sm, fun i => ?_⟩
  funext ⟨I,k⟩
  rw [(aux I k s).2]
  unfold pd
  rw [fderiv_apply (sm.differentiableAt (by simp))]
  rfl

open KahlerLift
private abbrev R (ev : Even n) (L : CM n) (C : Coef r) :=
  (1 : Spin.Mat n) ⊗ₖ C + liftedForm ev L ⊗ₖ (1 : Coef r)

private lemma vacuum_mul (ev : Even n) (L : CM n) (C : Coef r)
    (hL : ∀ I, liftedForm ev L ∅ I = 0) (u : Fiber n r) (k : Fin r) :
    (R ev L C).mulVec u (∅,k) = C.mulVec (fun l => u (∅,l)) k := by
  simp [R,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,hL,ite_mul]

private lemma comm (ev : Even n) (L : CM n) (C : Coef r) (a : Fin n)
    (hL : liftedForm ev L * generator n a - generator n a * liftedForm ev L =
      vectorMatrix (fun i => realify ev L i a)) :
    R ev L C * G r a - G r a * R ev L C =
      ∑ i, (realify ev L i a : ℂ) • G r i := by
  unfold R G
  rw [add_mul,mul_add,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,one_mul,mul_one,one_mul,
      one_mul,mul_one,add_sub_add_left_eq_sub]
  have eq : vectorMatrix (fun i => realify ev L i a) ⊗ₖ (1 : Coef r) =
      ∑ i, (realify ev L i a : ℂ) • (generator n i ⊗ₖ (1 : Coef r)) := by
    ext
    simp [vectorMatrix,Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul,mul_assoc]
  rw [← eq,← hL]
  ext
  simp [Matrix.kroneckerMap_apply,sub_mul]

variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  (T : CanonicalExterior A g h D) (E : Adapted A g)
private abbrev axis (a : Fin (2*A.n)) : TangentField M :=
  fun y => E.b y ((finCongr A.dimension).symm a)

private lemma action_sum {y : M} (hy : y ∈ E.U)
    (F : T.E.fiber y ≃ₗ[ℂ] Fiber (2*A.n) W.rank)
    (hf : ∀ a u, F (T.K.c y (axis E a y) u) = (G W.rank a).mulVec (F u))
    (w : Tangent M y) (u : T.E.fiber y) :
    F (T.K.c y w u) = (∑ i, (g.g y (axis E i y) w : ℂ) • G W.rank i).mulVec (F u) := by
  let b := (E.b y).reindex (finCongr A.dimension)
  have eq (i) : b i = axis E i y := Module.Basis.reindex_apply _ _ _
  have orth (i j) : g.g y (axis E i y) (axis E j y) = if i = j then 1 else 0 := by
    have e := congrArg (fun B : Rotation M.dim =>
      B ((finCongr A.dimension).symm i) ((finCongr A.dimension).symm j)) (E.onb y hy)
    simpa [orthonormal,gram,Matrix.one_apply,axis] using e
  have hv := b.sum_repr w
  simp only [eq] at hv
  have comp (i) : b.repr w i = g.g y (axis E i y) w := by
    have e := congrArg (g.g y (axis E i y)) hv
    simpa [map_sum,orth] using e
  conv_lhs => rw [← hv]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,comp,
    Matrix.sum_mulVec,Matrix.smul_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.coe_smul,map_smul,hf]

private lemma ground (U : Set M) (ho : IsOpen U) (s : Sec T.E) (hs : T.E.SectionOn U s)
    (y : M) (hy : y ∈ U) (v : Tangent M y) :
    D01_10.Total.component 0 y (T.identify y (covD T.K.D s y v)) 0 =
      covD D (fun x => T.part 0 s x 0) y v := by
  rw [T.connection U ho s hs y hy, C0504.Direct.deriv,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  congr 1
  funext x
  exact congrArg (T.part 0 s x) (Subsingleton.elim _ _)

private lemma lift_skew (ev : Even n) (L : CM n) (hl : Lᴴ = -L)
    (hg : ∀ i, (generator n i)ᴴ = -generator n i)
    (hr : ∀ i j, realify ev L i j = -realify ev L j i) :
    (liftedForm ev L)ᴴ = -liftedForm ev L := by
  have ht : star L.trace = -L.trace := by
    rw [← Matrix.trace_conjTranspose,hl,Matrix.trace_neg]
  rw [liftedForm, Matrix.conjTranspose_add, neg_add]
  congr 1
  · simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
      hg,neg_mul_neg,star_div₀,star_one,star_ofNat,Complex.star_def,Complex.conj_ofReal]
    rw [Finset.sum_comm,← smul_neg,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hr j i,Complex.ofReal_neg,neg_smul,neg_neg]
  · rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_div₀,ht,star_ofNat,
      neg_div,neg_smul]

private lemma move_dim {d : ℕ} (e : d = n) (ev : Even n) (ed : Even d)
    (L : CM d) (hl : Lᴴ = -L) :
    let B := cast (congrArg CM e) L
    Bᴴ = -B ∧ ∀ i j, realify ev B i j =
      realify ed L ((finCongr e).symm i) ((finCongr e).symm j) := by
  subst n
  exact ⟨hl,fun _ _ => rfl⟩

private lemma corrected (R₀ H₀ : Getzler.Total n r) (a : Fin n)
    (hc : R₀ * G r a - G r a * R₀ = H₀) (x y : Fiber n r) :
    H₀.mulVec x + (G r a).mulVec y - R₀.mulVec ((G r a).mulVec x) =
      (G r a).mulVec (y - R₀.mulVec x) := by
  rw [← hc,Matrix.sub_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  abel

private abbrev L (x : M) (v : Tangent M x) :=
  cast (congrArg CM A.dimension) (conn E x v)

private lemma algebra (hk : IsKahler A g) {x : M} (he : x ∈ E.U)
    (v : Tangent M x) (C : Coef W.rank) :
    let ev := even_two_mul A.n
    let Q := R ev (L E x v) C
    (∀ I, liftedForm ev (L E x v) ∅ I = 0) ∧
    ∀ a, Q * G W.rank a - G W.rank a * Q =
      ∑ i, (g.g x (axis E i x) (leviCivita g (axis E a) x v) : ℂ) • G W.rank i := by
  let ev := even_two_mul A.n
  let ed : Even M.dim := A.dimension.symm ▸ ev
  obtain ⟨hl,hr⟩ := move_dim A.dimension ev ed _ (connSkew hk he v)
  constructor
  · intro I
    have hs := lift_skew ev (L E x v) hl SpinAction.generatorSkew
      (KahlerLift.realSkew ev _ hl)
    have e := congrArg (fun B : Spin.Mat (2*A.n) => B ∅ I) hs
    simpa [Matrix.conjTranspose_apply,KahlerLift.vacuum,ev] using e.symm
  · intro a
    rw [comm ev _ C a (KahlerLift.infinitesimal ev _ hl a)]
    apply Finset.sum_congr rfl
    intro i _
    have e : realify ev (L E x v) i a =
        g.g x (axis E i x) (leviCivita g (axis E a) x v) :=
      (hr i a).trans (realMatrix hk he ed (fun j => leviCivita g (fun y => E.b y j) x v)
        (pairD hk he v) _ _)
    rw [e]

theorem exteriorDerivative : Specs.IndexGeometry.GEO12.D0110ExteriorDerivative.exteriorDerivative := by
  intro M _ A g hk W H h D _ _ T E _ _ B F O _ hO hvac hcl p V hV _ _ hp C v hw U ho hu s hs z hz hy
  let S := {t : Sec T.E // T.E.SectionOn U t}
  let u : S → X (2*A.n) → Fiber (2*A.n) W.rank :=
    fun t x => F (p x) (t.val (p x))
  let Q := fun i => R (even_two_mul A.n) (L E (p z) (v i z)) (C i z)
  let d := fun (t : S) i => F (p z) (covD T.K.D t.val (p z) (v i z)) -
    (Q i).mulVec (u t z)
  have alg (i) := algebra (W := W) E hk (hO (hp hz)) (v i z) (C i z)
  have base (t : S) (k : Fin W.rank) :
      ContDiffAt ℝ ∞ (fun x => u t x (∅,k)) z ∧
      ∀ i, d t i (∅,k) = pd i (fun x => u t x (∅,k)) z := by
    let b := fun x => T.part 0 t.val x 0
    have hb : W.SectionOn U b :=
      T.part_smooth ho t.property 0 U ho (Set.Subset.refl _) (fun _ => 0) (fun i => Fin.elim0 i)
    let w := fun x => B (p x) (b (p x))
    obtain ⟨sm,der⟩ := hw U ho hu b hb z hz hy
    have eq : (fun x => u t x (∅,k)) =ᶠ[𝓝 z] fun x => w x k := by
      filter_upwards [hV.mem_nhds hz] with x hx
      exact hvac _ (hp hx) _ k
    refine ⟨(contDiffAt_pi.mp sm k).congr_of_eventuallyEq eq, fun i => ?_⟩
    have ew : (fun l => u t z (∅,l)) = w z := funext (hvac _ (hp hz) _)
    unfold d Q
    rw [Pi.sub_apply,hvac _ (hp hz),ground T U ho t.val t.property _ hy,
      vacuum_mul _ _ _ (alg i).1,ew]
    change B (p z) (covD D b (p z) (v i z)) k - _ = _
    rw [der i,Pi.add_apply,add_sub_cancel_right]
    unfold pd
    rw [eq.fderiv_eq,fderiv_apply (sm.differentiableAt (by simp))]
    rfl
  have step (t : S) (a : Fin (2*A.n)) :
      ∃ w : S, (∀ᶠ x in 𝓝 z, u w x = (G W.rank a).mulVec (u t x)) ∧
        ∀ i, d w i = (G W.rank a).mulVec (d t i) := by
    have ha : VectorFieldOn M U (axis E a) :=
      (E.smooth _).mono (hu.trans hO)
    let w : S := ⟨_,T.K.smooth U ho (axis E a) t.val ha t.property⟩
    refine ⟨w,?_,fun i => ?_⟩
    · filter_upwards [hV.mem_nhds hz] with x hx
      exact hcl _ (hp hx) a _
    have eq : u w z = (G W.rank a).mulVec (u t z) := hcl _ (hp hz) a _
    unfold d
    rw [eq,show w.val = (fun y => T.K.c y (axis E a y) (t.val y)) from rfl,
      T.K.compatible U ho _ _ ha t.property _ hy,map_add,
      action_sum T E (hO (hp hz)) _ (hcl _ (hp hz)),hcl _ (hp hz) a]
    exact corrected _ _ _ ((alg i).2 a) _ _
  obtain ⟨sm,der⟩ := propagate u d z base step ⟨s,hs⟩
  exact ⟨sm,fun i => sub_eq_iff_eq_add.mp (der i)⟩

end IndexGeometry.GEO12.D0110ExteriorDerivative
