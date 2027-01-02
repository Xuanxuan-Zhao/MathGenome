import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110ExteriorFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KahlerLift
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Module

noncomputable section
namespace IndexGeometry.GEO12.D0110ExteriorFiber
open Geometry Forms Spin Kahler C0504.Direct.Local Getzler D01_10 SpinAction
open scoped Kronecker
open private flipAt signAt signInsert signFlip signSquare coeff twice memFlip entry
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
section
variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (C : Fin n → Module.End ℂ V) (P : V →ₗ[ℂ] (Fin r → ℂ))
  (sq : ∀ i u, C i (C i u) = -u)
  (anti : ∀ i j, i ≠ j → ∀ u, C i (C j u) = -C j (C i u))
  (vac : ∀ i u, P (C (second i) u) = (-Complex.I) • P (C (first i) u))

/-- Obtain a word coordinate from the vacuum by stripping one letter.
The insertion lemma below allows any choice of letter. -/
def row (J : Word n) : V →ₗ[ℂ] (Fin r → ℂ) :=
  if h : J.Nonempty then
    let i := h.choose
    (-signAt i (J.erase i)) • ((row (J.erase i)).comp (C (first i)))
  else P
termination_by J.card
decreasing_by exact Finset.card_erase_lt_of_mem h.choose_spec

@[simp] lemma emptyRow : row C P ∅ = P := by rw [row]; simp

include anti in
lemma insertRow (J : Word n) (i : Fin (n/2)) (hi : i ∉ J) (u : V) :
    row C P (insert i J) u = -signAt i J • row C P J (C (first i) u) := by
  induction J using Finset.strongInductionOn generalizing i u with
  | _ J ih =>
    have h := Finset.insert_nonempty i J
    let j := h.choose
    have hj : j ∈ insert i J := h.choose_spec
    rw [row, dite_eq_left h]
    change -signAt j ((insert i J).erase j) • row C P ((insert i J).erase j) (C (first j) u) = _
    rcases Finset.mem_insert.mp hj with e|hj
    · simp [e,hi]
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    let L := J.erase j
    have sub : L ⊂ J := Finset.erase_ssubset hj
    have a : i ∉ L := fun t => hi (Finset.mem_of_mem_erase t)
    have b : j ∉ L := Finset.notMem_erase _ _
    have eq : J = insert j L := (Finset.insert_erase hj).symm
    rw [Finset.erase_insert_of_ne ne.symm, signInsert j i _ a, ih L sub i a, eq, ih L sub j b,
      anti _ _ (show first i ≠ first j by simp [first,Fin.ext_iff]; omega),
      map_neg,signInsert _ _ _ b, smul_smul,smul_smul]
    rcases lt_or_gt_of_ne ne with e|e <;> simp [e,not_lt_of_ge e.le,mul_comm]

include anti sq in
lemma occupied (J : Word n) (i : Fin (n/2)) (hi : i ∉ J) (u : V) :
    row C P (insert i J) (C (first i) u) = signAt i J • row C P J u := by
  rw [insertRow C P anti J i hi,sq,map_neg,neg_smul,smul_neg,neg_neg]

include anti vac in
lemma oddEmpty (J : Word n) (i : Fin (n/2)) (hi : i ∉ J) (u : V) :
    row C P J (C (second i) u) = (-Complex.I) • row C P J (C (first i) u) := by
  induction J using Finset.induction_on generalizing u with
  | empty => rw [emptyRow,vac]
  | @insert j J hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    rw [insertRow C P anti J j hj,insertRow C P anti J j hj,
      anti _ _ (show first j ≠ second i by simp [first,second,Fin.ext_iff]; omega),
      anti (first j) (first i) (by simp [first,Fin.ext_iff]; omega),
      map_neg,map_neg,ih hi.2,smul_neg,smul_neg,smul_neg]
    rw [smul_comm (-Complex.I)]

include anti vac sq in
lemma oddFull (J : Word n) (i : Fin (n/2)) (hi : i ∉ J) (u : V) :
    row C P (insert i J) (C (second i) u) =
      Complex.I • row C P (insert i J) (C (first i) u) := by
  rw [insertRow C P anti J i hi,anti _ _ (show first i ≠ second i by
    simp [first,second,Fin.ext_iff]),map_neg,oddEmpty C P anti vac J i hi,
    sq,map_neg,occupied C P sq anti J i hi]
  simp only [neg_smul,smul_neg,neg_neg]
  rw [smul_comm]

def read : V →ₗ[ℂ] SupertraceDensity.Fiber n r :=
  LinearMap.pi fun p => (LinearMap.proj p.2).comp (row C P p.1)

lemma read_apply (u : V) (J : Word n) (k : Fin r) :
    read C P u (J,k) = row C P J u k := rfl

lemma tensorRow (R : Spin.Mat n) (z : SupertraceDensity.Fiber n r) (J : Word n) (k : Fin r) :
    (R ⊗ₖ (1 : Coef r)).mulVec z (J,k) = ∑ L, R J L * z (L,k) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite,ite_mul]

lemma genRow (a : Fin n) (i : Fin (n/2)) (ha : a.val / 2 = i.val)
    (z : SupertraceDensity.Fiber n r) (J : Word n) (k : Fin r) :
    (generator n a ⊗ₖ (1 : Coef r)).mulVec z (J,k) =
      coeff i (flipAt i J) a.val * z (flipAt i J,k) := by
  rw [tensorRow,generator,ite_eq_left (show a.val < 2*(n/2) by omega),
    Finset.sum_eq_single (flipAt i J)]
  · rw [entry _ i ha,twice,ite_eq_left rfl]
  · intro L _ e
    rw [entry _ i ha,ite_eq_right (show J ≠ flipAt i L by
      intro he; rw [he,twice] at e; contradiction),zero_mul]
  · simp

include anti in
lemma absent (J : Word n) (i : Fin (n/2)) (hi : i ∉ J) (u : V) :
    row C P J (C (first i) u) = -signAt i J • row C P (insert i J) u := by
  rw [insertRow C P anti J i hi,smul_smul,neg_mul_neg,signSquare,one_smul]

include anti sq vac in
lemma intertwine (even : Even n) (a : Fin n) (u : V) :
    read C P (C a u) = (generator n a ⊗ₖ (1 : Coef r)).mulVec (read C P u) := by
  obtain ⟨m,hm⟩ := even
  let i : Fin (n/2) := ⟨a.val/2,by omega⟩
  have ha : a.val / 2 = i.val := rfl
  funext ⟨J,k⟩
  rw [genRow a i ha,read_apply,read_apply,coeff,signFlip,ite_eq_right (lt_irrefl _)]
  simp only [memFlip,↓reduceIte]
  by_cases hj : i ∈ J
  · let L := J.erase i
    have hl : i ∉ L := Finset.notMem_erase _ _
    rw [flipAt,ite_eq_left hj,ite_eq_right (not_not.mpr hj)]
    change _ = (if a.val % 2 = 0 then (1:ℂ) else Complex.I) * signAt i J * row C P L u k
    rw [show J = insert i L from (Finset.insert_erase hj).symm, signInsert _ _ _ hl,
      ite_eq_right (lt_irrefl _)]
    split
    · rw [show a = first i by ext; simp [first]; omega,occupied C P sq anti _ _ hl]
      simp
    · rw [show a = second i by ext; simp [second]; omega,oddFull C P sq anti vac _ _ hl,
        occupied C P sq anti _ _ hl]
      simp [mul_assoc]
  · rw [flipAt,ite_eq_right hj,ite_eq_left hj]
    split
    · rw [show a = first i by ext; simp [first]; omega,absent C P anti _ _ hj]
      simp
    · rw [show a = second i by ext; simp [second]; omega,oddEmpty C P anti vac _ _ hj,
        absent C P anti _ _ hj]
      simp [mul_assoc]

include anti in
lemma gradeRows (G : Module.End ℂ V) (hg : ∀ u, P (G u) = P u)
    (ho : ∀ a u, C a (G u) = -G (C a u)) (u : V) (J : Word n) :
    row C P J (G u) = (-1 : ℂ)^J.card • row C P J u := by
  induction J using Finset.induction_on generalizing u with
  | empty => simp [hg]
  | @insert i J hi ih =>
    rw [insertRow C P anti _ _ hi,insertRow C P anti _ _ hi,ho,map_neg,ih,
      Finset.card_insert_of_notMem hi,pow_succ]
    simp [smul_smul,mul_comm]

lemma singleStep (J : Word n) (k : Fin r) (i : Fin (n/2)) (hi : i ∉ J) :
    (generator n (first i) ⊗ₖ (1 : Coef r)).mulVec (Pi.single (J,k) 1) =
      signAt i J • Pi.single (insert i J,k) 1 := by
  funext ⟨L,l⟩
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (J,k)]
  · rw [Pi.single_eq_same,mul_one,Matrix.kroneckerMap_apply,Matrix.one_apply,generator,
      ite_eq_left (show (first i).val < 2*(n/2) by simp [first]),
      entry _ i (by simp [first]),coeff,flipAt,ite_eq_right hi,ite_eq_right hi]
    by_cases e : L = insert i J <;> by_cases f : l = k <;>
      simp [first,e,f]
  · intro q _ hq
    rw [Pi.single_eq_of_ne hq,mul_zero]
  · simp

include anti vac in
lemma readPure (v : V) (hv : ∀ i, C (second i) v = Complex.I • C (first i) v)
    (J : Word n) (hj : J ≠ ∅) :
    row C P J v = 0 := by
  obtain ⟨i,hiJ⟩ := Finset.nonempty_iff_ne_empty.mpr hj
  let L := J.erase i
  have hi : i ∉ L := Finset.notMem_erase _ _
  rw [show J = insert i L from (Finset.insert_erase hiJ).symm,insertRow C P anti L i hi]
  have e := oddEmpty C P anti vac L i hi v
  rw [hv,map_smul,← sub_eq_zero,← sub_smul] at e
  rw [(smul_eq_zero.mp e).resolve_left (by
    intro he
    have := congrArg Complex.im he
    norm_num at this),smul_zero]
end
section
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  (T : CanonicalExterior A g h D) (E : Adapted A g) {y : M}
  (hy : y ∈ E.U) (B : W.fiber y ≃ₗ[ℂ] (Fin W.rank → ℂ))
  (hb : ∀ v w, h.h y v w = ∑ k, B v k * star (B w k))

def axes (y : M) (a : Fin (2*A.n)) := E.b y ((finCongr A.dimension).symm a)
def act (y : M) (a : Fin (2*A.n)) := T.K.c y (axes E y a)
def base : T.E.fiber y →ₗ[ℂ] (Fin W.rank → ℂ) where
  toFun u := B ((T.identify y u 0).val 0)
  map_add' u v := by rw [map_add]; exact map_add B _ _
  map_smul' c v := by rw [map_smul]; exact map_smul B _ _

lemma base_eq (u : T.E.fiber y) :
    base T B u = B (Total.component 0 y (T.identify y u) 0) := by
  simp only [Total.component,dite_eq_left (Nat.zero_lt_succ A.n)]
  rfl

include hy in
lemma axes_inner (i j : Fin (2*A.n)) :
    g.g y (axes E y i) (axes E y j) = if i = j then 1 else 0 := by
  have e : ∀ a b, g.g y (E.b y a) (E.b y b) = if a = b then 1 else 0 :=
    fun a b => congrArg (fun R : Rotation M.dim => R a b) (E.onb y hy)
  simp [axes,e]

include hy in
lemma actSq (i : Fin (2*A.n)) (u : T.E.fiber y) :
    act T E y i (act T E y i u) = -u := by
  have e := DFunLike.congr_fun (T.K.clifford y (axes E y i) (axes E y i)) u
  rw [axes_inner E hy,ite_eq_left rfl] at e
  apply (smul_right_injective (T.E.fiber y) (show (2:ℂ) ≠ 0 by norm_num))
  simpa [act,two_smul] using e

include hy in
lemma actAnti (i j : Fin (2*A.n)) (hij : i ≠ j) (u : T.E.fiber y) :
    act T E y i (act T E y j u) = -act T E y j (act T E y i u) := by
  have e := DFunLike.congr_fun (T.K.clifford y (axes E y i) (axes E y j)) u
  rw [axes_inner E hy,ite_eq_right hij] at e
  apply eq_neg_of_add_eq_zero_left
  simpa [act] using e

include hy in
lemma axes_pair (i : Fin (2*A.n/2)) :
    axes E y (second i) = complexStructure A y (axes E y (first i)) := by
  let j : Idx M := ⟨i.val,by rw [A.dimension]; exact i.isLt⟩
  exact E.pair y hy j

include hy in
lemma baseOdd (i : Fin (2*A.n/2)) (u : T.E.fiber y) :
    base T B (act T E y (second i) u) = (-Complex.I) • base T B (act T E y (first i) u) := by
  let v := Matrix.vecCons (axes E y (first i)) (0 : Fin 0 → Tangent M y)
  have h1 : 1 < A.n+1 := by have := i.isLt; omega
  have he := (T.identify y u ⟨1,h1⟩).property v 0
  have eq : Function.update v 0 (complexStructure A y (v 0)) =
      Matrix.vecCons (axes E y (second i)) (0 : Fin 0 → Tangent M y) := by
    funext l
    fin_cases l
    simp [v,axes_pair E hy]
  rw [eq] at he
  rw [base_eq,base_eq,act,act,T.action,T.action,← map_smul]
  simp only [Total.create,zero_sub,Total.component,dite_eq_left h1,id,he]
  rw [smul_neg,smul_neg,smul_neg,smul_comm]

def pureZero (w : W.fiber y) : T.E.fiber y := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber y)
  exact (T.identify y).symm (Pi.single 0
    ⟨AlternatingMap.constOfIsEmpty ℝ _ (Fin 0) w,fun _ i => Fin.elim0 i⟩)

lemma pureBase (w : W.fiber y) : base T B (pureZero T w) = B w := by
  change B ((T.identify y _ 0).val 0) = _
  simp only [pureZero,LinearEquiv.apply_symm_apply,Pi.single_eq_same]
  rfl

include hy hb in
lemma pureMetric (w : W.fiber y) (u : T.E.fiber y) :
    T.K.h.h y (pureZero T w) u = ∑ k, B w k * star (base T B u k) := by
  rw [T.metric y _ (E.onb y hy), Total.pair,Finset.sum_eq_single (0 : Fin (A.n+1))]
  · simp only [pureZero,LinearEquiv.apply_symm_apply,Pi.single_eq_same,Fin.val_zero,
      Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,Fintype.sum_unique]
    rw [show E.b y ∘ (default : Fin 0 → Fin M.dim) = 0 from Subsingleton.elim _ _]
    exact hb w _
  · intro j _ hj
    have hz (t : W.fiber y) : h.h y 0 t = 0 := by simp [hb]
    simp [pureZero,Pi.single_eq_of_ne hj,hz]
  · simp

/-- The kernel is Clifford invariant. The action formula then recovers each
component of a kernel vector from components of strictly lower degree. -/
lemma kernelZero (L : T.E.fiber y →ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank)
    (l0 : ∀ u k, L u (∅,k) = base T B u k)
    (lc : ∀ a u, L (act T E y a u) = (generator (2*A.n) a ⊗ₖ (1 : Coef W.rank)).mulVec (L u)) :
    Function.Injective L := by
  have stable (u) (hu : L u = 0) (p : Tangent M y) : L (T.K.c y p u) = 0 := by
    have hz (i : Fin M.dim) : L (T.K.c y (E.b y i) u) = 0 := by
      simpa [act,axes,hu] using lc ((finCongr A.dimension) i) u
    rw [← (E.b y).sum_repr p, map_sum, LinearMap.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, LinearMap.smul_apply]
    let := Module.restrictScalars ℝ ℂ (T.E.fiber y)
    change (L.restrictScalars ℝ) (_ • _) = _
    rw [map_smul]
    simp [hz]
  have all (q : ℕ) (u) (hu : L u = 0) (v : Fin q → Tangent M y) :
      Total.component q y (T.identify y u) v = 0 := by
    induction q using Nat.strong_induction_on generalizing u with
    | h q ih =>
      cases q with
      | zero =>
        rw [Subsingleton.elim v 0]
        apply B.injective
        rw [← base_eq,map_zero]
        funext k
        rw [← l0,hu]; rfl
      | succ q =>
        have eq := T.action y (v 0) u q (Fin.tail v)
        rw [ih q (by omega) _ (stable u hu _) _,show Matrix.vecCons (v 0) (Fin.tail v) = v by
              funext i; cases i using Fin.cases <;> rfl] at eq
        have ec : Total.create g y (v 0) (T.identify y u) q (Fin.tail v) = 0 := by
          cases q with
          | zero => rfl
          | succ j =>
            simp only [Total.create,ih j (by omega) u hu,id,smul_zero,Finset.sum_const_zero]
        have hn : C0504.root ≠ 0 := by unfold C0504.root; exact Complex.ofReal_ne_zero.mpr (by positivity)
        rw [ec,zero_sub,id,smul_neg,eq_neg_iff_add_eq_zero,zero_add] at eq
        exact (smul_eq_zero.mp eq).resolve_left hn
  apply (injective_iff_map_eq_zero L).mpr
  intro u hu
  apply (T.identify y).injective
  rw [map_zero]
  funext j
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  have eq := all j.val u hu v
  simp only [Total.component,dite_eq_left j.isLt] at eq
  exact eq

include hy hb in
lemma pureOdd (i : Fin (2*A.n/2)) (w : W.fiber y) :
    act T E y (second i) (pureZero T w) = Complex.I • act T E y (first i) (pureZero T w) := by
  have ext (a b : T.E.fiber y) (e : ∀ u, T.K.h.h y a u = T.K.h.h y b u) : a = b := by
    by_contra hne
    have hp := T.K.h.positive y (a-b) (sub_ne_zero.mpr hne)
    rw [sub_eq_add_neg, T.K.h.add,← neg_one_smul ℂ b,T.K.h.linear,e] at hp
    simp at hp
  apply ext
  intro u
  rw [T.K.h.linear,act,act,T.K.skew,T.K.skew,pureMetric T E hy B hb,pureMetric T E hy B hb]
  have e := baseOdd T E hy B i u
  unfold act at e
  rw [e,mul_neg,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_left_comm]

abbrev coords := read (act T E y) (base T B)

include hy in
lemma coordAct (a : Fin (2*A.n)) (u : T.E.fiber y) :
    coords T E B (act T E y a u) =
      (generator (2*A.n) a ⊗ₖ (1 : Coef W.rank)).mulVec (coords T E B u) :=
  intertwine _ _ (actSq T E hy) (actAnti T E hy) (baseOdd T E hy B) (even_two_mul _) a u

lemma coordBase (u : T.E.fiber y) (k : Fin W.rank) :
    coords T E B u (∅,k) = base T B u k := by rw [coords,read_apply,emptyRow]

include hy hb in
/-- Lift each standard basis vector while computing its pairing against all inputs. -/
lemma column (J : Word (2*A.n)) (k : Fin W.rank) :
    ∃ v, coords T E B v = Pi.single (J,k) 1 ∧
      ∀ u, T.K.h.h y v u = star (coords T E B u (J,k)) := by
  induction J using Finset.induction_on with
  | empty =>
    let w := B.symm (Pi.single k 1)
    have ew : B w = Pi.single k 1 := B.apply_symm_apply _
    refine ⟨pureZero T w,?_,?_⟩
    · funext ⟨J,l⟩
      by_cases e : J = ∅
      · subst J
        rw [coordBase,pureBase,ew]
        simp [Pi.single_apply]
      · rw [coords,read_apply,readPure _ _ (actAnti T E hy) (baseOdd T E hy B) _
          (fun i => pureOdd T E hy B hb i w) J e]
        simp [e]
    · intro u
      rw [pureMetric T E hy B hb,ew,coordBase,Finset.sum_eq_single k]
      · simp
      · intro l _ hl; rw [Pi.single_eq_of_ne hl,zero_mul]
      · simp
  | @insert i J hi ih =>
    obtain ⟨v,hv,hp⟩ := ih
    refine ⟨signAt i J • act T E y (first i) v,?_,?_⟩
    · rw [map_smul,coordAct T E hy,hv,singleStep J k i hi,smul_smul,signSquare,one_smul]
    · intro u
      have e : T.K.h.h y (act T E y (first i) v) u =
          -T.K.h.h y v (act T E y (first i) u) := T.K.skew _ _ _ _
      rw [T.K.h.linear,e,hp,coords,read_apply,read_apply,insertRow _ _ (actAnti T E hy) J i hi]
      simp [signAt]

include hy hb in
lemma basisResult :
    Function.Bijective (coords T E B) ∧
    ∀ v w, T.K.h.h y v w = ∑ i, coords T E B v i * star (coords T E B w i) := by
  let L := coords T E B
  have inj := kernelZero T E B L (coordBase T E B) (coordAct T E hy B)
  have col (p : Word (2*A.n) × Fin W.rank) :
      ∃ v, L v = Pi.single p 1 ∧ ∀ u, T.K.h.h y v u = star (L u p) :=
    column T E hy B hb p.1 p.2
  choose v hv hp using col
  let build := fun z : SupertraceDensity.Fiber (2*A.n) W.rank => ∑ i, z i • v i
  have right (z) : L (build z) = z := by
    simp only [build,map_sum,map_smul,hv]
    funext p
    rw [Finset.sum_apply,Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [hq.symm]
    · simp
  refine ⟨⟨inj, fun z => ⟨build z,right z⟩⟩,?_⟩
  intro a b
  let f : T.E.fiber y →ₗ[ℂ] ℂ :=
    { toFun := fun u => T.K.h.h y u b
      map_add' := fun u v => T.K.h.add y u v b
      map_smul' := fun c u => T.K.h.linear y c u b }
  change f a = ∑ i, L a i * star (L b i)
  conv => lhs; rw [← inj (right (L a))]
  have ev (i) : f (v i) = star (L b i) := hp i b
  simp only [build,map_sum,map_smul,ev,smul_eq_mul]

include hy in
lemma coordGrade (u : T.E.fiber y) :
    coords T E B (T.G.gamma y u) =
      (volumeMatrix (2*A.n) ⊗ₖ (1 : Coef W.rank)).mulVec (coords T E B u) := by
  have hg (v) : base T B (T.G.gamma y v) = base T B v := by
    change B ((T.identify y (T.G.gamma y v) 0).val 0) = _
    rw [T.parity,show (-1:ℂ)^(0 : Fin (A.n+1)).val = 1 from pow_zero _,one_smul]
    rfl
  have ho (a v) : act T E y a (T.G.gamma y v) = -T.G.gamma y (act T E y a v) := by
    have e := DFunLike.congr_fun (T.G.odd y (axes E y a)) v
    change T.G.gamma y (act T E y a v) = -act T E y a (T.G.gamma y v) at e
    rw [e,neg_neg]
  funext ⟨J,k⟩
  rw [tensorRow,KahlerLift.parity _ (even_two_mul _),coords,read_apply,
    gradeRows _ _ (actAnti T E hy) _ hg ho]
  simp [Matrix.diagonal_apply,ite_mul,read_apply]

end

theorem exteriorFiber : Specs.IndexGeometry.GEO12.D0110ExteriorFiber.exteriorFiber := by
  intro M _ A g _ W H h D _ _ T E _ _ y hy B hb
  obtain ⟨hbij,hmet⟩ := basisResult T E hy B hb
  refine ⟨LinearEquiv.ofBijective _ hbij,?_,coordAct T E hy B,hmet,coordGrade T E hy B⟩
  intro u k
  exact (coordBase T E B u k).trans (congrFun (base_eq T B u) k)

end IndexGeometry.GEO12.D0110ExteriorFiber
