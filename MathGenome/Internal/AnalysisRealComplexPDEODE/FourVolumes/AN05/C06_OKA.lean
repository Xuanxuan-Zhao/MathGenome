import Mathlib.Algebra.Polynomial.Lifts
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.OkaReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GoodDirection
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_PREPARATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS

noncomputable section
open Filter Topology Polynomial
universe u
namespace FourVolumes.AN05.Oka
open scoped Classical
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

variable {n r m : ℕ}
def RepresentsAt (b : Cn n → Rn n) (f : Cn n → ℂ) :=
  ∀ᶠ x in 𝓝 (0 : Cn n), (b x).val = (fun z => f (z+x) : Germ (𝓝 (0 : Cn n)) ℂ)

/-- Families of centered stalk elements represented near zero by one holomorphic germ.
Only values near zero matter. The representative is holomorphic there by membership at zero. -/
def families (n : ℕ) : Subring (Cn n → Rn n) where
  carrier := {b | ∃ f, RepresentsAt b f}
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1,Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro b c ⟨f,h⟩ ⟨g,k⟩
    refine ⟨f+g,?_⟩
    unfold RepresentsAt at *
    filter_upwards [h,k] with x e d
    change (b x).val + (c x).val = _
    rw [e,d]; rfl
  mul_mem' := by
    rintro b c ⟨f,h⟩ ⟨g,k⟩
    refine ⟨f*g,?_⟩
    unfold RepresentsAt at *
    filter_upwards [h,k] with x e d
    change (b x).val * (c x).val = _
    rw [e,d]; rfl
  neg_mem' := by
    rintro b ⟨f,h⟩
    refine ⟨-f,?_⟩
    unfold RepresentsAt at *
    filter_upwards [h] with x e
    change -(b x).val = _
    rw [e]; rfl

abbrev A (n : ℕ) := ↥(families n)
def ev (x : Cn n) : A n →+* Rn n :=
  (Pi.evalRingHom _ x).comp (families n).subtype

lemma spread (b : A n) (f : Cn n → ℂ)
    (h : (ev 0 b).val = (f : Germ (𝓝 (0 : Cn n)) ℂ)) :
    RepresentsAt b.val f := by
  obtain ⟨g,hg⟩ := b.property
  have h0 := hg.self_of_nhds
  simp only [add_zero] at h0
  have eq := Germ.coe_eq.mp (h0.symm.trans h)
  unfold RepresentsAt at *
  filter_upwards [hg,eventually_eventually_nhds.mpr eq] with x e d
  rw [e]
  apply Germ.coe_eq.mpr
  exact (show Tendsto (fun z => z+x) (𝓝 0) (𝓝 x) by
    simpa using! (continuous_id.add (continuous_const (y := x))).tendsto (0 : Cn n)).eventually d

lemma propagate {b c : A n} (h : ev 0 b = ev 0 c) :
    ∀ᶠ x in 𝓝 (0 : Cn n), ev x b = ev x c := by
  obtain ⟨f,_,hf⟩ := (ev 0 c).property
  filter_upwards [spread b f (by rw [h,hf]),spread c f hf.symm] with x e d
  exact Subtype.ext (e.trans d.symm)

lemma ev_surj : Function.Surjective (ev (0 : Cn n)) := by
  rintro ⟨_,f,⟨V,o,h,H⟩,rfl⟩
  let b := fun x => if hx : x ∈ V then translateGerm x 0 (ambientGerm f o H x hx) else 0
  have E (x) (hx : x ∈ V) : (b x).val = (fun z => f (z+x) : Germ (𝓝 (0 : Cn n)) ℂ) := by
    simp only [b,dite_eq_left hx]
    change (fun z => f (z-0+x) : Germ (𝓝 (0 : Cn n)) ℂ) = _
    simp
  exact ⟨⟨b,f,(o.eventually_mem h).mono E⟩,Subtype.ext (by simpa using! E 0 h)⟩

def lift (g : Rn n) := ev_surj g |>.choose
@[simp] lemma ev_lift (g : Rn n) : ev 0 (lift g) = g := (ev_surj g).choose_spec

variable {I J : Type} [Fintype I]
/-- The displayed columns solve the system and span every solution at each nearby point. -/
def Gen (P : Cn n → (I → Rn n) → Prop) :=
  ∃ (m : ℕ) (B : Fin m → I → A n), ∀ᶠ x in 𝓝 (0 : Cn n),
    (∀ j, P x (fun i => ev x (B j i))) ∧
    ∀ v, P x v → ∃ c : Fin m → Rn n, ∀ i, v i = ∑ j, c j * ev x (B j i)

def Rows (n : ℕ) := ∀ (r : ℕ) (f : Fin r → A n),
  Gen (fun x v => ∑ i, ev x (f i) * v i = 0)

lemma freeGen (I : Type) [Fintype I] : Gen (n := n) (fun _ (_ : I → Rn n) => True) := by
  let e := Fintype.equivFin I
  refine ⟨_,fun j i => if j = e i then 1 else 0,Eventually.of_forall fun x => ⟨fun _ => trivial,
    fun v _ => ⟨v ∘ e.symm,fun i => ?_⟩⟩⟩
  simp [apply_ite (ev x)]

/-- Impose one further scalar equation on the generators of the preceding system. -/
lemma systems (ih : Rows n) (f : J → I → A n) (s : Finset J) :
    Gen (fun x v => ∀ j ∈ s, ∑ i, ev x (f j i) * v i = 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using freeGen (n := n) I
  | @insert j s _ ind =>
    obtain ⟨m,B,hB⟩ := ind
    obtain ⟨p,C,hC⟩ := ih m (fun k => ∑ i, f j i * B k i)
    refine ⟨p,fun l i => ∑ k, C l k * B k i,?_⟩
    filter_upwards [hB,hC] with x b c
    have E (a : J) (v : Fin m → Rn n) :
        ∑ i, ev x (f a i) * (∑ k, v k * ev x (B k i)) =
        ∑ k, ev x (∑ i, f a i * B k i) * v k := by
      simp only [map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    constructor
    · intro l a ha
      simp only [map_sum,map_mul,E]
      rcases Finset.mem_insert.mp ha with rfl|h
      · simpa only [map_sum,map_mul] using c.1 l
      · simp only [show ∀ k, ∑ i, ev x (f a i) * ev x (B k i) = 0 from
          fun k => b.1 k a h,zero_mul,Finset.sum_const_zero]
    · intro v hv
      obtain ⟨d,hd⟩ := b.2 v (fun a h => hv a (Finset.mem_insert_of_mem h))
      have H := hv j (Finset.mem_insert_self _ _)
      simp only [hd,E] at H
      obtain ⟨w,hw⟩ := c.2 d H
      refine ⟨w,fun i => ?_⟩
      simp only [hd,hw,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]


lemma polySystems (ih : Rows n) (P : I → (A n)[X]) :
    Gen (fun x v => ∑ i, C (v i) * (P i).map (ev x) = 0) := by
  let s := Finset.univ.biUnion fun i => (P i).support
  have e (x : Cn n) (v : I → Rn n) :
      (∑ i, C (v i) * (P i).map (ev x) = 0) ↔
      ∀ j ∈ s, ∑ i, ev x ((P i).coeff j) * v i = 0 := by
    rw [Polynomial.ext_iff]
    simp only [finsetSum_coeff,coeff_C_mul,coeff_map,coeff_zero,mul_comm (v _)]
    refine ⟨fun h j _ => h j,fun h j => ?_⟩
    by_cases hj : j ∈ s
    · exact h j hj
    apply Finset.sum_eq_zero
    intro i hi
    have z : (P i).coeff j = 0 := by
      by_contra hz
      exact hj (Finset.mem_biUnion.mpr ⟨i,hi,mem_support_iff.mpr hz⟩)
    simp [z]
  simp_rw [e]
  exact systems ih (fun j i => (P i).coeff j) s

def base (x : Cn (n+1)) : Cn n := fun i => x i.castSucc
def up (b : A n) : A (n+1) := by
  refine ⟨fun x => adjoinLast n (ev (base x) b),?_⟩
  obtain ⟨f,h⟩ := b.property
  refine ⟨f ∘ base,?_⟩
  have t : Tendsto (@base n) (𝓝 0) (𝓝 0) := (show Continuous (@base n) by
    unfold base; fun_prop).tendsto 0
  filter_upwards [t.eventually h] with x e
  change (b.val (base x)).val.compTendsto (@base n) t = _
  rw [e]
  rfl

def constRn (n : ℕ) (c : ℂ) : Rn n :=
  ⟨(fun _ : Cn n => c : Germ (𝓝 (0 : Cn n)) ℂ),fun _ => c,⟨Set.univ,isOpen_univ,Set.mem_univ _,
    (holomorphicIff isOpen_univ).mpr (by fun_prop)⟩,rfl⟩

def lastVar (n : ℕ) : A (n+1) := by
  refine ⟨fun x => coordinateGerm (Fin.last n) + adjoinLast n (constRn n (x (Fin.last n))),
    fun x => x (Fin.last n),Eventually.of_forall fun x => ?_⟩
  rfl

def W (x : Cn (n+1)) : (Rn n)[X] →+* Rn (n+1) :=
  (evalLast n).comp (taylorAlgHom (constRn n (x (Fin.last n)))).toRingHom

@[simp] lemma WC (x : Cn (n+1)) (a : Rn n) : W x (C a) = adjoinLast n a := by
  simp [W,evalLast]

lemma evalSpread (P : (A n)[X]) :
    ∃ b : A (n+1), ∀ x, ev x b = W x (P.map (ev (base x))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,h⟩ := hp
    obtain ⟨b,k⟩ := hq
    exact ⟨a+b,fun x => by simp [h,k]⟩
  | monomial i a =>
    refine ⟨up a * lastVar n ^ i,fun x => ?_⟩
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,map_mul,map_pow,WC]
    have t : W x X = ev x (lastVar n) := by
      simp [W,evalLast,taylor_X]
      rfl
    rw [t]
    rfl



/-- Use the coefficients of the polynomial identity as a finite system on the base.
Evaluate the resulting polynomial tuples at the translated last variable upstairs. -/
lemma bounded (ih : Rows n) (P : I → (A n)[X]) (d : ℕ) :
    ∃ (m : ℕ) (B : Fin m → I → A (n+1)), ∀ᶠ x in 𝓝 (0 : Cn (n+1)),
      (∀ j, ∑ i, W x ((P i).map (ev (base x))) * ev x (B j i) = 0) ∧
      ∀ v : I → (Rn n)[X], (∀ i, (v i).degree < (d : WithBot ℕ)) →
        ∑ i, (P i).map (ev (base x)) * v i = 0 →
        ∃ c : Fin m → Rn (n+1), ∀ i, W x (v i) = ∑ j, c j * ev x (B j i) := by
  let Q := fun a : I × Fin (d+1) => P a.1 * X ^ a.2.val
  obtain ⟨m,b,h⟩ := polySystems ih Q
  let R := fun j i => ∑ k : Fin (d+1), C (b j (i,k)) * X ^ k.val
  choose B hB using fun j i => evalSpread (R j i)
  have t : Tendsto (@base n) (𝓝 0) (𝓝 0) := (show Continuous (@base n) by
    unfold base; fun_prop).tendsto 0
  refine ⟨m,B,?_⟩
  filter_upwards [t.eventually h] with x hx
  let e := ev (base x)
  have E (v : I × Fin (d+1) → Rn n) :
      ∑ a, C (v a) * (Q a).map e =
      ∑ i, (P i).map e * (∑ k : Fin (d+1), C (v (i,k)) * X ^ k.val) := by
    rw [Fintype.sum_prod_type]
    simp only [Q,Polynomial.map_mul,Polynomial.map_pow,map_X,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro j
    have k := (E _).symm.trans (hx.1 j)
    simpa only [hB,R,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      _root_.map_sum,_root_.map_mul,_root_.map_zero,e] using congrArg (W x) k
  intro v hd hv
  let a := fun z : I × Fin (d+1) => (v z.1).coeff z.2.val
  have V (i : I) : ∑ k : Fin (d+1), C (a (i,k)) * X ^ k.val = v i := by
    unfold a
    rw [Fin.sum_univ_eq_sum_range (fun k => C ((v i).coeff k) * X ^ k)]
    exact ((v i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le
      (natDegree_le_of_degree_le (hd i).le))).symm
  obtain ⟨c,hc⟩ := hx.2 a (by rw [E]; simp_rw [V]; exact hv)
  refine ⟨fun j => adjoinLast n (c j),fun i => ?_⟩
  rw [← V i]
  simp only [hB,R,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
    _root_.map_sum,_root_.map_mul,WC,hc,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]


/-- Combine bounded polynomial solutions with the elementary two-column relations. -/
lemma prepared (ih : Rows n) (P : Option (Fin r) → (A n)[X])
    (hm : ∀ i, (P i).Monic) (hd : ∀ i, (P i).natDegree = (P none).natDegree) :
    Gen (fun x v => ∑ i, W x ((P i).map (ev (base x))) * v i = 0) := by
  let d := (P none).natDegree
  obtain ⟨m,B,hB⟩ := bounded ih P d
  choose f hf using fun i => evalSpread (P i)
  let T : Fin r → Option (Fin r) → A (n+1) := fun j =>
    fun a => Option.elim a (-(f (some j))) (fun i => if j = i then f none else 0)
  refine ⟨r+m,Fin.append T B,?_⟩
  filter_upwards [hB] with x h
  let p := fun i => (P i).map (ev (base x))
  constructor
  · intro j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fintype.sum_option]
      simp [T,apply_ite (ev x),hf,mul_comm]
    | right j =>
      rw [Fin.append_right]
      exact h.1 j
  intro v hv
  rw [Fintype.sum_option,add_comm (_ * _) ] at hv
  have deg (i) : (p i).natDegree = d := ((hm i).natDegree_map _).trans (hd i)
  obtain ⟨c,u,b,a,_,hb,ha,rel,g,k⟩ := okaReduction (constRn n (x (Fin.last n)))
    (fun i => p (some i)) (p none) ((hm none).map _)
    (fun i => ⟨(hm _).map _,by rw [deg,deg]⟩) (fun i => v (some i)) (v none) hv
  let w : Option (Fin r) → (Rn n)[X] := fun i => i.elim a b
  obtain ⟨l,hl⟩ := h.2 w (by
    intro i; rw [← deg none]; cases i with
    | none => exact ha
    | some i => exact hb i) (by rw [Fintype.sum_option,add_comm (_ * _)];exact rel)
  refine ⟨Fin.append c (fun j => u * l j),fun i => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,mul_assoc,← Finset.mul_sum,← hl]
  cases i with
  | none =>
    simp only [T,Option.elim_none,map_neg,hf,mul_neg,Finset.sum_neg_distrib]
    simp_rw [mul_comm (c _)]
    exact k
  | some i =>
    simp [T,apply_ite (ev x),hf,mul_comm (c i)]
    exact g i


def Row (f : Fin r → A n) := Gen (fun x v => ∑ i, ev x (f i) * v i = 0)

/-- Adjoin a redundant column and add multiples of it to the other columns.
The map back to the original relations has a section obtained by subtracting those multiples. -/
lemma pivot (f : Fin r → A n) (j : Fin r) (u : A n) (q : Fin r → A n)
    (G : Option (Fin r) → A n)
    (h : ev 0 (G none) = ev 0 (f j * u))
    (k : ∀ i, ev 0 (G (some i)) = ev 0 (f i + G none * q i))
    (gen : Gen (fun x v => ∑ i, ev x (G i) * v i = 0)) : Row f := by
  obtain ⟨m,B,hB⟩ := gen
  let w := fun l => u * (B l none + ∑ i, q i * B l (some i))
  refine ⟨m,fun l i => B l (some i) + if i = j then w l else 0,?_⟩
  filter_upwards [hB,propagate h,eventually_all.mpr fun i => propagate (k i)] with x b a z
  rw [map_mul] at a
  have E (v : Option (Fin r) → Rn n) :
      ∑ i, ev x (G i) * v i =
      (∑ i, ev x (f i) * v (some i)) + ev x (f j) *
        (ev x u * (v none + ∑ i, ev x (q i) * v (some i))) := by
    rw [Fintype.sum_option]
    simp only [z,map_add,map_mul,a,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    ring
  constructor
  · intro l
    have H := b.1 l
    rw [E] at H
    simpa [apply_ite (ev x),mul_add,Finset.sum_add_distrib,w] using H
  intro v hv
  let t := fun i : Option (Fin r) => i.elim (-(∑ i, ev x (q i) * v i)) v
  have ht : t none + ∑ i, ev x (q i) * t (some i) = 0 := neg_add_cancel _
  obtain ⟨c,hc⟩ := b.2 t (by rw [E,ht,mul_zero,mul_zero,add_zero];exact hv)
  have hw : ∑ l, c l * ev x (w l) = 0 := by
    simp only [hc,Finset.mul_sum] at ht
    rw [Finset.sum_comm (f := fun i l => ev x (q i) * (c l * ev x (B l (some i))))] at ht
    simp only [w,map_mul,map_add,map_sum]
    rw [show (∑ l, c l * (ev x u * (ev x (B l none) + ∑ i, ev x (q i) * ev x (B l (some i))))) =
      ev x u * (∑ l, c l * ev x (B l none) + ∑ l, ∑ i, ev x (q i) * (c l * ev x (B l (some i)))) from by
        simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
        simp only [mul_left_comm (c _) (ev x u),mul_left_comm (c _) (ev x (q _))],ht,mul_zero]
  refine ⟨c,fun i => ?_⟩
  by_cases he : i = j
  · simp only [ite_eq_left he,map_add,mul_add,Finset.sum_add_distrib,hw,add_zero]
    exact hc (some i)
  · simp only [ite_eq_right he,add_zero]
    exact hc (some i)

lemma pivotUnit (f : Fin r → A n) (j : Fin r) (hj : IsUnit (ev 0 (f j))) : Row f := by
  obtain ⟨a,ha⟩ := hj
  let u := lift (↑a⁻¹ : Rn n)
  have h : ev 0 (1 : A n) = ev 0 (f j * u) := by simp [u,← ha]
  apply pivot f j u (fun i => -f i) (fun i => i.elim 1 (fun _ => 0)) h (by simp)
  refine ⟨r,fun k i => i.elim 0 (fun l => if k = l then 1 else 0),Eventually.of_forall fun x => ?_⟩
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,map_one,map_zero,one_mul,
    zero_mul,Finset.sum_const_zero,add_zero]
  refine ⟨fun _ => trivial,fun v hv => ⟨fun i => v (some i),fun i => ?_⟩⟩
  cases i <;> simp [apply_ite (ev x),hv]


/-- Prepare a single pivot H and divide every entry by the original pivot.
Adding H to each remainder gives monic columns of the same degree, even for zero entries. -/
lemma regularRow (ih : Rows n) (f : Fin r → A (n+1)) (j : Fin r) {d : ℕ}
    (hd : 1 ≤ d) (hj : RegularInLast (ev 0 (f j)) d) : Row f := by
  obtain ⟨⟨⟨u,H⟩,⟨hu,⟨hm,he,_⟩,eq⟩,_⟩,div⟩ := weierstrassPreparation _ hd hj
  dsimp only at hu hm he eq
  obtain ⟨a,rfl⟩ := hu
  choose qr hqr using fun i => (div (ev 0 (f i))).exists
  have lt (i) : (qr i).2.degree < H.degree := by
    rw [degree_eq_natDegree hm.ne_zero,he];exact (hqr i).1
  let p := fun i : Option (Fin r) => i.elim H (fun k => H + (qr k).2)
  have mon (i) : (p i).Monic := by
    cases i with
    | none => exact hm
    | some i => exact hm.add_of_left (lt i)
  choose P hP deg m using fun i => lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := ev 0) (p i)).mpr fun _ => ev_surj _) (mon i)
  have D (i) : (P i).natDegree = (P none).natDegree := by
    rw [deg,deg]
    cases i with
    | none => rfl
    | some i => exact natDegree_add_eq_left_of_degree_lt (lt i)
  choose G hG using fun i => evalSpread (P i)
  have z (i) : ev 0 (G i) = evalLast n (p i) := by
    rw [hG]
    change W 0 ((P i).map (ev 0)) = _
    rw [hP]
    change evalLast n (taylor (constRn n 0) _) = _
    rw [show constRn n 0 = 0 from rfl,taylor_zero]
  apply pivot f j (lift (↑a⁻¹)) (fun i => lift (1 - ↑a * (qr i).1)) G
  · rw [z,map_mul,ev_lift,eq,mul_comm (a : Rn (n+1)),mul_assoc,Units.mul_inv, mul_one]
    rfl
  · intro i
    rw [z,map_add,map_mul,ev_lift,z,(hqr i).2,eq]
    simp only [p,Option.elim_some,Option.elim_none,map_add]
    ring
  · simp_rw [hG]
    exact prepared ih P m D


lemma transform (L : Cn n ≃L[ℂ] Cn n) :
    ∃ e : Rn n ≃+* Rn n, (∀ (u : Rn n) (f : Cn n → ℂ), (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val → (e u).val = (f ∘ L : Germ (𝓝 (0 : Cn n)) ℂ)) ∧ ∀ (b : A n), ∃ c : A n, ∀ x, ev x c = e (ev (L x) b) := by
  obtain ⟨e,he⟩ := germChange L L.symm Set.univ Set.univ
    ((holomorphicMapIff isOpen_univ).mpr L.differentiable.differentiableOn)
    ((holomorphicMapIff isOpen_univ).mpr L.symm.differentiable.differentiableOn)
    (Set.mem_univ _) (Set.mem_univ _) (map_zero _) (map_zero _)
    (Eventually.of_forall L.symm_apply_apply) (Eventually.of_forall L.apply_symm_apply)
  refine ⟨e,he,fun b => ?_⟩
  obtain ⟨f,h⟩ := b.property
  have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  refine ⟨⟨fun x => e (ev (L x) b),f ∘ L,?_⟩,fun x => rfl⟩
  filter_upwards [t.eventually h] with x hx
  simpa only [Function.comp_def,map_add] using he (ev (L x) b) (fun z => f (z+L x)) hx.symm


lemma descend (L : Cn n ≃L[ℂ] Cn n) (e : Rn n ≃+* Rn n)
    (t : ∀ b : A n, ∃ c : A n, ∀ x, ev x c = e (ev (L x) b))
    (f g : Fin r → A n) (h : ∀ i x, ev x (g i) = e (ev (L x) (f i))) (H : Row g) :
    Row f := by
  obtain ⟨m,B,hB⟩ := H
  let D := fun j i => lift (e.symm (ev 0 (B j i)))
  have eq (j i) : ∀ᶠ x in 𝓝 0, e (ev (L x) (D j i)) = ev x (B j i) := by
    obtain ⟨b,hb⟩ := t (D j i)
    simp_rw [← hb]
    exact propagate (by simp [hb,D])
  refine ⟨m,D,?_⟩
  have T : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
  filter_upwards [T.eventually hB,T.eventually (eventually_all.mpr fun j =>
    eventually_all.mpr (eq j))] with x b d
  simp only [h,L.apply_symm_apply] at b d
  constructor
  · intro j
    apply e.injective
    simp only [map_sum,map_mul,d,map_zero]
    exact b.1 j
  intro v hv
  obtain ⟨w,hw⟩ := b.2 (fun i => e (v i)) (by simpa only [map_sum,map_mul,map_zero] using congrArg e hv)
  refine ⟨fun j => e.symm (w j),fun i => e.injective ?_⟩
  simp only [map_sum,map_mul,d,RingEquiv.apply_symm_apply,hw]

lemma orderZero {g : Rn (n+1)} (h : RegularInLast g 0) : IsUnit g := by
  obtain ⟨u,hu,e⟩ := h
  rw [pow_zero,one_mul] at e
  obtain ⟨f,_,hf⟩ := g.property
  rw [← hf] at e
  rw [germUnit]
  change Germ.value g.val ≠ 0
  rw [← hf]
  change Germ.value u.val ≠ 0 at hu
  rw [← e] at hu
  have z : (Fin.snoc (0 : Cn n) ((0 : Cn 1) 0) : Cn (n+1)) = 0 := by
    ext i; induction i using Fin.lastCases <;> simp
  change f (Fin.snoc (0 : Cn n) ((0 : Cn 1) 0)) ≠ 0 at hu
  rw [z] at hu
  exact hu

theorem rows (n : ℕ) : Rows n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r f
    by_cases Z : ∀ i, ev 0 (f i) = 0
    · obtain ⟨m,B,hB⟩ := freeGen (n := n) (Fin r)
      refine ⟨m,B,?_⟩
      filter_upwards [hB,eventually_all.mpr fun i => propagate (b := f i) (c := 0)
        (by rw [Z,map_zero])] with x b z
      simp only [z,map_zero,zero_mul,Finset.sum_const_zero]
      simpa using b
    push Not at Z
    obtain ⟨j,hj⟩ := Z
    cases n with
    | zero =>
      apply pivotUnit f j
      rw [germUnit]
      exact fun h => hj (germZeroDim.1 (h.trans (map_zero _).symm))
    | succ n =>
      obtain ⟨L,hL⟩ := goodDirection (fun _ : Unit => ev 0 (f j)) (fun _ => hj)
      obtain ⟨g,hg,d,hd⟩ := hL ()
      obtain ⟨e,he,t⟩ := transform L
      choose b hb using fun i => t (f i)
      apply descend L e t f b hb
      have E : ev 0 (b j) = g := by
        rw [hb,map_zero]
        obtain ⟨F,_,hF⟩ := (ev 0 (f j)).property
        apply Subtype.ext
        rw [he _ F hF,hg,← hF]
        simp only [zero_add]
        rfl
      rw [← E] at hd
      cases d with
      | zero => exact pivotUnit b j (orderZero hd)
      | succ d => exact regularRow (ih n (Nat.lt_succ_self _)) b j (Nat.succ_pos d) hd


open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf Operations
variable {X : TopCat.{u}} {R : Rings X} {U V D : Opens X} {x : X}

abbrev st (R : Rings X) (U : Opens X) (x : X) (h : x ∈ U) :
    Scalars R U →+* analyticStalk R x := (germ R.obj U x h).hom

lemma stRes (R : Rings X) (h : V ≤ U) (hx : x ∈ V) (s : Scalars R U) :
    st R V x hx (rs R h s) = st R U x (h hx) s :=
  germ_res_apply R.obj (homOfLE h) x hx s

lemma stComb (s : Vec R U r) (h : V ≤ U) (a : Vec R V r) (hx : x ∈ V) :
    st R V x hx (familyMap (reg R) s h a) =
      ∑ i, st R V x hx (a i) * st R U x (h hx) (s i) := by
  change st R V x hx (∑ i, a i * rs R h (s i)) = _
  simp only [map_sum,map_mul,stRes]

lemma stEq (s t : Vec R U r) (hx : x ∈ U)
    (H : ∀ i, st R U x hx (s i) = st R U x hx (t i)) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ restrictTuple R h s = restrictTuple R h t := by
  have each (i) : ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ rs R h (s i) = rs R h (t i) := by
    obtain ⟨V,h,a,b,k⟩ := germ_eq R.obj x hx hx _ _ (H i)
    rw [Subsingleton.elim b a] at k
    exact ⟨V,a.le,h,k⟩
  choose W k hw e using each
  let L := U ⊓ ⨅ i, W i
  refine ⟨L,inf_le_left,⟨hx,by rw [Opens.coe_iInf,Set.mem_iInter];exact hw⟩,funext fun i => ?_⟩
  have l : L ≤ W i := inf_le_right.trans (iInf_le _ i)
  exact (rr (F := reg R) (k i) l (s i)).symm.trans
    ((congrArg (rs R l) (e i)).trans (rr (F := reg R) (k i) l (t i)))

/-- Shrink once to make the generating tuples actual relations. At any nearby stalk,
lift the coefficients of a combination and shrink again to realize equality of sections. -/
lemma criterion (s : Vec R U r) (h : V ≤ U) (hx : x ∈ V) (b : Fin m → Vec R V r)
    (rel : ∀ j, ∑ i, st R V x hx (b j i) * st R U x (h hx) (s i) = 0)
    (gen : ∀ (y : X) (hy : y ∈ V) (v : Fin r → analyticStalk R y),
      ∑ i, v i * st R U y (h hy) (s i) = 0 →
      ∃ c : Fin m → analyticStalk R y, ∀ i, v i = ∑ j, c j * st R V y hy (b j i)) :
    ∃ W : Opens X, ∃ k : W ≤ U, x ∈ W ∧ finiteRelationsOn (reg R) s k := by
  obtain ⟨W,k,hw,H⟩ := stEq (R := R) (fun j => familyMap (reg R) s h (b j))
    (fun _ => 0) hx (fun j => by rw [stComb,rel,map_zero])
  let B := fun j => restrictTuple R k (b j)
  have hb (j) : B j ∈ relations (reg R) s (k.trans h) := by
    change familyMap (reg R) s _ (B j) = 0
    exact (familyMap_restrict (reg R) s h k (b j)).symm.trans
      ((congrFun H j).trans (rz (reg R) k))
  refine ⟨W,k.trans h,hw,m,fun j => ⟨_,hb j⟩,?_⟩
  intro T l a y hy
  have ha : familyMap (reg R) s (l.trans (k.trans h)) a.val = 0 := a.property
  obtain ⟨c,hc⟩ := gen y (k (l hy)) (fun i => st R T y hy (a.val i))
    (by rw [← stComb s (l.trans (k.trans h)) a.val hy,ha];exact map_zero (st R T y hy))
  obtain ⟨L,o,hl,d,hd⟩ := common hy (fun L => Scalars R L)
    (fun j L _ z => ∀ m : y ∈ L, st R L y m z = c j)
    (fun j L _ z hz N p => ⟨rs R p z,fun hn => (stRes R p hn z).trans (hz _)⟩)
    (fun j => by
      obtain ⟨N,i,hn,z,hz⟩ := exists_le_germ_eq R.obj (c j) hy
      exact ⟨N,i,hn,z,fun _ => hz⟩)
  obtain ⟨N,p,hn,e⟩ := stEq (mix B (o.trans l) d) (restrictTuple R o a.val) hl (by
    intro i
    rw [coord,stComb]
    change (∑ j, st R L y hl (d j) * st R W y _ (rs R k (b j i))) =
      st R L y hl (rs R o (a.val i))
    simp only [hd,stRes,hc])
  refine ⟨N,p.trans o,hn,restrictTuple R p d,?_⟩
  rw [mixRes,rt] at e
  exact e


variable {k : ℕ}

/-- Adjoin the defining equations to lift relations, then project away their coordinates. -/
lemma quotientRows (f : Fin r → A n) (g : Fin k → A n) :
    ∃ (m : ℕ) (B : Fin m → Fin r → A n), ∀ᶠ z in 𝓝 (0 : Cn n),
      ∀ {S : Type u} [Ring S] (p : Rn n →+* S), Function.Surjective p →
      (∀ a, p a = 0 ↔ a ∈ Ideal.span (Set.range fun i => ev z (g i))) →
      (∀ j, ∑ i, p (ev z (B j i)) * p (ev z (f i)) = 0) ∧
      ∀ v : Fin r → S, ∑ i, v i * p (ev z (f i)) = 0 →
        ∃ c : Fin m → S, ∀ i, v i = ∑ j, c j * p (ev z (B j i)) := by
  obtain ⟨m,B,hB⟩ := rows n (r+k) (Fin.append f g)
  refine ⟨m,fun j i => B j (Fin.castAdd k i),?_⟩
  filter_upwards [hB] with z b S _ p hp ker
  have zero (i) : p (ev z (g i)) = 0 := (ker _).mpr (Ideal.subset_span (Set.mem_range_self i))
  constructor
  · intro j
    have h := b.1 j
    rw [Fin.sum_univ_add] at h
    simp only [Fin.append_left,Fin.append_right,mul_comm (ev z (f _))] at h
    simpa only [map_add,map_sum,map_mul,map_zero,zero,zero_mul,Finset.sum_const_zero,
      add_zero] using congrArg p h
  intro v hv
  choose a ha using fun i => hp (v i)
  have h : -(∑ i, ev z (f i) * a i) ∈ Ideal.span (Set.range fun i => ev z (g i)) := by
    apply (ker _).mp
    simp only [mul_comm (ev z (f _)),map_neg,map_sum,map_mul,ha,hv,neg_zero]
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun (Rn n)).mp h
  obtain ⟨c,hc⟩ := b.2 (Fin.append a d) (by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,mul_comm (ev z (g _))]
    simp only [smul_eq_mul] at hd
    rw [hd,add_neg_cancel])
  exact ⟨fun j => p (c j),fun i => by
    simpa only [Fin.append_left,map_sum,map_mul,ha] using congrArg p (hc (Fin.castAdd k i))⟩

/-- Local data used for both kinds of charts. The kernel is the specified ideal,
with no passage to the radical. The last condition realizes each family by a local section. -/
def ModelAt (R : Rings X) (x : X) : Prop :=
  ∃ (n k : ℕ) (D : Opens X) (hx : x ∈ D) (z : D → Cn n)
    (p : ∀ y : D, Rn n →+* analyticStalk R y.val) (g : Fin k → A n),
    Tendsto z (𝓝 ⟨x,hx⟩) (𝓝 0) ∧ z ⟨x,hx⟩ = 0 ∧
    (∀ y, Function.Surjective (p y)) ∧
    (∀ᶠ y in 𝓝 (⟨x,hx⟩ : D), ∀ a, p y a = 0 ↔
      a ∈ Ideal.span (Set.range fun i => ev (z y) (g i))) ∧
    ∀ b : A n, ∃ (V : Opens X) (_ : x ∈ V) (s : Scalars R V),
      ∀ᶠ y in 𝓝 (⟨x,hx⟩ : D), ∀ hy : y.val ∈ V, st R V y.val hy s = p y (ev (z y) b)

lemma coherentOfModel (R : Rings X) (M : ∀ x, ModelAt R x) : coherent (reg R) := by
  refine ⟨unitGen R,?_⟩
  intro U r s x hx
  obtain ⟨n,k,D,hD,z,p,g,t,z0,onto,ker,sec⟩ := M x
  let a : D := ⟨x,hD⟩
  have matchSec (b : A n) (V : Opens X) (hV : x ∈ V) (u : Scalars R V)
      (e : st R V x hV u = p a (ev (z a) b)) :
      ∀ᶠ y in 𝓝 a, ∀ hy : y.val ∈ V, st R V y.val hy u = p y (ev (z y) b) := by
    obtain ⟨W,hw,w,he⟩ := sec b
    obtain ⟨T,ht,i,j,h⟩ := germ_eq R.obj x hV hw u w (e.trans (he.self_of_nhds hw).symm)
    filter_upwards [he,(continuous_subtype_val.tendsto a).eventually (T.isOpen.eventually_mem ht)]
      with y e' h' hy
    exact (germ_ext R.obj T h' i j h).trans (e' (j.le h'))
  choose f hf using fun i => onto a (st R U x hx (s i))
  have hs := eventually_all.mpr fun i => matchSec (lift (f i)) U hx (s i)
    (by simp [a,z0,hf])
  obtain ⟨m,B,hB⟩ := quotientRows.{u} (fun i => lift (f i)) g
  obtain ⟨V,h,hh,b,hb⟩ := common hx (fun V => Vec R V r)
    (fun j V _ b => ∀ i, ∀ l : x ∈ V, st R V x l (b i) = p a (ev (z a) (B j i)))
    (fun _ _ _ b hb _ l => ⟨restrictTuple R l b,fun i h => (stRes R l h _).trans (hb i _)⟩)
    (fun j => common hx (fun V => Scalars R V)
      (fun i V _ b => ∀ l : x ∈ V, st R V x l b = p a (ev (z a) (B j i)))
      (fun _ _ _ b hb _ l => ⟨rs R l b,fun h => (stRes R l h _).trans (hb _)⟩)
      (fun i => by
        obtain ⟨W,l,hw,w,e⟩ := exists_le_germ_eq R.obj (p a (ev (z a) (B j i))) hx
        exact ⟨W,l,hw,w,fun _ => e⟩))
  have H := eventually_all.mpr fun j => eventually_all.mpr fun i =>
    matchSec (B j i) V hh (b j i) (hb j i hh)
  obtain ⟨L,hL,o,ha⟩ := mem_nhds_iff.mp
    ((H.and (hs.and (ker.and (t.eventually hB)))).and
      ((continuous_subtype_val.tendsto a).eventually (V.isOpen.eventually_mem hh)))
  let W : Opens X := ⟨Subtype.val '' L,(D.isOpen.isOpenMap_subtype_val) _ o⟩
  have l : W ≤ V := by rintro _ ⟨y,hy,rfl⟩; exact (hL hy).2
  apply criterion s (l.trans h) (show x ∈ W from ⟨a,ha,rfl⟩)
    (fun j => restrictTuple R l (b j))
  · intro j
    obtain ⟨e,d,K,F⟩ := (hL ha).1
    have E := (F (p a) (onto a) K).1 j
    simp only [← show ∀ i, st R V x hh (b j i) = _ from fun i => e j i hh,
      ← show ∀ i, st R U x hx (s i) = _ from fun i => d i hx] at E
    simpa only [restrictTuple,show ∀ u, R.obj.map (homOfLE l).op u = rs R l u from fun _ => rfl,
      stRes] using E
  · rintro _ ⟨y,hy,rfl⟩ v hv
    obtain ⟨e,d,K,F⟩ := (hL hy).1
    have Hs (i) := d i (h (hL hy).2)
    simp only [Hs] at hv
    obtain ⟨c,hc⟩ := (F (p y) (onto y) K).2 v hv
    refine ⟨c,fun i => ?_⟩
    change v i = ∑ j, c j * st R W y.val _ (rs R l (b j i))
    simp only [stRes,e,hc]


open SpaceCharts

lemma recenter (a : Cn n) (b : A n) (f : Cn n → ℂ)
    (h : (translateGerm 0 a (ev 0 b)).val = (f : Germ (𝓝 a) ℂ)) :
    ∀ᶠ z in 𝓝 a, (translateGerm 0 z (ev (z-a) b)).val = (f : Germ (𝓝 z) ℂ) := by
  have H : (ev 0 b).val = (fun w => f (w+a) : Germ (𝓝 (0 : Cn n)) ℂ) := by
    have k := congrArg Subtype.val (translate_cancel 0 a (ev 0 b))
    rw [← k]
    change (translateGerm 0 a (ev 0 b)).val.compTendsto (fun z => z - 0 + a)
      (by simpa using (show Continuous (fun z : Cn n => z - 0 + a) by fun_prop).tendsto 0) = _
    rw [h]
    change (fun z => f (z-0+a) : Germ (𝓝 (0 : Cn n)) ℂ) = _
    simp
  have t : Tendsto (fun z => z-a) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun z : Cn n => z-a) by fun_prop).tendsto a
  filter_upwards [t.eventually (spread b _ H)] with z hz
  change (b.val (z-a)).val.compTendsto (fun w => w-z+0)
    (by simpa using (show Continuous (fun w : Cn n => w-z+0) by fun_prop).tendsto z) = _
  rw [hz]
  change (fun w => f (w-z+0+(z-a)+a) : Germ (𝓝 z) ℂ) = _
  simp

theorem okaSpace : Expected.okaSpace.{u} := by
  intro X O
  apply coherentOfModel
  intro x
  obtain ⟨n,e,hx⟩ := O.cover x
  let a : e.domain := ⟨x,hx⟩
  let z := e.coord a
  let p := fun y => (e.proj y).comp (translateGerm 0 (e.coord y))
  let F := fun i y => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) (e.coord y) (e.inside y)
  let g := fun i => lift (translateGerm z 0 (F i a))
  have t := e.embedding.continuous.tendsto a
  refine ⟨n,e.count,e.domain,hx,fun y => e.coord y - z,p,g,?_,sub_self _,
    fun y => (e.onto y).comp (translate_onto 0 _),?_,?_⟩
  · simpa only [z,sub_self] using t.sub (tendsto_const_nhds (x := z))
  · have H (i) : ∀ᶠ y in 𝓝 a, ev (e.coord y-z) (g i) = translateGerm (e.coord y) 0 (F i y) := by
      filter_upwards [t.eventually (recenter z (g i) (e.eqn i)
        (by rw [show ev 0 (g i) = _ from ev_lift _,translate_cancel];rfl))] with y hy
      exact (translate_cancel _ _ _).symm.trans (congrArg (translateGerm (e.coord y) 0)
        (show translateGerm 0 (e.coord y) (ev (e.coord y-z) (g i)) = F i y from Subtype.ext hy))
    filter_upwards [eventually_all.mpr H] with y hy u
    simp only [hy]
    obtain ⟨E,hE⟩ := (chartAlgebra e y).1
    exact (show p y u = 0 ↔ _ from by
      rw [← show E (Ideal.Quotient.mk _ u) = p y u from hE u,
        map_eq_zero_iff E E.injective,Ideal.Quotient.eq_zero_iff_mem])
  · intro b
    obtain ⟨f,⟨V,o,h,F⟩,hf⟩ := (translateGerm 0 z (ev 0 b)).property
    obtain ⟨W,i,s,hw,hs⟩ := e.sections ⟨V,o⟩ f F a h
    refine ⟨W,hw,s,?_⟩
    filter_upwards [t.eventually (recenter z b f hf.symm)] with y hy m
    obtain ⟨_,he⟩ := hs ⟨y.val,m⟩
    exact he.trans (congrArg (e.proj y) (Subtype.ext hy.symm))


theorem okaManifold : Expected.okaManifold.{u} := by
  intro X M O
  apply coherentOfModel
  intro x
  obtain ⟨n,e,he,hx⟩ := M.cover x
  let D : Opens X := ⟨e.source,e.open_source⟩
  let a : D := ⟨x,hx⟩
  choose E hE using fun y : D => manifoldStalk O e he y.val y.property
  let p := fun y : D => (E y).symm.toRingHom.comp (translateGerm 0 (e y.val))
  have t : Tendsto (fun y : D => e y.val) (𝓝 a) (𝓝 (e x)) :=
    (e.continuousAt hx).tendsto.comp (continuous_subtype_val.tendsto a)
  refine ⟨n,0,D,hx,fun y => e y.val - e x,p,Fin.elim0,?_,sub_self _,
    fun y => (E y).symm.surjective.comp (translate_onto 0 _),?_,?_⟩
  · simpa using t.sub (tendsto_const_nhds (x := e x))
  · refine Eventually.of_forall fun y u => ?_
    have inj : Function.Injective (p y) := (E y).symm.injective.comp
      (show Function.LeftInverse (translateGerm (e y.val) 0) (translateGerm 0 (e y.val))
        from translate_cancel _ _).injective
    simp [map_eq_zero_iff (p y) inj]
  intro b
  obtain ⟨U,hu,s,hs⟩ := exists_germ_eq O.ring.obj (p a (ev 0 b))
  obtain ⟨g,_,V,hv,hg⟩ := (O.image U _).mp ⟨s,rfl⟩ ⟨x,hu⟩ n e he hx
  have H (y : D) (m : y.val ∈ U) (l : y.val ∈ V) :
      (E y (st O.ring U y.val m s)).val = (g : Germ (𝓝 (e y.val)) ℂ) :=
    hE y U m s g ((V.isOpen.eventually_mem l).mono fun z hz h => hg ⟨z,h⟩ hz)
  have h0 : (translateGerm 0 (e x) (ev 0 b)).val = (g : Germ (𝓝 (e x)) ℂ) := by
    have h := H a hu hv
    change st O.ring U a.val hu s = (E a).symm (translateGerm 0 (e a.val) (ev 0 b)) at hs
    rw [hs,RingEquiv.apply_symm_apply] at h
    exact h
  refine ⟨U,hu,s,?_⟩
  filter_upwards [t.eventually (recenter (e x) b g h0),
    (continuous_subtype_val.tendsto a).eventually (V.isOpen.eventually_mem hv)] with y hy l m
  apply (E y).injective
  change _ = E y ((E y).symm _)
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext ((H y m l).trans hy.symm)

end FourVolumes.AN05.Oka

