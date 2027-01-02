import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.UnitSphereGeometry
noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP08.Support.UnitSphereGeometry
open Stable Stable.UnitSphere TOP05.GrassSpec JointTopology.Bundles.Grass Topology
open scoped ContinuousMap
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
local notation "Vec" => Stable.UnitSphere.Seq
open JointTopology.Bundles.Frames
theorem square_eq_sum (v : Vec) (N : ℕ) (h : ∀ i, N ≤ i → v i = 0) :
    square v = ∑ i : Fin N, (v i.val)^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => v i ^ 2) N]
  apply tsum_eq_sum
  intro i hi
  rw [h i (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)),zero_pow (by decide : 2 ≠ 0)]

variable {n : ℕ}
abbrev V (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev S (r : ℕ) := ULift.{1} (↥(Metric.sphere (0 : V r) 1))
abbrev F (z : PlaneSpace n) := Suspension.Fi (proj n) z
def vec (x : Total n) : Vec := x.down.val.2
lemma cv : Continuous (vec (n := n)) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)

lemma inj {z : PlaneSpace n} : Function.Injective (fun x : F z => vec x.val) := by
  intro x y h
  exact Subtype.ext (ULift.ext (Subtype.ext (Prod.ext
    (congrArg ULift.down (x.property.trans y.property.symm)) h)))

instance haus (z : PlaneSpace n) : T2Space (F z) :=
  T2Space.of_injective_continuous inj (cv.comp continuous_subtype_val)

lemma mem {z : PlaneSpace n} (x : F z) : vec x.val ∈ z.down.space := by
  have e : x.val.down.val.1 = z.down := congrArg ULift.down x.property
  rw [← e]
  exact x.val.down.property.1

lemma length_eq {r : ℕ} (a : Stiefel ℝ r ⊤) (x : V r) :
    square (a.eval (fun i => x i)) = ‖x‖^2 := by
  obtain ⟨N,_,hz,hp⟩ := a.orth
  rw [square_eq_sum _ N (hz _),PiLp.norm_sq_eq_of_L2]
  simpa [pairing,← pow_two,Real.norm_eq_abs] using hp (fun i => x i) (fun i => x i)

lemma chart (z : PlaneSpace n) : Nonempty (S (n+3) ≃ₜ F z) := by
  obtain ⟨a,ha⟩ := z.down.represented
  let f : S (n+3) → F z := fun x =>
    ⟨ULift.up ⟨(z.down,a.eval (fun i => x.down.val i)),by
      constructor
      · rw [← ha]; exact ⟨_,rfl⟩
      · have h : ‖x.down.val‖ = 1 := by simp
        rw [length_eq a x.down.val,h,one_pow]⟩,rfl⟩
  have c : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply continuous_const.prodMk
    apply a.eval.continuous_of_finiteDimensional.comp
    exact continuous_pi fun i => (PiLp.continuous_apply _ _ i).comp
      (continuous_subtype_val.comp continuous_uliftDown)
  have b : Function.Bijective f := by
    constructor
    · intro x y h
      apply ULift.ext
      apply Subtype.ext
      have e := a.inj (congrArg (fun w : F z => vec w.val) h :
        a.eval (fun i => x.down.val i) = a.eval (fun i => y.down.val i))
      ext i
      exact congrFun e i
    intro y
    have m := mem y
    rw [← ha] at m
    obtain ⟨v,hv⟩ := m
    let w : V (n+3) := WithLp.toLp 2 v
    have e : a.eval (fun i => w i) = vec y.val := hv
    refine ⟨ULift.up ⟨w,?_⟩,inj e⟩
    rw [Metric.mem_sphere,dist_zero_right]
    have h := length_eq a w
    rw [e,show square (vec y.val) = 1 from y.val.down.property.2] at h
    nlinarith [norm_nonneg w]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f b) c⟩

theorem fibres : Fibres := by
  intro n z
  exact ⟨(chart z).some.symm⟩

lemma scaled (c : ℝ) (v : Vec) : square (c • v) = c^2 * square v := by
  simp only [square,Pi.smul_apply,smul_eq_mul,mul_pow,tsum_mul_left]

def tail (v : Vec) : Vec := fun i => v (i+1)
def join (c : ℝ) (v : Vec) : Vec := fun i => Nat.casesOn i c v

lemma split {z : PlaneSpace n} {v : Vec} (m : tail v ∈ z.down.space) :
    square v = v 0 ^ 2 + square (tail v) := by
  obtain ⟨a,ha⟩ := z.down.represented
  rw [← ha] at m
  obtain ⟨x,hx⟩ := m
  obtain ⟨N,_,hz,_⟩ := a.orth
  have ht : ∀ i, N ≤ i → tail v i = 0 := hx ▸ hz x
  have hv : ∀ i, N+1 ≤ i → v i = 0 := by
    rintro (_|i) h
    · omega
    exact ht i (by omega)
  rw [square_eq_sum _ _ hv,square_eq_sum _ _ ht,Fin.sum_univ_succ]
  rfl

variable {U : RealTower} (H : ordinaryTower.{0} ℝ U)
include H in
lemma new_mem (z : PlaneSpace n) (v : Vec) :
    v ∈ (addLine U n z).down.space ↔ tail v ∈ z.down.space := H.1 _ _ _

def height (t : unitInterval) := 2 * (t : ℝ) - 1
def radius (t : unitInterval) := Real.sqrt (1 - height t ^ 2)
lemma rad_sq (t : unitInterval) : radius t ^ 2 = 1 - height t ^ 2 := by
  apply Real.sq_sqrt
  unfold height
  nlinarith [t.property.1,t.property.2]

def point (h : ordinaryTower.{0} ℝ U) (z : PlaneSpace n) (c : ℝ) (v : Vec)
    (m : v ∈ z.down.space) (e : c^2 + square v = 1) : Total (n+1) :=
  ULift.up ⟨((addLine U n z).down,join c v),(new_mem h z _).mpr m,
    (split (z := z) (v := join c v) m).trans e⟩

def pole (h : ordinaryTower.{0} ℝ U) (n : ℕ) (c : ℝ) (hc : c^2 = 1) :
    PlaneSpace n ⟶ Total (n+1) :=
  TopCat.ofHom ⟨fun z => point h z c 0 (zero_mem _) (by simp [square,hc]),
    continuous_uliftUp.comp (Continuous.subtype_mk
      ((continuous_uliftDown.comp (addLine U n).hom.continuous).prodMk continuous_const) _)⟩

def band (h : ordinaryTower.{0} ℝ U) (n : ℕ) : C(Total n × unitInterval,Total (n+1)) where
  toFun p := point h (proj n p.1) (height p.2) (radius p.2 • vec p.1)
    (Submodule.smul_mem _ _ p.1.down.property.1) (by
      rw [scaled,show square (vec p.1) = 1 from p.1.down.property.2,rad_sq]; ring)
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_uliftDown.comp ((addLine U n).hom.continuous.comp
        ((proj n).hom.continuous.comp continuous_fst))
    apply continuous_pi
    rintro (_|i)
    · change Continuous fun p : Total n × unitInterval => height p.2
      unfold height; fun_prop
    · change Continuous fun p : Total n × unitInterval => radius p.2 * vec p.1 i
      exact Continuous.mul (by unfold radius height; fun_prop)
        ((continuous_apply i).comp (cv.comp continuous_fst))

def belt (h : ordinaryTower.{0} ℝ U) (z : PlaneSpace n) :
    C(F z × unitInterval,F (addLine U n z)) where
  toFun p := ⟨band h n (p.1.val,p.2),congrArg (addLine U n) p.1.property⟩
  continuous_toFun := Continuous.subtype_mk ((band h n).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _

lemma inhabit (z : PlaneSpace n) : Nonempty (F z) :=
  ⟨(chart z).some (ULift.up ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single]⟩)⟩

lemma onto (h : ordinaryTower.{0} ℝ U) (z : PlaneSpace n) :
    Function.Surjective (belt h z) := by
  intro y
  let v := vec y.val
  have m : tail v ∈ z.down.space := (new_mem h z v).mp (mem y)
  have e : v 0 ^ 2 + square (tail v) = 1 :=
    (split (z := z) (v := v) m).symm.trans y.val.down.property.2
  obtain ⟨a,ha⟩ := z.down.represented
  have m' := m
  rw [← ha] at m'
  obtain ⟨u,hu⟩ := m'
  let w : V (n+3) := WithLp.toLp 2 u
  have hw : a.eval (fun i => w i) = tail v := hu
  have eq := length_eq a w
  rw [hw] at eq
  let t : unitInterval := ⟨(v 0 + 1)/2, by
    constructor <;> nlinarith [sq_nonneg ‖w‖]⟩
  have ht : height t = v 0 := by unfold height; dsimp [t]; ring
  have hr : radius t ^ 2 = square (tail v) := by rw [rad_sq,ht]; linarith
  have ex : ∃ x : F z, radius t • vec x.val = tail v := by
    by_cases b : radius t = 0
    · have wz : w = 0 := norm_eq_zero.mp (by nlinarith)
      rw [wz] at hw
      refine ⟨(inhabit z).some,?_⟩
      rw [b,zero_smul,← hw]
      exact (map_zero a.eval).symm
    have g : square ((radius t)⁻¹ • tail v) = 1 := by
      rw [scaled,← hr,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ b)]
    exact ⟨⟨ULift.up ⟨(z.down,(radius t)⁻¹ • tail v),z.down.space.smul_mem _ m,g⟩,rfl⟩,
      smul_inv_smul₀ b _⟩
  obtain ⟨x,hx⟩ := ex
  refine ⟨(x,t),inj ?_⟩
  funext i
  cases i with
  | zero => exact ht
  | succ i => exact congrFun hx i

lemma factors (h : ordinaryTower.{0} ℝ U) (z : PlaneSpace n)
    {T : Type 1} [TopologicalSpace T] (a b : T) (f : C(F z × unitInterval,T))
    (h₀ : ∀ x, f (x,0) = a) (h₁ : ∀ x, f (x,1) = b) :
    Function.FactorsThrough f (belt h z) := by
  rintro ⟨x,t⟩ ⟨y,s⟩ e
  have he : height t = height s := congrArg (fun u : F (addLine U n z) => vec u.val 0) e
  unfold height at he
  have w : t = s := Subtype.ext (by linarith)
  subst s
  by_cases ht : t = 0
  · subst t; rw [h₀,h₀]
  by_cases ht' : t = 1
  · subst t; rw [h₁,h₁]
  have hr : radius t ≠ 0 := by
    intro hr
    have H := rad_sq t
    rw [hr] at H
    unfold height at H
    have u : (t : ℝ) ≠ 0 := fun e => ht (Subtype.ext e)
    have v : (t : ℝ) ≠ 1 := fun e => ht' (Subtype.ext e)
    exact (mul_ne_zero u (sub_ne_zero.mpr v)) (by nlinarith)
  have eq : radius t • vec x.val = radius t • vec y.val :=
    funext fun i => congrArg (fun u : F (addLine U n z) => vec u.val (i+1)) e
  rw [show x = y from inj (smul_right_injective _ hr eq)]

lemma endpoint (h : ordinaryTower.{0} ℝ U) (x : Total n) (t : unitInterval)
    (c : ℝ) (hc : c^2 = 1) (e : height t = c) :
    band h n (x,t) = pole h n c hc (proj n x) := by
  have r : radius t = 0 := by simp [radius,e,hc]
  apply ULift.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change join (height t) (radius t • vec x) = join c 0
  rw [e,r,zero_smul]

def model (h : ordinaryTower.{0} ℝ U) (z : PlaneSpace n) :
    Suspension.Model (F z) (F (addLine U n z)) := by
  let l : F (addLine U n z) := ⟨pole h n (-1) (by norm_num) z,rfl⟩
  let k : F (addLine U n z) := ⟨pole h n 1 (by norm_num) z,rfl⟩
  have L (x : F z) : belt h z (x,0) = l := by
    apply Subtype.ext
    exact (endpoint h x.val 0 (-1) (by norm_num) (by norm_num [height])).trans
      (congrArg (pole h n (-1) (by norm_num)) x.property)
  have K (x : F z) : belt h z (x,1) = k := by
    apply Subtype.ext
    exact (endpoint h x.val 1 1 (by norm_num) (by norm_num [height])).trans
      (congrArg (pole h n 1 (by norm_num)) x.property)
  refine ⟨l,k,belt h z,L,K,?_⟩
  intro T _ a b f h₀ h₁
  let _ : CompactSpace (F z) := (chart z).some.compactSpace
  have Q := IsQuotientMap.of_surjective_continuous (onto h z) (belt h z).continuous
  let g := Q.lift f (factors h z a b f h₀ h₁)
  have hg (w) : g (belt h z w) = f w :=
    DFunLike.congr_fun (Q.lift_comp f (factors h z a b f h₀ h₁)) w
  let x := (inhabit z).some
  refine ⟨g,⟨?_,?_,hg⟩,?_⟩
  · rw [← L x,hg,h₀]
  · rw [← K x,hg,h₁]
  rintro j ⟨_,_,hj⟩
  apply ContinuousMap.ext
  intro y
  obtain ⟨w,rfl⟩ := onto h z y
  rw [hj,hg]

def ordinary (h : ordinaryTower.{0} ℝ U) (n : ℕ) :
    Suspension.Ordinary (proj n) (proj (n+1)) (addLine U n) where
  lo := pole h n (-1) (by norm_num)
  hi := pole h n 1 (by norm_num)
  band := band h n
  start x := endpoint h x 0 _ _ (by norm_num [height])
  finish x := endpoint h x 1 _ _ (by norm_num [height])
  lowOver := by ext x; rfl
  highOver := by ext x; rfl
  over _ _ := rfl
  fibre := model h
  lowAt _ := rfl
  highAt _ := rfl
  bandAt _ _ _ := rfl

theorem formulas : UnitSphereGeometrySpec.Formulas := by
  intro U h n
  exact ⟨ordinary h n,fun _ => ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩

theorem ordinaryStep : OrdinaryStep := fun _ h n => ⟨ordinary h n⟩

end IndexGeometry.TOP08.Support.UnitSphereGeometry
