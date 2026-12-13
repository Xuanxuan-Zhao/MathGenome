import Mathlib.Analysis.Complex.HasPrimitives
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhStalk
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhPeriod
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhMonodromy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace GeoVolumeTwo.RhPeriod
open Module RhBlocks
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {N : End ℂ X}
open Finset

private lemma dual_ext {x y : X} (h : ∀ l : Dual ℂ X, l x = l y) : x = y := by
  apply sub_eq_zero.mp
  exact (forall_dual_apply_eq_zero_iff ℂ _).mp fun l => by rw [map_sub,h l,sub_self]

private lemma exp_eq (h : IsNilpotent N) (z : ℂ) :
    E N z = 1 + P N z * N := by
  have hh := pow_nilpotencyClass h
  have e := sum_range_succ' (fun i => (z^i / (i.factorial : ℂ)) • N^i) (nilpotencyClass N)
  rw [sum_range_succ,hh,smul_zero,add_zero] at e
  rw [E,e,P,sum_mul,add_comm]
  simp only [smul_mul_assoc,← pow_succ,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]

private lemma exp_add (h : IsNilpotent N) (z w : ℂ) :
    E N (z+w) = E N z * E N w := by
  let _ : Module ℚ (End ℂ X) := Module.compHom _ (algebraMap ℚ ℂ)
  have e (t : ℂ) : E N t = IsNilpotent.exp (t • N) := by
    rw [IsNilpotent.exp_eq_sum (show (t • N) ^ nilpotencyClass N = 0 by
      rw [smul_pow,pow_nilpotencyClass h,smul_zero])]
    apply sum_congr rfl
    intro i _
    rw [smul_pow]
    change _ = (algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹)) • (t ^ i • N ^ i)
    rw [smul_smul, map_inv₀,map_natCast,div_eq_mul_inv,mul_comm]
  rw [e,e,e,add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left z).smul_right w)
    (h.smul _) (h.smul _)

@[simp] private lemma P_zero (N : End ℂ X) : P N 0 = 0 := by simp [P]
private lemma E_zero (h : IsNilpotent N) : E N 0 = 1 := by simp [exp_eq h]
private lemma turn (h : IsNilpotent N) (z : ℂ) (x : X) :
    T N (E N (z+τ) x) = E N z x := by
  change (E N (-τ) * E N (z+τ)) x = _
  rw [← exp_add h,show -τ + (z+τ) = z by ring]

private lemma dP (N : End ℂ X) (x : X) (l : Dual ℂ X) (z : ℂ) :
    HasDerivAt (fun t => l (P N t x)) (l (E N z x)) z := by
  simp only [P,E,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have d := (((hasDerivAt_id' z).pow (i+1)).div_const ((i+1).factorial : ℂ)).mul_const (l ((N^i) x))
  convert d using 1
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
  have hi : (i:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  field_simp

private lemma jump (h : IsNilpotent N) (z : ℂ) (x : X) :
    P N z x - T N (P N (z+τ) x) = Q N x := by
  apply dual_ext
  intro l
  let f := fun t => l (P N t x) - l (T N (P N (t+τ) x))
  have d (t : ℂ) : HasDerivAt f 0 t := by
    have e := (dP N x (l.comp (T N)) (t+τ)).comp t ((hasDerivAt_id' t).add_const τ)
    have a := (dP N x l t).sub e
    simpa only [LinearMap.comp_apply,turn h,mul_one,sub_self,Function.comp_def] using! a
  rw [map_sub]
  have a := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) z (-τ)
  simpa [f,Q] using a

lemma tau_ne : τ ≠ 0 := by
  unfold τ
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private lemma P_sum (h : IsNilpotent N) (z : ℂ) {k : ℕ} (hk : N ^ k = 0) :
    P N z = ∑ i ∈ range k, (z^(i+1) / ((i+1).factorial : ℂ)) • N^i := by
  apply sum_subset (range_mono (show nilpotencyClass N ≤ k from Nat.sInf_le hk))
  intro i _ hi
  rw [pow_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hi)) (pow_nilpotencyClass h),smul_zero]

private lemma unitQ (h : IsNilpotent N) : IsUnit (Q N) := by
  rw [Q,P_sum h _ (pow_eq_zero_of_le (Nat.le_succ _) (pow_nilpotencyClass h)),sum_range_succ',add_comm]
  simp only [zero_add,pow_one,Nat.factorial_one,Nat.cast_one,div_one,pow_zero]
  apply IsNilpotent.isUnit_add_left_of_commute
  · apply Commute.isNilpotent_sum (fun i _ => (h.pow_of_pos (Nat.succ_ne_zero i)).smul _)
    intro i _ j _
    exact ((((Commute.refl N).pow_left _).pow_right _).smul_left _).smul_right _
  · exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr tau_ne)).map (algebraMap ℂ (End ℂ X))
  · exact (Commute.one_right _).smul_right _

private lemma unitT (h : IsNilpotent N) : IsUnit (T N) := by
  refine ⟨⟨T N,E N τ,?_,?_⟩,rfl⟩ <;>
    simp [T,← exp_add h,E_zero h]

private lemma period_unique {v : ℝ → X} {x y : X}
    (h : Period N v x) (k : Period N v y) : x = y :=
  dual_ext fun l => (h l).trans (k l).symm

private lemma endpoint {f v : ℝ → X} (N : End ℂ X) (hv : Form v) (hf : Primitive f v) :
    Period N v (T N (f 0) - T N (f 1)) := by
  intro l
  have c := (continuous_const (y := τ)).mul (hv (l.comp (T N)))
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hf (l.comp (T N)) s) (c.intervalIntegrable 0 1)
  rw [map_sub]
  simpa only [LinearMap.comp_apply,neg_sub] using congrArg Neg.neg a.symm

private lemma exists_primitive [FiniteDimensional ℂ X] {v : ℝ → X} (hv : Form v) (x : X) :
    ∃ f, Primitive f v ∧ f 0 = x := by
  have c (l : Dual ℂ X) : Continuous (fun s => τ * l (v s)) :=
    continuous_const.mul (hv l)
  let a (t : ℝ) : Dual ℂ (Dual ℂ X) :=
    { toFun := fun l => ∫ s in (0:ℝ)..t, τ * l (v s)
      map_add' := by
        intro l m
        simp only [LinearMap.add_apply,mul_add]
        exact intervalIntegral.integral_add ((c l).intervalIntegrable _ _) ((c m).intervalIntegrable _ _)
      map_smul' := by
        intro b l
        simp only [LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm τ b]
        exact intervalIntegral.integral_const_mul _ _ }
  refine ⟨fun t => (evalEquiv ℂ X).symm (a t) + x,?_,?_⟩
  · intro l s
    simp only [map_add,apply_evalEquiv_symm_apply]
    exact (intervalIntegral.integral_hasDerivAt_right ((c l).intervalIntegrable 0 s)
      ((c l).stronglyMeasurableAtFilter _ _) (c l).continuousAt).add_const _
  · apply dual_ext
    intro l
    simp [apply_evalEquiv_symm_apply,a]

private lemma twist_form (N : End ℂ X) {v : ℝ → X} (hv : Form v) : Form (twist N v) := by
  intro l
  simp only [twist,E,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul,smul_eq_mul]
  apply continuous_finsetSum
  intro i _
  exact Continuous.mul (by fun_prop) (hv (l.comp (N^i)))

private lemma line_deriv (s : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ) * τ) τ s := by
  have e : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := s)
  simpa using! e.mul_const τ

private lemma constant_period (h : IsNilpotent N) (x : X) :
    Period N (twist N (fun _ => x)) (Q N x) := by
  have d : Primitive (fun t => P N (t * τ) x) (twist N (fun _ => x)) :=
    fun l s => (dP N x l _).scomp s (line_deriv s)
  have a := endpoint N (twist_form N (fun _ => continuous_const)) d
  have j := jump h 0 x
  simp at j
  simpa [j] using a

private lemma interval_result [FiniteDimensional ℂ X] (h : IsNilpotent N) :
    IntervalComparison N := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨f,hf,_⟩ := exists_primitive hv 0
    exact ⟨_,endpoint N hv hf,fun _ hy => period_unique hy (endpoint N hv hf)⟩
  · intro f v hv hf e
    simpa only [e] using endpoint N hv hf
  · intro v y hv hy
    constructor
    · rintro ⟨f,hf,e⟩
      refine ⟨f 0,period_unique ?_ hy⟩
      simpa only [e] using endpoint N hv hf
    · rintro ⟨x,rfl⟩
      obtain ⟨f,hf,hx⟩ := exists_primitive hv x
      have a := period_unique (endpoint N hv hf) hy
      rw [hx] at a
      exact ⟨f,hf,(sub_right_injective a).trans hx.symm⟩
  · intro f
    constructor
    · rintro ⟨d,e⟩
      have a (s : ℝ) : f s = f 0 := by
        apply dual_ext
        intro l
        have dz (t : ℝ) : HasDerivAt (fun s => l (f s)) 0 t := by simpa using d l t
        exact is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt)
          (fun t => (dz t).deriv) s 0
      exact ⟨a,by rw [a 1] at e; exact e⟩
    · rintro ⟨a,e⟩
      refine ⟨?_,by rw [a 1,e]⟩
      intro l s
      simp only [a,Pi.zero_apply,map_zero,mul_zero]
      exact hasDerivAt_const _ _
  · intro y
    obtain ⟨u,hu⟩ := unitQ h
    let x := (↑u⁻¹ : End ℂ X) y
    refine ⟨_,twist_form N (v := fun _ => x) (fun _ => continuous_const),?_⟩
    have a : Q N x = y := by
      rw [← hu]
      change ((↑u : End ℂ X) * ↑u⁻¹) y = _
      rw [Units.mul_inv]; rfl
    exact a ▸ constant_period h x

private lemma twist_primitive (h : IsNilpotent N) {f v : ℝ → X} (d : Primitive f v) :
    Primitive (twist N f) (twist N (fun s => v s + N (f s))) := by
  intro l s
  let a (i : ℕ) (t : ℝ) := ((t:ℂ)*τ)^i / (i.factorial : ℂ)
  let b (i : ℕ) := l.comp (N^i)
  let r := range (nilpotencyClass N)
  have de (i : ℕ) : HasDerivAt (a i) (deriv (a i) s) s :=
    (((line_deriv s).pow i).div_const (i.factorial : ℂ)).differentiableAt.hasDerivAt
  have key (x : X) (t : ℝ) :
      l (E N (t*τ) x) = ∑ i ∈ r, a i t * b i x := by
    simp only [E,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul,smul_eq_mul]
    rfl
  have fixed := HasDerivAt.fun_sum (u := r) (fun i _ => (de i).mul_const (b i (f s)))
  have g : HasDerivAt (fun t : ℝ => l (E N (t*τ) (f s)))
      (τ * l (E N (s*τ) (N (f s)))) s := by
    have k := ((dP N (N (f s)) l _).scomp s (line_deriv s)).const_add (l (f s))
    simpa only [exp_eq h,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,map_add] using! k
  simp only [key] at g
  have eq := fixed.unique g
  have total := HasDerivAt.fun_sum (u := r) (fun i _ => (de i).mul (d (b i) s))
  simp only [sum_add_distrib] at total
  simp only [twist,key,map_add,mul_add]
  convert total using 1
  rw [eq,add_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

private lemma P_natural {Y : Type} [AddCommGroup Y] [Module ℂ Y] {M : End ℂ Y}
    (h : IsNilpotent N) (k : IsNilpotent M) (u : X →ₗ[ℂ] Y)
    (e : ∀ x, u (N x) = M (u x)) (z : ℂ) (x : X) :
    u (P N z x) = P M z (u x) := by
  rw [P_sum h z (pow_eq_zero_of_le (le_max_left _ (nilpotencyClass M)) (pow_nilpotencyClass h)),
    P_sum k z (pow_eq_zero_of_le (le_max_right (nilpotencyClass N) _) (pow_nilpotencyClass k))]
  simp only [LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul]
  apply sum_congr rfl
  intro i _
  congr 1
  rename_i hi
  clear hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,e,ih]

theorem interval : Specs.GeoVolumeTwo.RhPeriod.interval := by
  intro X _ N h
  exact interval_result h

theorem horizontal : Specs.GeoVolumeTwo.RhPeriod.horizontal := by
  intro X N h
  refine ⟨fun _ hv => twist_form N hv,?_⟩
  intro f v d a
  refine ⟨twist_primitive h d,?_⟩
  simpa [twist,a,E_zero h] using turn h 0 (f 0)

theorem restriction : Specs.GeoVolumeTwo.RhPeriod.restriction := by
  intro D
  let A := D.b.comp D.a
  have iden (z : ℂ) (x : D.U) : E A z x = x + P A z (D.b (D.a x)) := by
    rw [exp_eq D.ba]; rfl
  refine ⟨?_,fun x => (iden (-τ) x).symm,unitQ D.ba,unitT D.ba⟩
  exact ⟨iden,turn D.ba,fun w => dP A (D.b w),fun z w => jump D.ba z (D.b w),
    fun x => by simp [twist,E_zero D.ba],
    fun x => ⟨twist_form A (fun _ => continuous_const),constant_period D.ba x⟩⟩

theorem atZero : Specs.GeoVolumeTwo.RhPeriod.atZero := by
  refine ⟨tau_ne,?_⟩
  intro V
  rw [Q,P_sum IsNilpotent.zero _ (show (0 : End ℂ V)^1 = 0 by simp)]
  simp

theorem natural : Specs.GeoVolumeTwo.RhPeriod.natural := by
  intro D B f
  have e (x : D.U) : f.u ((D.b.comp D.a) x) = (B.b.comp B.a) (f.u x) := by
    rw [LinearMap.comp_apply,f.cb,f.ca]; rfl
  have p := P_natural D.ba B.ba f.u e
  refine ⟨f.ca,?_,?_,p⟩
  · intro w
    simp only [variation,Q,LinearMap.comp_apply,p,f.cb]
  · intro z x
    rw [exp_eq D.ba,exp_eq B.ba]
    simp only [LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,map_add,p,e]

/-- Naturality of the integral before passing to residue representatives. -/
theorem period_map {D B : Diagram} (f : Arrow D B) (v : ℝ → D.U) (x : D.U)
    (h : Period (D.b.comp D.a) (twist (D.b.comp D.a) v) x) :
    Period (B.b.comp B.a) (twist (B.b.comp B.a) (f.u ∘ v)) (f.u x) := by
  intro l
  have e := (natural D B f).2.2.1
  simpa only [LinearMap.comp_apply,T,twist,Function.comp_apply,e] using h (l.comp f.u)

open CategoryTheory HomologicalComplex RhMonodromy

/-- The homotopy between restriction of the central representatives
and the inclusion of horizontal Čech cochains, on every disk. Here
the flat frame at a log point z reads a coefficient x as e(exp(zN)x).
The homotopy on a one-form w is the primitive H w on both charts.
The two cochains are actual sections of L, expressed by pc and ec.
Their coordinates are precisely the two components of Circle.embed
applied to the cellular map. -/
theorem sectorRestriction (D : Diagram) (L : Rh.LS) (S : Rh.fiber L ≅ Rh.fiber L)
    (h : Rh.Positive L S) (e : D.U ≅ Rh.fiber L)
    (he : ∀ x, S.hom (e.hom x) = e.hom (T (D.b.comp D.a) x)) (r : ℝ) :
    let N := D.b.comp D.a
    ∃ (p : D.U →ₗ[ℂ] Cech.P r L.val) (q : D.W →ₗ[ℂ] Cech.E r L.val)
      (H : ℂ → D.W →ₗ[ℂ] Rh.fiber L),
      (∀ x, Cech.δ r L.val (p x) = q (D.a x)) ∧
      (∀ x, Cech.pc r L (p x) = Circle.diag _ (e.hom x)) ∧
      (∀ w, Cech.ec r L (q w) = Circle.incl _ (e.hom (variation D w))) ∧
      (∀ w (l : Dual ℂ (Rh.fiber L)) z,
        HasDerivAt (fun t => l (H t w)) (l (e.hom (E N z (D.b w)))) z) ∧
      (∀ z x, Cech.pc r L (p x) =
        (e.hom (E N z x) - H z (D.a x), e.hom (E N z x) - H z (D.a x))) ∧
      ∀ z w, Cech.ec r L (q w) = (H z w - H z w, H z w - S.hom (H (z+τ) w)) := by
  let N := D.b.comp D.a
  let p := (Cech.pc r L).symm.toLinearMap.comp ((Circle.diag _).hom.comp e.hom.hom)
  let q := (Cech.ec r L).symm.toLinearMap.comp
    ((Circle.incl _).hom.comp (e.hom.hom.comp (variation D)))
  let H := fun z => e.hom.hom.comp ((P N z).comp D.b)
  have ep (x : D.U) : Cech.pc r L (p x) = Circle.diag _ (e.hom x) :=
    (Cech.pc r L).apply_symm_apply _
  have eq (w : D.W) : Cech.ec r L (q w) = Circle.incl _ (e.hom (variation D w)) :=
    (Cech.ec r L).apply_symm_apply _
  refine ⟨p,q,H,?_,ep,eq,fun w l => dP N (D.b w) (l.comp e.hom.hom),?_,?_⟩
  · intro x
    apply (Cech.ec r L).injective
    have a : Cech.ec r L (Cech.δ r L.val (p x)) = Circle.δ S (Cech.pc r L (p x)) :=
      Sector.differential r h (p x).1 (p x).2
    rw [a,ep,eq]
    change (e.hom x - e.hom x, S.hom (e.hom x) - e.hom x) =
      (0,e.hom (variation D (D.a x)))
    rw [sub_self,he,← (restriction D).2.1 x,map_add,add_sub_cancel_left]
  · intro z x
    rw [ep,(restriction D).1.1 z x,map_add]
    change (e.hom x,e.hom x) =
      (e.hom x + H z (D.a x) - H z (D.a x),e.hom x + H z (D.a x) - H z (D.a x))
    simp
  · intro z w
    rw [eq,sub_self]
    change (0,e.hom (Q N (D.b w))) = (0,e.hom (P N z (D.b w)) -
      S.hom (e.hom (P N (z+τ) (D.b w))))
    rw [he,← map_sub,jump D.ba]

theorem derived : Specs.GeoVolumeTwo.RhPeriod.derived := by
  constructor
  · intro L S h
    let a := Cech.model L S h
    refine ⟨_,Circle.embed S ≫ a.comparisonMap,?_⟩
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,CategoryTheory.Functor.map_comp]
    exact (show IsIso ((Circle.reduction S).inv ≫ (Cech.iso L S h).hom) from inferInstance)
  intro D
  let _ := D.finU
  let u := (unitT D.ba).unit
  let t : D.U ≅ D.U :=
    { hom := ModuleCat.ofHom u.val
      inv := ModuleCat.ofHom u.inv
      hom_inv_id := by
        apply ModuleCat.hom_ext
        exact u.inv_val
      inv_hom_id := by
        apply ModuleCat.hom_ext
        exact u.val_inv }
  obtain ⟨L,S,i,h,k⟩ := RhMonodromy.realizes D.U t
  have e (x : D.U) : S.hom (i.inv x) = i.inv (T (D.b.comp D.a) x) :=
    ConcreteCategory.congr_hom (show i.inv ≫ S.hom = t.hom ≫ i.inv by
      rw [Iso.eq_comp_inv,Category.assoc,k,Iso.inv_hom_id_assoc]) x
  refine ⟨L,S,i.symm,h,e,?_⟩
  let b := ModuleCat.ofHom (variation D) ≫ i.inv
  let d := S.hom - 𝟙 (Rh.fiber L)
  have sq : i.inv ≫ d = ModuleCat.ofHom D.a ≫ b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change S.hom (i.inv x) - i.inv x = i.inv (variation D (D.a x))
    obtain ⟨p,q,_,dc,ep,eq,_⟩ := sectorRestriction D L S h i.symm e 0
    have a : Cech.ec 0 L (Cech.δ 0 L.val (p x)) = Circle.δ S (Cech.pc 0 L (p x)) :=
      Sector.differential 0 h (p x).1 (p x).2
    rw [dc,eq,ep] at a
    exact congrArg Prod.snd a.symm
  let g := mkHomFromDouble (f := ModuleCat.ofHom D.a) Rh.step (by decide)
    (i.inv ≫ (doubleXIso₀ d Rh.step).inv)
    (b ≫ (doubleXIso₁ d Rh.step (by decide)).inv)
    (by rw [double_d _ Rh.step (by decide)]; simp [reassoc_of% sq])
    (by intro j _; rw [double_d_eq_zero₀ _ Rh.step _ _ (by decide), Limits.comp_zero])
  exact ⟨g,by simp [g],by simp [g,b]⟩


private lemma addP (h : IsNilpotent N) (a b : ℂ) (x : X) :
    P N (a+b) x - P N a x = E N a (P N b x) := by
  apply dual_ext
  intro l
  let f := fun t => l (P N (a+t) x) - l (E N a (P N t x))
  have d (t : ℂ) : HasDerivAt f 0 t := by
    have k := ((dP N x l (a+t)).comp t ((hasDerivAt_id' t).const_add a)).sub
      (dP N x (l.comp (E N a)) t)
    simpa only [Function.comp_def,LinearMap.comp_apply,exp_add h,Module.End.mul_apply,
      mul_one,sub_self] using! k
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) b 0
  simp [f] at e
  rw [map_sub,sub_eq_iff_eq_add,← sub_eq_iff_eq_add]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))

private lemma connection (h : IsNilpotent N) (z : ℂ) (x : X) :
    E N z x = x + N (P N z x) := by
  rw [exp_eq h,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,
    P_natural h h N (fun _ => rfl)]

private lemma minusP (N : End ℂ X) (z : ℂ) (x : X) (l : Dual ℂ X) :
    HasDerivAt (fun t => l (P N (-t) x)) (-l (E N (-z) x)) z := by
  simpa only [Function.comp_def,mul_neg,mul_one] using!
    (dP N x l (-z)).comp z (hasDerivAt_id' z).neg

open private constG from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhStalk
theorem gluing : Specs.GeoVolumeTwo.RhPeriod.gluing := by
  intro D L S e _ he
  let A := D.b.comp D.a
  let b := ModuleCat.ofHom (variation D) ≫ e.hom
  let d := S.hom - 𝟙 (Rh.fiber L)
  have eq (x : D.U) : d (e.hom x) = b (D.a x) := by
    change S.hom (e.hom x) - e.hom x = e.hom (variation D (D.a x))
    rw [he,← (restriction D).2.1 x,map_add,add_sub_cancel_left]
  have sq : e.hom ≫ d = ModuleCat.ofHom D.a ≫ b :=
    ModuleCat.hom_ext (LinearMap.ext eq)
  let g := mkHomFromDouble (f := ModuleCat.ofHom D.a) Rh.step (by decide)
    (e.hom ≫ (doubleXIso₀ d Rh.step).inv)
    (b ≫ (doubleXIso₁ d Rh.step (by decide)).inv)
    (by rw [double_d _ Rh.step (by decide)]; simp [reassoc_of% sq])
    (by intro j _; rw [double_d_eq_zero₀ _ Rh.step _ _ (by decide), Limits.comp_zero])
  refine ⟨g,by simp [g],by simp [g,b],?_⟩
  rintro C F R u ⟨s,l,m,hs,hl,hm,h₀,h₁⟩
  refine ⟨e.hom.hom,b.hom,fun z => -((P A (-z)).comp D.b),?_,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_⟩
  · refine ⟨s.comp b.hom,l.comp e.hom.hom,m.comp b.hom,fun y => hs (b y),?_,fun y => hm (b y),?_,?_⟩
    · intro x
      have a := hl (e.hom x)
      change _ = _ - s (d (e.hom x)) at a
      rw [eq] at a
      exact a
    · intro x
      have a : (doubleXIso₀ (ModuleCat.ofHom D.a) Rh.step).inv ≫ g.f (-1) =
          e.hom ≫ (doubleXIso₀ d Rh.step).inv := by simp [g]
      change u.f (-1) (((doubleXIso₀ (ModuleCat.ofHom D.a) Rh.step).inv ≫ g.f (-1)) x) = _
      rw [a]
      exact h₀ (e.hom x)
    · intro y
      have a : (doubleXIso₁ (ModuleCat.ofHom D.a) Rh.step (by decide)).inv ≫ g.f 0 =
          b ≫ (doubleXIso₁ d Rh.step (by decide)).inv := by simp [g]
      change u.f 0 (((doubleXIso₁ (ModuleCat.ofHom D.a) Rh.step (by decide)).inv ≫ g.f 0) y) = _
      rw [a]
      exact h₁ (b y)
  · intro z x φ
    have k := (minusP A z x (φ.comp A)).const_add (φ x)
    simp only [A,connection D.ba,map_add,LinearMap.comp_apply] at k ⊢
    exact k
  · intro x
    refine ⟨constG D.U x,by simp [constG],fun n => by simp [constG],?_⟩
    intro z
    change E A (-z) (e.inv (e.hom x)) + -P A (-z) (D.b (D.a x)) = (constG D.U x).val 0
    rw [show e.inv (e.hom x) = x from ConcreteCategory.congr_hom e.hom_inv_id x,
      (restriction D).1.1]
    simp [constG,A]
  · intro z w φ
    have k := (minusP A z (D.b w) φ).neg
    simp only [A,neg_neg,connection D.ba] at k
    change HasDerivAt (fun t => φ (-P A (-t) (D.b w)))
      (φ ((Finsupp.mapRange.linearMap D.b (Finsupp.single (0:ℕ) w)) 0 - A (-P A (-z) (D.b w)))) z
    simp only [map_neg,sub_neg_eq_add]
    simpa [A] using! k
  · intro z w
    constructor
    · simp
    change -P A (-z) (D.b w) - -P A (-(z+τ)) (D.b w) =
      E A (-z) (e.inv (e.hom (variation D w)))
    rw [show e.inv (e.hom (variation D w)) = variation D w from
      ConcreteCategory.congr_hom e.hom_inv_id _,neg_sub_neg,neg_add]
    exact addP D.ba (-z) (-τ) (D.b w)
  · intro z x
    rw [he,show e.inv (e.hom (T A x)) = T A x from ConcreteCategory.congr_hom e.hom_inv_id _,
      neg_add,exp_add D.ba]
    rfl

open RhMonodromy.Sector RhMonodromy.Acyclic
set_option backward.defeqAttrib.useBackward true
private lemma zero_in : (0 : ℂ) ∈ strip B' 1 := by
  simp [strip,B',Real.pi_pos]

private def charts : Cover :=
  ⟨patch A 1,patch B' 1,patch upper 1,patch lower 1,rfl,rfl,rfl,rfl,
    Cech.cutA 1,Cech.cutB 1,upperA 1,upperB 1,lowerA 1,lowerB 1,
    ⟨0,zero_in,LogCover.p0⟩⟩

variable {L M : Rh.LS} {S : Rh.fiber L ≅ Rh.fiber L}
private def frames (h : Rh.Positive L S) : Frames charts L S where
  a := trivialize A 1 L
  b := trivialize B' 1 L
  u := trivialize upper 1 L
  v := trivialize lower 1 L
  norm y := by
    have k (x : Rh.torus) (hx : LogCover.p 0 = x) :
        LogCover.eval L 0 hx (coord B' 1 L y) =
          TopCat.Presheaf.germ L.val.obj (patch B' 1) x ⟨0,zero_in,hx⟩ y := by
      subst x
      exact coord_spec B' 1 (L := L) y 0 zero_in
    exact k _ LogCover.p0
  transition := Sector.differential 1 h

private def modelOne (h : Rh.Positive L S) : Cech.Data 1 (chooseRes L) S :=
  (Cech.data_exists 1 (chooseRes L) h).some

private def boundaryMap (h : Rh.Positive L S) :
    Rh.cell S ⟶ Rh.B.obj (chooseRes L).I :=
  Circle.embed S ≫ (modelOne h).comparisonMap

private lemma calibratedOne (h : Rh.Positive L S) :
    Calibrated (frames h) (chooseRes L).toResolution (boundaryMap h) := by
  let D := modelOne h
  let V := Rh.fiber L
  refine ⟨D.spl.comp (Circle.incl V).hom,D.lo.comp (Circle.diag V).hom,
    D.hi.comp (Circle.incl V).hom,fun y => D.split_eq (Circle.incl V y),?_,
    fun y => D.right_eq (Circle.incl V y),?_,?_⟩
  · intro x
    have a := D.left_eq (Circle.diag V x)
    have eq : Circle.δ S (Circle.diag V x) = Circle.incl V ((S.hom - 𝟙 V) x) := by
      change (x-x,S.hom x-x) = (0,S.hom x-x)
      rw [sub_self]
    rw [eq] at a
    exact a
  · intro x
    have a : (doubleXIso₀ (S.hom - 𝟙 V) Rh.step).inv ≫ (boundaryMap h).f (-1) =
        Circle.diag V ≫ D.low := by
      simp [boundaryMap,Circle.embed,Circle.square,Circle.left,D,V,Cech.Data.map_left]
    exact ConcreteCategory.congr_hom a x
  · intro y
    have a : (doubleXIso₁ (S.hom - 𝟙 V) Rh.step (by decide)).inv ≫ (boundaryMap h).f 0 =
        Circle.incl V ≫ D.high := by
      simp [boundaryMap,Circle.embed,Circle.square,Circle.right,D,V,Cech.Data.map_right]
    exact ConcreteCategory.congr_hom a y

theorem functorial : Specs.GeoVolumeTwo.RhPeriod.functorial := by
  refine ⟨charts,fun L => (chooseRes L).toResolution,fun _ _ h => boundaryMap h,?_,?_⟩
  · intro L S h
    refine ⟨?_,frames h,calibratedOne h⟩
    have := (modelOne h).comparison_quasi h
    change QuasiIso (boundaryMap h)
    unfold boundaryMap
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,CategoryTheory.Functor.map_comp]
    change IsIso ((Circle.reduction S).inv ≫ DerivedCategory.Q.map (modelOne h).comparisonMap)
    infer_instance
  · intro L M S T h k f
    refine ⟨Cech.liftMap (chooseRes L) (chooseRes M) f,
      (lift_resolution _ _ f).choose_spec,?_⟩
    intro b hb
    let v := Rh.action (L := L) (M := M) f
    have hv := intertwines L M S T h k f
    have eq : Circle.embed S ≫ Circle.onCover v hv = b ≫ Circle.embed T := by
      have a : Circle.diag _ ≫ Circle.twice v = v ≫ Circle.diag _ := rfl
      have c : Circle.incl _ ≫ Circle.twice v = v ≫ Circle.incl _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Prod.ext (map_zero v.hom) rfl
      apply from_double_hom_ext
      · apply (cancel_mono (Circle.left (Circle.δ T)).hom).mp
        simp [Circle.embed,Circle.onCover,Circle.square,Circle.left,Circle.right,reassoc_of% hb.1,a,v]
      · apply (cancel_mono (Circle.right (Circle.δ T)).hom).mp
        simp [Circle.embed,Circle.onCover,Circle.square,Circle.left,Circle.right,reassoc_of% hb.2,c,v]
    obtain ⟨H⟩ := Cech.natural_homotopy (modelOne h) (modelOne k) f hv
    have t := H.compLeft (Circle.embed S)
    unfold boundaryMap
    rw [Category.assoc,← Category.assoc b,← eq,Category.assoc]
    exact ⟨t⟩

/-- The homotopy used in gluing is itself natural before taking cohomology. -/
theorem homotopy_natural {D B : Diagram} (f : Arrow D B) (z : ℂ) (w : D.W) :
    f.u (-P (D.b.comp D.a) (-z) (D.b w)) = -P (B.b.comp B.a) (-z) (B.b (f.w w)) := by
  rw [map_neg,(natural D B f).2.2.2,f.cb]

section Local
variable [FiniteDimensional ℂ X]

/-- Product rule in the log coordinate for a moving section. -/
private theorem gauge {f : ℂ → X} {v : X} {z : ℂ} (h : IsNilpotent N)
    (hf : ∀ l : Dual ℂ X, HasDerivAt (fun t => l (f t)) (l v) z)
    (l : Dual ℂ X) :
    HasDerivAt (fun t => l (E N t (f t))) (l (E N z (v + N (f z)))) z := by
  let B := Module.finBasis ℂ X
  have d (i) : HasDerivAt (fun t => l (E N t (B i))) (l (E N z (N (B i)))) z := by
    have a := (dP N (N (B i)) l z).const_add (l (B i))
    simpa only [exp_eq h,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,map_add] using! a
  have k := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf (B.coord i)).mul (d i))
  have expand (g : Dual ℂ X) (x : X) : ∑ i, B.coord i x * g (B i) = g x := by
    simpa only [map_sum,map_smul,smul_eq_mul] using! congrArg g (B.sum_repr x)
  have e (x : X) (t : ℂ) : ∑ i, B.coord i x * l (E N t (B i)) = l (E N t x) :=
    expand (l.comp (E N t)) x
  have a : ∑ i, B.coord i (f z) * l (E N z (N (B i))) = l (E N z (N (f z))) :=
    expand ((l.comp (E N z)).comp N) _
  simp only [Pi.mul_apply,sum_add_distrib,e,a] at k
  simpa only [map_add] using! k

omit [FiniteDimensional ℂ X] in
private lemma inverseE (h : IsNilpotent N) (z : ℂ) (x : X) : E N (-z) (E N z x) = x := by
  change (E N (-z) * E N z) x = x
  rw [← exp_add h,neg_add_cancel,E_zero h]; rfl

/-- Exactness on the left of the local horizontal resolution, in the
original Laurent frame. In particular this holds on all four strips. -/
theorem horizontal_kernel (h : IsNilpotent N) {s : Set ℂ} (o : IsOpen s)
    (c : IsPreconnected s) {a : ℂ} (ha : a ∈ s) (f : ℂ → X)
    (hf : ∀ z ∈ s, ∀ l : Dual ℂ X, HasDerivAt (fun t => l (f t)) (l (-N (f z))) z) :
    ∃! x, ∀ z ∈ s, f z = E N (-z) x := by
  refine ⟨E N a (f a),?_,?_⟩
  · intro z hz
    have e : E N z (f z) = E N a (f a) := by
      apply dual_ext
      intro l
      have d (w) (hw : w ∈ s) : HasDerivAt (fun t => l (E N t (f t))) 0 w := by
        simpa using gauge h (hf w hw) l
      exact o.is_const_of_deriv_eq_zero c (fun w hw => (d w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (d w hw).deriv) hz ha
    rw [← e,inverseE h]
  · intro x hx
    rw [hx a ha]
    simpa using (inverseE h (-a) x).symm

/-- Exactness on the right on small log disks. Solve in the flat frame
by scalar holomorphic primitives, then undo the gauge. -/
theorem horizontal_surjective (h : IsNilpotent N) (a : ℂ) (r : ℝ) (v : ℂ → X)
    (hv : ∀ z ∈ Metric.ball a r, ∃ w, ∀ l : Dual ℂ X,
      HasDerivAt (fun t => l (v t)) (l w) z) :
    ∃ f : ℂ → X, ∀ z ∈ Metric.ball a r, ∀ l : Dual ℂ X,
      HasDerivAt (fun t => l (f t)) (l (v z - N (f z))) z := by
  let B := Module.finBasis ℂ X
  have dx (i) : DifferentiableOn ℂ (fun t => B.coord i (E N t (v t))) (Metric.ball a r) := by
    intro z hz
    obtain ⟨w,hw⟩ := hv z hz
    exact (gauge h hw _).differentiableAt.differentiableWithinAt
  choose g hg using fun i => (dx i).isExactOn_ball
  let u := fun t => ∑ i, g i t • B i
  have du (z) (hz : z ∈ Metric.ball a r) (l : Dual ℂ X) :
      HasDerivAt (fun t => l (u t)) (l (E N z (v z))) z := by
    have k := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hg i z hz).mul_const (l (B i)))
    have e : ∑ i, B.coord i (E N z (v z)) * l (B i) = l (E N z (v z)) := by
      simpa only [map_sum,map_smul,smul_eq_mul] using! congrArg l (B.sum_repr (E N z (v z)))
    rw [e] at k
    simpa only [u,map_sum,map_smul,smul_eq_mul] using! k
  refine ⟨fun t => E N (-t) (u t),?_⟩
  intro z hz l
  have dn : ∀ m : Dual ℂ X, HasDerivAt (fun t => m (u (-t))) (m (-E N z (v z))) (-z) := by
    intro m
    simpa only [map_neg,Function.comp_def,neg_neg,mul_neg,mul_one] using!
      (du z hz m).comp_of_eq (-z) (hasDerivAt_id' (-z)).neg (neg_neg z).symm
  have k := (gauge h dn l).comp z (hasDerivAt_id' z).neg
  have comm : E N (-z) (N (u z)) = N (E N (-z) (u z)) := by
    rw [connection h,connection h,← P_natural h h N (fun _ => rfl),map_add]
  simpa only [Function.comp_def,neg_neg,map_add,map_neg,inverseE h,comm,mul_neg,mul_one,
    neg_add_rev,sub_eq_add_neg,add_comm] using! k
end Local
end GeoVolumeTwo.RhPeriod
