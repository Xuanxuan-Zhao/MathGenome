import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhBlocks
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhStalk
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhOpen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhPeriod
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace GeoVolumeTwo.DOP04
open PowerSeries Module RhPeriod
set_option backward.isDefEq.respectTransparency false

section
variable {A : Type} [Ring A] [Algebra ℂ A] {a : A}

lemma cut {n : ℕ} (h : a ^ n = 0) (p : Polynomial ℂ) :
    Polynomial.aeval a (trunc n (p : PowerSeries ℂ)) = Polynomial.aeval a p := by
  have hd : Polynomial.X ^ n ∣ trunc n (p : PowerSeries ℂ) - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    rw [Polynomial.coeff_sub, coeff_trunc, ite_eq_left hi]
    simp
  obtain ⟨q,hq⟩ := hd
  apply sub_eq_zero.mp
  rw [← map_sub,hq,map_mul,map_pow,Polynomial.aeval_X,h,zero_mul]

def evaluate (h : IsNilpotent a) : PowerSeries ℂ →ₐ[ℂ] A where
  toFun f := Polynomial.aeval a (trunc (nilpotencyClass a + 2) f)
  map_zero' := by simp
  map_one' := by simp [trunc_one]
  map_add' := by intros; simp
  map_mul' f g := by
    rw [← trunc_trunc_mul_trunc,← Polynomial.coe_mul,cut
      (pow_eq_zero_of_le (Nat.le_add_right _ 2) (pow_nilpotencyClass h)),map_mul]
  commutes' c := by rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      trunc_C,Polynomial.aeval_C]

lemma atX (h : IsNilpotent a) : evaluate h X = a := by
  change Polynomial.aeval a (trunc (_ + 2) X) = _
  rw [trunc_X, Polynomial.aeval_X]

lemma onPoly (F : PowerSeries ℂ →ₐ[ℂ] A) (p : Polynomial ℂ) :
    F (p : PowerSeries ℂ) = Polynomial.aeval (F X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add,map_add,hp,hq,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,map_mul,map_pow,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X]
    congr 1
    simpa [PowerSeries.algebraMap_apply] using F.commutes c

lemma series_sum (F : PowerSeries ℂ →ₐ[ℂ] A) {n : ℕ} (h : (F X)^n = 0)
    (f : PowerSeries ℂ) :
    F f = ∑ i ∈ Finset.range n, coeff i f • (F X)^i := by
  conv => lhs; rw [eq_X_pow_mul_shift_add_trunc n f]
  rw [map_add,map_mul,map_pow,h,zero_mul,zero_add,onPoly,Polynomial.aeval_def,
    eval₂_trunc_eq_sum_range]
  simp only [Algebra.smul_def]

lemma series_nil (F : PowerSeries ℂ →ₐ[ℂ] A) (h : IsNilpotent (F X))
    {f : PowerSeries ℂ} (hf : constantCoeff f = 0) : IsNilpotent (F f) := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hf
  rw [map_mul]
  exact ((Commute.all X g).map F).isNilpotent_mul_right h

lemma series_comp (F : PowerSeries ℂ →ₐ[ℂ] A) {g : PowerSeries ℂ}
    (hg : HasSubst g) (h : IsNilpotent (F g)) (f : PowerSeries ℂ) :
    F (f.subst g) = evaluate h f := by
  let G := F.comp (substAlgHom hg)
  have e : G X = F g := by simp [G,substAlgHom_X]
  obtain ⟨n,hn⟩ := (show ∃ n : ℕ, (F g)^n = 0 from h)
  rw [← coe_substAlgHom hg]
  change G f = _
  rw [series_sum G (show (G X)^n = 0 by rw [e,hn]),
      series_sum (evaluate h) (show (evaluate h X)^n = 0 by rw [atX,hn]), e, atX]
end

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {N : End ℂ V}

lemma exp_eval (h : IsNilpotent N) :
    evaluate (h.smul (-τ)) (exp ℂ) = T N := by
  rw [series_sum _ (show (evaluate (h.smul (-τ)) X)^nilpotencyClass N = 0 by
    rw [atX,smul_pow,pow_nilpotencyClass h,smul_zero]), atX]
  unfold T E
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_exp, map_div₀,map_one,map_natCast,smul_pow,smul_smul]
  congr 1
  ring

lemma nil_X (h : IsNilpotent N) : IsNilpotent (evaluate h X) := by rwa [atX]

lemma nil_log (h : IsNilpotent N) : IsNilpotent (evaluate h (log ℂ)) :=
  series_nil _ (nil_X h) constantCoeff_log

lemma nil_delta (h : IsNilpotent N) : IsNilpotent (T N - 1) := by
  rw [← exp_eval h, ← map_one (evaluate (h.smul (-τ))), ← map_sub]
  exact series_nil _ (nil_X _) (by simp)

lemma eval_congr {M : End ℂ V} (h : IsNilpotent N) (k : IsNilpotent M) (e : N = M) :
    evaluate h = evaluate k := by subst M; rfl

lemma recover (h : IsNilpotent N) :
    evaluate (nil_delta h) (log ℂ) = (-τ) • N := by
  let F := evaluate (h.smul (-τ))
  have k : IsNilpotent (F (exp ℂ - 1)) :=
    series_nil _ (nil_X _) (by simp)
  have e := series_comp F HasSubst.exp_sub_one k (log ℂ)
  rw [subst_log_exp_sub_one, show F X = (-τ) • N from atX _] at e
  have eq : F (exp ℂ - 1) = T N - 1 := by rw [map_sub,map_one]; exact congrArg (· - 1) (exp_eval h)
  rw [eval_congr k (nil_delta h) eq] at e
  exact e.symm

def residue (h : IsNilpotent N) := (-τ)⁻¹ • evaluate h (log ℂ)

lemma nil_residue (h : IsNilpotent N) : IsNilpotent (residue h) := (nil_log h).smul _

lemma realize (h : IsNilpotent N) : T (residue h) = 1 + N := by
  have e := series_comp (evaluate h) HasSubst.log (nil_log h) (exp ℂ)
  rw [subst_exp_log,map_add,map_one,atX] at e
  rw [← exp_eval (nil_residue h)]
  have eq : (-τ) • residue h = evaluate h (log ℂ) :=
    smul_inv_smul₀ (neg_ne_zero.mpr tau_ne) _
  rw [eval_congr _ (nil_log h) eq]
  exact e.symm

variable {M : End ℂ W}

lemma series_natural (h : IsNilpotent N) (k : IsNilpotent M)
    (u : V →ₗ[ℂ] W) (e : ∀ x, u (N x) = M (u x)) (f : PowerSeries ℂ) (x : V) :
    u (evaluate h f x) = evaluate k f (u x) := by
  let n := max (nilpotencyClass N) (nilpotencyClass M)
  rw [series_sum _ (show (evaluate h X)^n = 0 by
        rw [atX]; exact pow_eq_zero_of_le (le_max_left _ _) (pow_nilpotencyClass h)),
      series_sum (evaluate k) (show (evaluate k X)^n = 0 by
        rw [atX]; exact pow_eq_zero_of_le (le_max_right _ _) (pow_nilpotencyClass k)),
      atX,atX]
  have p (i : ℕ) : u ((N^i) x) = (M^i) (u x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,e,ih]
  simp only [LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul,p]

lemma log_natural (h : IsNilpotent N) (k : IsNilpotent M) (u : V →ₗ[ℂ] W)
    (e : ∀ x, u (T N x) = T M (u x)) (x : V) : u (N x) = M (u x) := by
  have a := series_natural (nil_delta h) (nil_delta k) u (by intro y; simp [e]) (log ℂ) x
  rw [recover h,recover k,LinearMap.smul_apply,LinearMap.smul_apply,map_smul] at a
  exact smul_right_injective W (neg_ne_zero.mpr tau_ne) a

open private GeoVolumeTwo.RhPeriod.exp_eq GeoVolumeTwo.RhPeriod.unitQ
  GeoVolumeTwo.RhPeriod.P_natural from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhPeriod

lemma flip_nil (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V) (h : IsNilpotent (b.comp a)) :
    IsNilpotent (a.comp b) := by
  obtain ⟨n,hn⟩ := h
  have p (i : ℕ) (w : W) : ((a.comp b)^(i+1)) w = a (((b.comp a)^i) (b w)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',End.mul_apply,ih,pow_succ',End.mul_apply]
      rfl
  exact ⟨n+1,by ext w; rw [p,hn]; simp⟩

lemma Q_inj (h : IsNilpotent N) : Function.Injective (Q N) := by
  obtain ⟨u,hu⟩ := GeoVolumeTwo.RhPeriod.unitQ h
  rw [← hu]
  exact Function.LeftInverse.injective (g := (↑u⁻¹ : End ℂ V))
    (fun x => by change ((↑u⁻¹ : End ℂ V) * ↑u) x = x; rw [Units.inv_mul]; rfl)

lemma invert (c : V →ₗ[ℂ] W) (v : W →ₗ[ℂ] V) (h : IsNilpotent (v.comp c)) :
    ∃ b : W →ₗ[ℂ] V, b.comp c = residue h ∧ IsNilpotent (b.comp c) ∧
      IsNilpotent (c.comp b) ∧ (Q (b.comp c)).comp b = v := by
  let R := residue h
  have r : IsNilpotent R := nil_residue h
  obtain ⟨u,hu⟩ := GeoVolumeTwo.RhPeriod.unitQ r
  let b := (↑u⁻¹ : End ℂ V).comp v
  have e : (Q R).comp b = v := by
    rw [← hu]
    change (↑u * (↑u⁻¹ : End ℂ V)).comp v = v
    rw [Units.mul_inv]; rfl
  have eq : b.comp c = R := by
    have j := realize h
    change E R (-τ) = _ at j
    rw [GeoVolumeTwo.RhPeriod.exp_eq r, add_right_inj] at j
    ext x
    apply Q_inj r
    change ((Q R).comp b) (c x) = (Q R * R) x
    rw [e]
    exact (congrArg (fun t : End ℂ V => t x) j).symm
  have k : IsNilpotent (b.comp c) := eq.symm ▸ r
  exact ⟨b,eq,k,flip_nil c b k,by rw [eq]; exact e⟩

open RhBlocks
lemma lift_variation (D B : Diagram) (u : D.U →ₗ[ℂ] B.U) (w : D.W →ₗ[ℂ] B.W)
    (ca : ∀ x, w (D.a x) = B.a (u x))
    (cv : ∀ y, u (variation D y) = variation B (w y)) :
    ∀ y, u (D.b y) = B.b (w y) := by
  have e : ∀ x, u (T (D.b.comp D.a) x) = T (B.b.comp B.a) (u x) := by
    intro x
    rw [← (restriction D).2.1,← (restriction B).2.1,map_add,cv,ca]
  intro y
  apply Q_inj B.ba
  rw [Q,← GeoVolumeTwo.RhPeriod.P_natural D.ba B.ba u (log_natural D.ba B.ba u e)]
  exact cv y

end GeoVolumeTwo.DOP04
end

noncomputable section
namespace GeoVolumeTwo.DOP04
open AnalyticD CategoryTheory RhBlocks RhPeriod Module RH
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem horizontal : Specs.GeoVolumeTwo.DOP04.horizontal := RhOpen.equivalence

variable {D B : Diagram} {A C : Disks.Diagram} {F : I → Vec} {Y Z : Vec}

lemma SumChart.ext (p : SumChart F Y) (f g : Y →ₗ[ℂ] Z)
    (e : ∀ i x, f (p.inc i x) = g (p.inc i x)) : f = g :=
  (p.lift Z (fun i => g.comp (p.inc i))).unique e (fun _ _ => rfl)

lemma makeChart (F : I → Vec) (fin : ∀ i, FiniteDimensional ℂ (F i))
    (hs : {i | Nontrivial (F i)}.Finite) :
    ∃ Y : Vec, FiniteDimensional ℂ Y ∧ Nonempty (SumChart F Y) := by
  classical
  let G := fun i => ↥(F i)
  let J := {i | Nontrivial (F i)}
  let : Fintype J := hs.fintype
  let : ∀ i : J, FiniteDimensional ℂ (G i.val) := fun i => fin _
  let t := LinearMap.pi fun i : J => DirectSum.component ℂ I G i.val
  have ht : Function.Injective t := by
    intro x y e
    apply DirectSum.ext
    intro i
    by_cases h : Nontrivial (F i)
    · exact congrFun e ⟨i,h⟩
    · have := not_nontrivial_iff_subsingleton.mp h
      exact Subsingleton.elim (x i : F i) (y i)
  refine ⟨ModuleCat.of ℂ (DirectSum I G),FiniteDimensional.of_injective t ht,
    ⟨⟨DirectSum.lof ℂ I G,?_,?_⟩⟩⟩
  · intro i x y e
    have a := congrArg (fun z : DirectSum I G => z i) e
    change (DirectSum.of G i x) i = (DirectSum.of G i y) i at a
    rwa [DirectSum.of_eq_same,DirectSum.of_eq_same] at a
  · intro Y g
    refine ⟨DirectSum.toModule ℂ I Y g,DirectSum.toModule_lof ℂ,?_⟩
    intro f hf
    apply DirectSum.linearMap_ext ℂ
    intro i
    ext x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,DirectSum.toModule_lof]
    exact hf i x

def eig : I → ℂ
  | none => 1
  | some α => multiplier α

lemma eig_ne (i : I) : eig i ≠ 0 := by
  cases i
  · exact one_ne_zero
  · exact Complex.exp_ne_zero _

lemma eig_root (i : I) : eig i = Complex.exp (-τ * root i) := by
  cases i <;> simp [eig,root,multiplier]

lemma eig_inj : Function.Injective eig := by
  intro i j h
  rw [eig_root,eig_root,Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k,hk⟩ := h
  have a : wt (i,k) = wt (j,0) := by
    change root i + (k:ℂ) = root j + ((0:ℤ):ℂ)
    apply mul_left_cancel₀ tau_ne
    change -τ * root i = -τ * root j + (k:ℂ) * τ at hk
    push_cast
    linear_combination -hk
  exact congrArg Prod.fst (wt_inj a)

lemma eig_surj (z : ℂ) (hz : z ≠ 0) : ∃ i, eig i = z := by
  obtain ⟨⟨i,k⟩,h⟩ := wt_surj (Complex.log z / -τ)
  refine ⟨i,?_⟩
  rw [eig_root,← Complex.exp_log hz,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k,?_⟩
  change root i + (k:ℂ) = _ at h
  have e := (eq_div_iff (neg_ne_zero.mpr tau_ne)).mp h
  change _ = _ + _ * τ
  linear_combination e

def loop (D : Diagram) (i : I) : End ℂ (near D i) := 1 + (vary D i).comp (can D i)

lemma loop_zero (D : Diagram) : loop D none = T (D.b.comp D.a) := by
  apply LinearMap.ext
  exact (restriction D).2.1

lemma loop_some (D : Diagram) (α : Index) :
    loop D (some α) = multiplier α • T (D.N α) := by
  change (1 : End ℂ (D.V α)) + (multiplier α • T (D.N α) - 1) = _
  abel

lemma loop_nil (D : Diagram) (i : I) : IsNilpotent (loop D i - eig i • 1) := by
  cases i with
  | none => rw [loop_zero,eig,one_smul]; exact nil_delta D.ba
  | some α =>
    rw [loop_some,eig,← smul_sub]
    exact (nil_delta (D.nil α)).smul _

lemma away {X : Vec} {t : End ℂ X} {a b : ℂ}
    (h : IsNilpotent (t - a • 1)) (e : a ≠ b) : IsUnit (t - b • 1) := by
  rw [show t - b • 1 = (t - a • 1) + (a-b) • 1 by rw [sub_smul]; abel]
  rw [add_comm]
  apply IsNilpotent.isUnit_add_left_of_commute h
  · exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr e)).map (algebraMap ℂ (End ℂ X))
  · exact (Commute.one_right _).smul_right _

open private GeoVolumeTwo.RhPeriod.dP GeoVolumeTwo.RhPeriod.exp_eq GeoVolumeTwo.RhPeriod.exp_add
  GeoVolumeTwo.RhPeriod.E_zero from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhPeriod

lemma flow : Flow := by
  intro X α N h
  constructor
  · simp [solution,GeoVolumeTwo.RhPeriod.E_zero h]
  constructor
  · intro z
    have u : IsUnit (RhPeriod.E N (-z)) := by
      refine ⟨⟨RhPeriod.E N (-z),RhPeriod.E N z,?_,?_⟩,rfl⟩ <;>
        simp [← GeoVolumeTwo.RhPeriod.exp_add h,GeoVolumeTwo.RhPeriod.E_zero h]
    rw [solution,Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero (-z * α))).map (algebraMap ℂ (End ℂ X))).mul u
  intro x l z
  have d (s : ℂ) : HasDerivAt (fun t => l (RhPeriod.E N t x))
      (l (RhPeriod.E N s (N x))) s := by
    have a := (GeoVolumeTwo.RhPeriod.dP N (N x) l s).const_add (l x)
    convert a using 1
    funext t
    rw [GeoVolumeTwo.RhPeriod.exp_eq h,LinearMap.add_apply,End.one_apply,End.mul_apply,map_add]
  have a := (d (-z)).comp z (hasDerivAt_id' z).neg
  have b := (Complex.hasDerivAt_exp (-z * α)).comp z ((hasDerivAt_id' z).neg.mul_const α)
  simp only [solution,LinearMap.smul_apply,map_smul,smul_eq_mul,map_neg,map_add]
  convert b.mul a using 1
  · rfl
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

lemma transport (p : Gluing D A) : Transport p := by
  have e (i) (x : near D i) : (Disks.mon A).hom (p.n.inc i x) =
      p.n.inc i (loop D i x) := by
    change p.n.inc i x + A.v (A.c (p.n.inc i x)) = p.n.inc i (x + vary D i (can D i x))
    rw [p.c,p.v,map_add]
  constructor
  · intro x
    rw [e,loop_zero]
    simp [solution,T]
    rfl
  constructor
  · intro α x
    rw [e,loop_some]
    rfl
  · intro w
    exact ⟨Q (D.b.comp D.a) (D.b w),
      ((restriction D).1.2.2.2.2.2 (D.b w)).2,p.v none w⟩


lemma makeGluing (D : Diagram) : ∃ A, Nonempty (Gluing D A) := by
  have fs := (D.support.image (@some Index)).insert none
  obtain ⟨X,hX,⟨p⟩⟩ := makeChart (near D)
    (by rintro (_|α); exact D.finU; exact D.finV α)
    (fs.subset (by rintro (_|α) h; exact Set.mem_insert _ _; exact Set.mem_insert_of_mem _ ⟨α,h,rfl⟩))
  obtain ⟨Y,hY,⟨q⟩⟩ := makeChart (van D)
    (by rintro (_|α); exact D.finW; exact D.finV α)
    (fs.subset (by rintro (_|α) h; exact Set.mem_insert _ _; exact Set.mem_insert_of_mem _ ⟨α,h,rfl⟩))
  obtain ⟨c,hc,_⟩ := p.lift Y fun i => (q.inc i).comp (can D i)
  obtain ⟨v,hv,_⟩ := q.lift X fun i => (p.inc i).comp (vary D i)
  have u (i : I) : IsUnit (loop D i) := by
    simpa using away (loop_nil D i) (eig_ne i)
  let inv (i : I) := (↑((u i).unit⁻¹) : End ℂ (near D i))
  obtain ⟨r,hr,_⟩ := p.lift X fun i => (p.inc i).comp (inv i)
  let t : End ℂ X := 1 + v.comp c
  have ht (i : I) (x : near D i) : t (p.inc i x) = p.inc i (loop D i x) := by
    simp only [t,loop,LinearMap.add_apply,End.one_apply,LinearMap.comp_apply,hc,hv,map_add]
  have e : r.comp t = LinearMap.id := by
    apply p.ext
    intro i x
    rw [LinearMap.comp_apply,ht,hr,LinearMap.comp_apply]
    have a : inv i * loop D i = 1 := (u i).unit.inv_val
    rw [← End.mul_apply,a]; rfl
  have j : Function.Injective t := Function.LeftInverse.injective
    (g := r) (fun x => LinearMap.congr_fun e x)
  refine ⟨⟨X,Y,hX,hY,ModuleCat.ofHom c,ModuleCat.ofHom v,?_⟩,⟨⟨p,q,hc,hv⟩⟩⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨j,LinearMap.surjective_of_injective j⟩

lemma powers {t : End ℂ Y} {s : End ℂ Z} (f : Y →ₗ[ℂ] Z)
    (h : ∀ x, s (f x) = f (t x)) (a : ℂ) (n : ℕ) (x : Y) :
    ((s - a • 1)^n) (f x) = f (((t - a • 1)^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,ih]
    simp [h]

lemma SumChart.range (p : SumChart F Y) (t : End ℂ Y) (s : ∀ i, End ℂ (F i))
    (e : ∀ i x, t (p.inc i x) = p.inc i (s i x))
    (h : ∀ i, IsNilpotent (s i - eig i • 1)) (i : I) :
    LinearMap.range (p.inc i) = t.maxGenEigenspace (eig i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := h i
    exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨n, by rw [powers _ (e i),hn]; simp⟩
  intro x hx
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (p.inc i)
    (LinearMap.ker_eq_bot.mpr (p.inj i))
  let d := (t - eig i • 1)^n
  let l : End ℂ Y := 1 - (p.inc i).comp r
  have aux (j : I) : ∃ g : F j →ₗ[ℂ] Y, ∀ y, g (((s j - eig i • 1)^n) y) = l (p.inc j y) := by
    by_cases a : j = i
    · subst j
      refine ⟨0,fun y => ?_⟩
      have b : r (p.inc i y) = y := LinearMap.congr_fun hr y
      simp [l,b]
    obtain ⟨u,hu⟩ := (away (h j) (eig_inj.ne a)).pow n
    refine ⟨(l.comp (p.inc j)).comp (↑u⁻¹ : End ℂ (F j)),fun y => ?_⟩
    rw [LinearMap.comp_apply,← hu,← End.mul_apply,Units.inv_mul]; rfl
  choose g hg using aux
  obtain ⟨f,hf,_⟩ := p.lift Y g
  have a : f.comp d = l := by
    apply p.ext
    intro j y
    rw [LinearMap.comp_apply,show d (p.inc j y) = _ from powers _ (e j) (eig i) n y,hf,hg]
  have b := LinearMap.congr_fun a x
  change f (((t - eig i • 1)^n) x) = x - p.inc i (r x) at b
  rw [hn,map_zero] at b
  exact ⟨r x,(sub_eq_zero.mp b.symm).symm⟩


def monN (A : Disks.Diagram) : End ℂ A.near := 1 + A.v.hom.comp A.c.hom
def monW (A : Disks.Diagram) : End ℂ A.van := 1 + A.c.hom.comp A.v.hom

lemma Gluing.rangeN (p : Gluing D A) (i : I) :
    LinearMap.range (p.n.inc i) = (monN A).maxGenEigenspace (eig i) := by
  apply p.n.range _ (loop D) _ (loop_nil D)
  intro j x
  change p.n.inc j x + A.v (A.c (p.n.inc j x)) = p.n.inc j (x + vary D j (can D j x))
  rw [p.c,p.v,map_add]

lemma Gluing.rangeW (p : Gluing D A) (i : I) :
    LinearMap.range (p.w.inc i) = (monW A).maxGenEigenspace (eig i) := by
  apply p.w.range _ (fun j => 1 + (can D j).comp (vary D j))
  · intro j x
    change p.w.inc j x + A.c (A.v (p.w.inc j x)) = p.w.inc j (x + can D j (vary D j x))
    rw [p.v,p.c,map_add]
  · rintro (_|α)
    · rw [eig,one_smul,add_sub_cancel_left]
      apply flip_nil
      have t := loop_nil D none
      rw [loop,eig,one_smul,add_sub_cancel_left] at t
      exact t
    · exact loop_nil D (some α)

lemma blockMap {Y' Z' : Vec} (t : End ℂ Y) (s : End ℂ Z) (f : Y →ₗ[ℂ] Z)
    (hf : ∀ x, s (f x) = f (t x)) (a : ℂ)
    (u : Y' →ₗ[ℂ] Y) (v : Z' →ₗ[ℂ] Z)
    (hu : LinearMap.range u = t.maxGenEigenspace a)
    (hv : LinearMap.range v = s.maxGenEigenspace a) (iv : Function.Injective v) :
    ∃ g : Y' →ₗ[ℂ] Z', ∀ x, f (u x) = v (g x) := by
  obtain ⟨r,hr⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr iv)
  refine ⟨r.comp (f.comp u),fun x => ?_⟩
  have h : f (u x) ∈ LinearMap.range v := by
    rw [hv,End.mem_maxGenEigenspace]
    obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace t a _).mp (hu ▸ LinearMap.mem_range_self u x)
    exact ⟨n,by rw [powers f hf,hn,map_zero]⟩
  obtain ⟨y,hy⟩ := h
  simp only [LinearMap.comp_apply,← hy]
  rw [show r (v y) = y from LinearMap.congr_fun hr y]

lemma forward (p : Gluing D A) (q : Gluing B C) (g : Arrow D B) :
    ∃! f : Disks.Arrow A C, Agrees p q g f := by
  obtain ⟨u,hu,_⟩ := p.n.lift C.near (fun i => (q.n.inc i).comp (nmap g i))
  obtain ⟨w,hw,_⟩ := p.w.lift C.van (fun i => (q.w.inc i).comp (wmap g i))
  have ca : A.c ≫ ModuleCat.ofHom w = ModuleCat.ofHom u ≫ C.c := by
    apply ModuleCat.hom_ext
    apply p.n.ext
    intro i x
    change w (A.c _) = C.c (u _)
    rw [p.c,hw,hu,LinearMap.comp_apply,LinearMap.comp_apply,q.c]
    cases i with
    | none => exact congrArg (q.w.inc none) (g.ca x)
    | some α => rfl
  have cv : A.v ≫ ModuleCat.ofHom u = ModuleCat.ofHom w ≫ C.v := by
    apply ModuleCat.hom_ext
    apply p.w.ext
    intro i x
    change u (A.v _) = C.v (w _)
    rw [p.v,hu,hw,LinearMap.comp_apply,LinearMap.comp_apply,q.v]
    cases i with
    | none => exact congrArg (q.n.inc none) ((natural D B g).2.1 x)
    | some α =>
      apply congrArg (q.n.inc (some α))
      have a : ∀ y, g.v α (T (D.N α) y) = T (B.N α) (g.v α y) := by
        intro y
        rw [← exp_eval (D.nil α),← exp_eval (B.nil α)]
        exact series_natural _ _ _ (by intro z; simp [g.cn]) _ _
      have j (y : D.V α) : g.v α (multiplier α • T (D.N α) y - y) = multiplier α • T (B.N α) (g.v α y) - g.v α y := by rw [map_sub,map_smul,a]
      exact j x
  refine ⟨⟨ModuleCat.ofHom u,ModuleCat.ofHom w,ca,cv⟩,⟨hu,hw⟩,fun f hf => ?_⟩
  exact Disks.Arrow.ext (ModuleCat.hom_ext (p.n.ext f.u.hom u
    (fun i x => (hf.1 i x).trans (hu i x).symm))) (ModuleCat.hom_ext (p.w.ext f.w.hom w
    (fun i x => (hf.2 i x).trans (hw i x).symm)))

lemma backward (p : Gluing D A) (q : Gluing B C) (f : Disks.Arrow A C) :
    ∃! g : Arrow D B, Agrees p q g f := by
  have a (x : A.near) : f.w (A.c x) = C.c (f.u x) := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom f.can) x
  have b (x : A.van) : f.u (A.v x) = C.v (f.w x) := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom f.var) x
  have hn (x) : monN C (f.u x) = f.u (monN A x) := by
    change _ + _ = f.u (x + A.v (A.c x))
    rw [map_add,b,a]; rfl
  have hw (x) : monW C (f.w x) = f.w (monW A x) := by
    change _ + _ = f.w (x + A.c (A.v x))
    rw [map_add,a,b]; rfl
  choose u hu using fun i => blockMap _ _ f.u.hom hn _ _ _ (p.rangeN i) (q.rangeN i) (q.n.inj i)
  choose w hw' using fun i => blockMap _ _ f.w.hom hw _ _ _ (p.rangeW i) (q.rangeW i) (q.w.inj i)
  change ∀ i x, f.u (p.n.inc i x) = _ at hu
  change ∀ i x, f.w (p.w.inc i x) = _ at hw'
  have ca (i) (x) : w i (can D i x) = can B i (u i x) := by
    apply q.w.inj i
    rw [← hw',← p.c,a,hu,q.c]
  have cv (i) (x) : u i (vary D i x) = vary B i (w i x) := by
    apply q.n.inj i
    rw [← hu,← p.v,b,hw',q.v]
  have cn (α : Index) (x : D.V α) : u (some α) (D.N α x) = B.N α (u (some α) x) := by
    apply log_natural (D.nil α) (B.nil α) (u (some α)) _ x
    intro y
    let r : D.V α →ₗ[ℂ] B.V α := u (some α)
    have k (z : D.V α) : r (multiplier α • T (D.N α) z - z) = multiplier α • T (B.N α) (r z) - r z := by
      have a := cv (some α) (can D (some α) z)
      rw [ca] at a
      exact a
    have a := k y
    rw [map_sub,map_smul,sub_left_inj] at a
    exact smul_right_injective (B.V α) (show multiplier α ≠ 0 from eig_ne (some α)) a
  let g : Arrow D B := ⟨u none,w none,fun α => u (some α),ca none,
    lift_variation D B _ _ (ca none) (cv none),cn⟩
  have hg : Agrees p q g f := by
    constructor
    · rintro (_|α) x <;> exact hu _ x
    · rintro (_|α) x
      · exact hw' _ x
      · exact (hw' _ x).trans (congrArg (q.w.inc (some α)) (ca (some α) x))
  refine ⟨g,hg,fun k hk => ?_⟩
  apply RhBlocks.Arrow.ext
  · exact LinearMap.ext fun x => q.n.inj none ((hk.1 none x).symm.trans (hg.1 none x))
  · exact LinearMap.ext fun x => q.w.inj none ((hk.2 none x).symm.trans (hg.2 none x))
  · exact funext fun α => LinearMap.ext fun x => q.n.inj (some α)
      ((hk.1 (some α) x).symm.trans (hg.1 (some α) x))


abbrev sp (t : End ℂ Y) (i : I) : Vec :=
  ModuleCat.of ℂ (t.maxGenEigenspace (eig i))

lemma spectrumChart [FiniteDimensional ℂ Y] (t : End ℂ Y) (ht : Function.Injective t)
    (f : ∀ i, F i →ₗ[ℂ] Y) (hf : ∀ i, Function.Injective (f i))
    (hr : ∀ i, LinearMap.range (f i) = t.maxGenEigenspace (eig i)) :
    ∃ p : SumChart F Y, p.inc = f := by
  classical
  let U := fun i => t.maxGenEigenspace (eig i)
  have top : ⨆ i, U i = ⊤ := by
    apply top_unique
    rw [← t.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro μ
    by_cases e : μ = 0
    · subst μ
      intro x hx
      obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
      rw [zero_smul,sub_zero] at hn
      have hi : Function.Injective ⇑(t^n) := by
        clear hn
        induction n with
        | zero => exact Function.injective_id
        | succ n ih => rw [pow_succ']; exact ht.comp ih
      rw [hi (hn.trans (map_zero _).symm)]
      exact zero_mem _
    obtain ⟨i,rfl⟩ := eig_surj μ e
    exact le_iSup U i
  have h : DirectSum.IsInternal U :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (t.independent_maxGenEigenspace.comp eig_inj) top
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h
  refine ⟨⟨f,hf,?_⟩,rfl⟩
  intro Z g
  choose r he using fun i => (f i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hf i))
  let d := fun i => (g i).comp ((r i).comp (U i).subtype)
  let k := (DirectSum.toModule ℂ I Z d).comp e.symm.toLinearMap
  have hk (i) (x : F i) : k (f i x) = g i x := by
    let y : U i := ⟨f i x,by rw [← show LinearMap.range (f i) = U i from hr i]; exact ⟨x,rfl⟩⟩
    have a : e (DirectSum.lof ℂ I (fun i => ↥(U i)) i y) = f i x :=
      DirectSum.coeLinearMap_of U i y
    dsimp only [k,LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [← a,e.symm_apply_apply,DirectSum.toModule_lof]
    change g i (r i (f i x)) = _
    rw [show r i (f i x) = x from LinearMap.congr_fun (he i) x]
  refine ⟨k,hk,fun l hl => ?_⟩
  have a : ⊤ ≤ LinearMap.ker (l-k) := by
    rw [← top]
    apply iSup_le
    intro i
    rw [← show LinearMap.range (f i) = U i from hr i]
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,hl,hk,sub_self]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique a))

lemma finiteSp [FiniteDimensional ℂ Y] (t : End ℂ Y) :
    {α : Index | Nontrivial (sp t (some α))}.Finite := by
  refine ((t.finite_hasEigenvalue.preimage (eig_inj.comp (Option.some_injective Index)).injOn)).subset ?_
  intro α h
  have a : t.maxGenEigenspace (eig (some α)) ≠ ⊥ := by
    exact Submodule.nontrivial_iff_ne_bot.mp h
  rw [End.maxGenEigenspace_eq] at a
  exact End.hasEigenvalue_of_hasGenEigenvalue a

lemma nil_sp [FiniteDimensional ℂ Y] (t : End ℂ Y) (i : I)
    (s : End ℂ (sp t i)) (e : ∀ x : sp t i, (s x).val = t x.val) :
    IsNilpotent (s - eig i • 1) := by
  have h := t.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (eig i)
  convert h using 1
  ext x
  change (s x).val - eig i • x.val = t x.val - eig i • x.val
  rw [e]

lemma injN (A : Disks.Diagram) : Function.Injective (monN A) :=
  ((ConcreteCategory.isIso_iff_bijective _).mp A.invertible).1

lemma injW (A : Disks.Diagram) : Function.Injective (monW A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have j : monN A (A.v x) = A.v (monW A x) := (map_add A.v.hom x (A.c (A.v x))).symm
  rw [h,map_zero] at j
  have b := injN A (j.trans (map_zero _).symm)
  change x + A.c (A.v x) = 0 at h
  rwa [b,map_zero,add_zero] at h

lemma clean {X : Vec} (a : X →ₗ[ℂ] Y) (b : Y →ₗ[ℂ] X) (α : Index)
    (h : IsNilpotent ((1 : End ℂ X) + b.comp a - eig (some α) • 1)) :
    ∃ N : End ℂ X, IsNilpotent N ∧ multiplier α • T N - 1 = b.comp a ∧ IsUnit (b.comp a) := by
  let z := multiplier α
  have nz : z ≠ 0 := eig_ne (some α)
  let s : End ℂ X := 1 + b.comp a
  have k : IsNilpotent (z⁻¹ • s - 1) := by
    rw [show z⁻¹ • s - 1 = z⁻¹ • (s - z • 1) by rw [smul_sub,inv_smul_smul₀ nz]]
    exact h.smul _
  refine ⟨residue k,nil_residue k,?_,?_⟩
  · rw [realize,add_sub_cancel,show multiplier α = z from rfl,smul_inv_smul₀ nz]
    simp [s]
  · have e : eig (some α) ≠ 1 := eig_inj.ne (show some α ≠ none by simp)
    simpa using away h e


lemma split (A : Disks.Diagram) : ∃ D, Nonempty (Gluing D A) := by
  have fn := A.fn
  have fw := A.fv
  let X := sp (monN A)
  let Y := sp (monW A)
  let u := fun i => ((monN A).maxGenEigenspace (eig i)).subtype
  let w := fun i => ((monW A).maxGenEigenspace (eig i)).subtype
  have cu : ∀ x, monW A (A.c x) = A.c (monN A x) :=
    fun x => (map_add A.c.hom x (A.v (A.c x))).symm
  have vw : ∀ x, monN A (A.v x) = A.v (monW A x) :=
    fun x => (map_add A.v.hom x (A.c (A.v x))).symm
  choose a ha using fun i => blockMap (Y' := X i) (Z' := Y i) _ _ A.c.hom cu (eig i)
    (u i) (w i) (Submodule.range_subtype _) (Submodule.range_subtype _) Subtype.val_injective
  choose b hb using fun i => blockMap (Y' := Y i) (Z' := X i) _ _ A.v.hom vw (eig i)
    (w i) (u i) (Submodule.range_subtype _) (Submodule.range_subtype _) Subtype.val_injective
  change ∀ i x, A.c (u i x) = w i (a i x) at ha
  change ∀ i x, A.v (w i x) = u i (b i x) at hb
  have h (i) : IsNilpotent ((1 : End ℂ (X i)) + (b i).comp (a i) - eig i • 1) := by
    apply nil_sp (monN A) i
    intro x
    change u i x + u i (b i (a i x)) = u i x + A.v (A.c (u i x))
    rw [ha,hb]
  have h' (i) : IsNilpotent ((1 : End ℂ (Y i)) + (a i).comp (b i) - eig i • 1) := by
    apply nil_sp (monW A) i
    intro x
    change w i x + w i (a i (b i x)) = w i x + A.c (A.v (w i x))
    rw [hb,ha]
  have h0 := h none
  change IsNilpotent ((1 : End ℂ (X none)) + (b none).comp (a none) - (1:ℂ) • 1) at h0
  rw [one_smul,add_sub_cancel_left] at h0
  obtain ⟨r,_,hr,hs,hv⟩ := invert (a none) (b none) h0
  choose N nil eq unit using fun α : Index => clean _ _ α (h (some α))
  have bij (α : Index) : Function.Bijective (a (some α)) := by
    have j := ((End.isUnit_iff _).mp (unit α)).1
    obtain ⟨_,_,_,k⟩ := clean _ _ α (h' (some α))
    have l := ((End.isUnit_iff _).mp k).2
    exact ⟨fun _ _ e => j (congrArg (b (some α)) e),fun y => by
      obtain ⟨x,hx⟩ := l y
      exact ⟨b (some α) x,hx⟩⟩
  let D : Diagram := ⟨X none,Y none,fun α => X (some α),inferInstance,inferInstance,
    fun _ => inferInstance,finiteSp (monN A),a none,r,N,hr,hs,nil⟩
  let m : ∀ i, near D i →ₗ[ℂ] A.near
    | none => u none
    | some α => u (some α)
  let l : ∀ i, van D i →ₗ[ℂ] A.van
    | none => w none
    | some α => (w (some α)).comp (a (some α))
  obtain ⟨p,hp⟩ := spectrumChart (monN A) (injN A) m
    (by rintro (_|α) <;> exact Subtype.val_injective)
    (by rintro (_|α) <;> exact Submodule.range_subtype _)
  obtain ⟨q,hq⟩ := spectrumChart (monW A) (injW A) l (by
    rintro (_|α)
    · exact Subtype.val_injective
    · exact Subtype.val_injective.comp (bij α).1) (by
    rintro (_|α)
    · exact Submodule.range_subtype _
    · change LinearMap.range ((w (some α)).comp (a (some α))) = _
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (bij α).2)]
      exact Submodule.range_subtype _)
  refine ⟨D,⟨⟨p,q,?_,?_⟩⟩⟩
  · rw [hp,hq]
    rintro (_|α) x
    · exact ha none x
    · exact ha (some α) x
  · rw [hp,hq]
    rintro (_|α) x
    · change A.v (w none x) = u none ((Q (r.comp (a none))).comp r x)
      rw [hv,hb]
    · change A.v (w (some α) (a (some α) x)) = u (some α) ((multiplier α • T (N α) - 1) x)
      rw [eq,hb]; rfl


structure Presentation (X : RegularModules) (A : Disks.Diagram) where
  d : Diagram
  p : Frame d X.obj
  q : Gluing d A

section
variable {X₁ X₂ X₃ : RegularModules} {A₁ A₂ A₃ : Disks.Diagram}
  (P : Presentation X₁ A₁) (R : Presentation X₂ A₂) (S : Presentation X₃ A₃)
def Rel (f : X₁ ⟶ X₂) (g : A₁ ⟶ A₂) : Prop :=
  ∃ k, Matches P.p R.p f.hom.hom k ∧ Agrees P.q R.q k g

lemma rel_forward (f : X₁ ⟶ X₂) : ∃! g, Rel P R f g := by
  obtain ⟨k,hk,uk⟩ := (morphisms _ _ _ _ X₁.property X₂.property P.p R.p).1 f.hom.hom
  obtain ⟨g,hg,ug⟩ := forward P.q R.q k
  refine ⟨g,⟨k,hk,hg⟩,?_⟩
  rintro t ⟨l,hl,ht⟩
  exact ug t (uk l hl ▸ ht)

lemma rel_backward (g : A₁ ⟶ A₂) : ∃! f, Rel P R f g := by
  obtain ⟨k,hk,uk⟩ := backward P.q R.q g
  obtain ⟨f,hf,uf⟩ := (morphisms _ _ _ _ X₁.property X₂.property P.p R.p).2 k
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom f),⟨k,hf,hk⟩,?_⟩
  rintro t ⟨l,ht,hl⟩
  exact ObjectProperty.hom_ext RegularHolonomic (ModuleCat.hom_ext (uf t.hom.hom (uk l hl ▸ ht)))

lemma rel_id : Rel P P (𝟙 _) (𝟙 _) := by
  refine ⟨RhBlocks.Arrow.identity P.d,Matches.identity P.p,?_,?_⟩ <;>
    rintro (_|α) x <;> rfl

lemma rel_comp {f : X₁ ⟶ X₂} {g : A₁ ⟶ A₂} {f' : X₂ ⟶ X₃} {g' : A₂ ⟶ A₃}
    (h : Rel P R f g) (h' : Rel R S f' g') : Rel P S (f ≫ f') (g ≫ g') := by
  obtain ⟨k,hk,ak⟩ := h
  obtain ⟨l,hl,al⟩ := h'
  refine ⟨l.comp k,hl.comp hk,?_,?_⟩
  · intro i x
    change (Disks.Arrow.u g') (Disks.Arrow.u g _) = _
    rw [ak.1,al.1]
    cases i <;> rfl
  · intro i x
    change (Disks.Arrow.w g') (Disks.Arrow.w g _) = _
    rw [ak.2,al.2]
    cases i <;> rfl

lemma compare {A B : Disks.Diagram} (p : Presentation X₁ A) (q : Presentation X₁ B) :
    Nonempty (A ≅ B) := by
  obtain ⟨f,hf,_⟩ := rel_forward p q (𝟙 _)
  obtain ⟨g,hg,_⟩ := rel_forward q p (𝟙 _)
  refine ⟨⟨f,g,?_,?_⟩⟩
  · exact (rel_forward p p (𝟙 _)).unique (by simpa using rel_comp p q p hf hg) (rel_id p)
  · exact (rel_forward q q (𝟙 _)).unique (by simpa using rel_comp q p q hg hf) (rel_id q)
end


open private GeoVolumeTwo.RhPeriod.minusP GeoVolumeTwo.RhPeriod.connection
  GeoVolumeTwo.RhPeriod.addP GeoVolumeTwo.RhPeriod.P_natural from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhPeriod
open private GeoVolumeTwo.RhStalk.coeffMap from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhStalk

lemma restricts (q : Gluing D A) (M : Disks.Model A) : Restricts q M := by
  have eq : M.e.inv ≫ M.T.hom = (Disks.mon A).hom ≫ M.e.inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,← M.inter,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have e (x : A.near) : M.T.hom (M.e.inv x) = M.e.inv ((Disks.mon A).hom x) :=
    ConcreteCategory.congr_hom eq x
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z x
    rw [(restriction D).1.1]
    exact add_neg_cancel_right _ _
  · intro z w l
    have h := (GeoVolumeTwo.RhPeriod.minusP (D.b.comp D.a) z (D.b w) l).neg
    simp only [neg_neg,GeoVolumeTwo.RhPeriod.connection D.ba] at h
    simpa only [primitive,map_neg,sub_neg_eq_add] using! h
  · intro z w
    constructor
    · have h : primitive D z w - primitive D (z+τ) w =
          RhPeriod.E (D.b.comp D.a) (-z) (variation D w) := by
        rw [primitive,primitive,neg_sub_neg,neg_add]
        exact GeoVolumeTwo.RhPeriod.addP D.ba (-z) (-τ) (D.b w)
      rw [h]
    · exact congrArg M.e.inv (q.v none w)
  · intro x
    rw [e,(transport q).1]
    simp [solution,T]
  · intro α x
    rw [e,(transport q).2.1]

lemma analyticMap (k : Arrow D B) : AnalyticMap k := by
  refine ⟨RhPeriod.homotopy_natural k,(RhPeriod.natural D B k).2.2.1,?_,?_⟩
  · intro α z x
    simp only [solution,LinearMap.smul_apply,map_smul,GeoVolumeTwo.RhPeriod.exp_eq (D.nil α),
      GeoVolumeTwo.RhPeriod.exp_eq (B.nil α),LinearMap.add_apply,End.one_apply,End.mul_apply,
      map_add,GeoVolumeTwo.RhPeriod.P_natural (D.nil α) (B.nil α) (k.v α) (k.cn α),k.cn]
  let s : RhStalk.Sections D.U D.W →ₗ[ℂ] RhStalk.Sections B.U B.W :=
    LinearMap.prodMap (GeoVolumeTwo.RhStalk.coeffMap (X := B.U) (Y := D.U) k.u)
      (Finsupp.mapRange.linearMap k.w)
  have hs (y : RhStalk.Sections D.U D.W) (n : ℕ) : (s y).1.val n = k.u (y.1.val n) := rfl
  have ht (y : RhStalk.Sections D.U D.W) (n : ℕ) : (s y).2 n = k.w (y.2 n) := rfl
  refine ⟨s,hs,ht,?_,?_,fun x => (k.cb (x.2 0)).symm⟩
  · rintro x y ⟨h,i,j⟩
    refine ⟨by rw [ht,h,k.ca,hs],?_,?_⟩
    · intro n
      rw [hs,i,map_add,map_smul,k.cb,k.ca,hs]
    · intro n
      rw [ht,j,map_add,map_smul,k.ca,k.cb,ht]
  · intro w
    simp [s]

open private GeoVolumeTwo.RhStalk.constG from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhStalk
lemma reduced (D : Diagram) : Reduced D := by
  obtain ⟨d,hd,_,bij⟩ := (RhStalk.integer D).1
  obtain ⟨s,t,hs,ht⟩ := RhStalk.spencer.1 D.U D.W
  let f := t.symm.toLinearMap.comp (d.comp s.toLinearMap)
  have eq (x) : t (f x) = d (s x) := t.apply_symm_apply _
  have h (x) : Spencer D x (f x) := by
    have a := hd (s x)
    rw [← eq] at a
    obtain ⟨u,v,w⟩ := a
    rw [(ht _).1,(hs _).1] at u
    refine ⟨u,?_,?_⟩
    · intro n
      have b := v n
      rw [(ht _).2.1,(hs _).2.1] at b
      simpa only [RhStalk.step,zero_add,LinearMap.comp_apply] using b
    · intro n
      have b := w n
      rw [(ht _).2.2,(hs _).2.2] at b
      simpa only [RhStalk.step,zero_sub,LinearMap.comp_apply] using b
  refine ⟨GeoVolumeTwo.RhStalk.constG D.U,f,by simp [GeoVolumeTwo.RhStalk.constG],h,?_,?_⟩
  · intro x
    obtain ⟨a,b,c⟩ := h (GeoVolumeTwo.RhStalk.constG D.U x,0)
    apply Prod.ext
    · ext n
      rw [b]
      simp [GeoVolumeTwo.RhStalk.constG]
    · ext n
      cases n with
      | zero => simpa [GeoVolumeTwo.RhStalk.constG] using a
      | succ n => simp [c]
  · intro y hy
    obtain ⟨r,hr⟩ := bij.2 (t y).2
    let x := s.symm (0,r)
    have hx : s x = (0,r) := s.apply_symm_apply _
    refine ⟨x,⟨(hs x).1.symm.trans (congrArg Prod.fst hx),?_⟩,?_⟩
    · apply t.injective
      rw [eq,hx]
      refine Prod.ext ?_ hr
      rw [(hd _).1,(ht _).1,hy]
      exact map_zero _
    · rintro z ⟨hz,hf⟩
      apply s.injective
      have e : (s z).1 = 0 := (hs z).1.trans hz
      rw [hx]
      refine Prod.ext e (bij.1 ?_)
      have u := eq z
      rw [hf,show s z = (0,(s z).2) from Prod.ext e rfl] at u
      exact (congrArg Prod.snd u.symm).trans hr.symm

lemma localExact (D : Diagram) : LocalExact D := by
  let := D.finU
  exact ⟨fun _ o c _ ha => RhPeriod.horizontal_kernel D.ba o c ha,
    RhPeriod.horizontal_surjective D.ba⟩

section
open HomologicalComplex CochainComplex HomComplex RhMonodromy RhMonodromy.Sector
  RhMonodromy.Cech RhMonodromy.Circle RhDiagrams RhDiagrams.DG
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

def atlas : Atlas :=
  ⟨patch Sector.A 0,patch B' 0,patch upper 0,patch lower 0,rfl,rfl,rfl,rfl,
   cutA 0,cutB 0,upperA 0,upperB 0,lowerA 0,lowerB 0⟩

variable (J : DG.Frame A) (K : DG.Frame C)

lemma inverseCells : Disks.Components J.j.inv J.e.inv J.e.inv := by
  constructor
  · apply (cancel_epi (J.j.hom.f (-1))).mp
    rw [← Category.assoc,← comp_f,Iso.hom_inv_id,id_f,Category.id_comp,
      ← Category.assoc,J.hj.1,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · apply (cancel_epi (J.j.hom.f 0)).mp
    rw [← Category.assoc,← comp_f,Iso.hom_inv_id,id_f,Category.id_comp,
      ← Category.assoc,J.hj.2,Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma chartComponents : Disks.Components J.α
    (J.e.inv ≫ Circle.diag _) (A.v ≫ J.e.inv ≫ Circle.incl _) := by
  have h : Disks.Components (Circle.embed J.T) (Circle.diag _) (Circle.incl _) := by
    constructor <;> simp [Circle.embed,Circle.square,Circle.left,Circle.right]
  have e := componentsComp J.hb (componentsComp (inverseCells J) h)
  rw [Category.id_comp] at e
  exact e

abbrev formInput := A.v ≫ J.e.inv ≫ Circle.incl _
abbrev secInput := J.e.inv ≫ Circle.diag _

lemma formComponent : (doubleXIso₁ A.c Rh.step (by decide)).inv ≫ J.α.f 0 =
    formInput J ≫ (right (Circle.δ J.T)).inv := by
  apply (cancel_mono (right (Circle.δ J.T)).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [(chartComponents J).2,Iso.inv_hom_id_assoc]

lemma edgeInput (x : A.near) :
    Circle.δ J.T (secInput J x) = formInput J (A.c x) := by
  have eq : J.e.inv ≫ J.T.hom = (Disks.mon A).hom ≫ J.e.inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,← J.inter,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  change (J.e.inv x - J.e.inv x,J.T.hom (J.e.inv x) - J.e.inv x) =
    (0,J.e.inv (A.v (A.c x)))
  have e : J.T.hom (J.e.inv x) = J.e.inv (x + A.v (A.c x)) := ConcreteCategory.congr_hom eq x
  rw [sub_self,e,map_add,add_sub_cancel_left]

def liftCharts : Lift atlas J.model where
  bound := J.R.bound
  l := trivialize Sector.A 0 J.L
  r := trivialize B' 0 J.L
  u := trivialize upper 0 J.L
  v := trivialize lower 0 J.L
  based := by
    have hz : (0 : ℂ) ∈ strip B' 1 := by simp [strip,B',Real.pi_pos]
    refine ⟨patch B' 1,smaller B' 1 zero_le_one,⟨0,hz,LogCover.p0⟩,rfl,?_⟩
    intro y
    refine (radial B' 1 (L := J.L) zero_le_one y).trans ?_
    have k (x : Rh.torus) (hx : LogCover.p 0 = x) :
        LogCover.eval J.L 0 hx (coord B' 1 J.L y) =
          TopCat.Presheaf.germ J.L.val.obj (patch B' 1) x ⟨0,hz,hx⟩ y := by
      subst x
      exact coord_spec B' 1 (L := J.L) y 0 hz
    exact k _ LogCover.p0
  transition := Sector.differential 0 J.pos
  σ := J.data.spl.comp (formInput J).hom
  lower := J.data.lo.comp (secInput J).hom
  upper := J.data.hi.comp (formInput J).hom
  edge w := J.data.split_eq (formInput J w)
  degreeNeg x := by
    have e := J.data.left_eq (secInput J x)
    rw [edgeInput] at e
    exact e
  degreeZero w := J.data.right_eq (formInput J w)
  first x := by
    have e : (doubleXIso₀ A.c Rh.step).inv ≫ J.model.s.f (-1) =
        secInput J ≫ J.data.low := by
      rw [← J.α_s,comp_f,Cech.Data.map_left,← Category.assoc (J.α.f _),
        (chartComponents J).1,Category.assoc (doubleXIso₀ _ _).hom,Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom e x
  second w := by
    have e : (doubleXIso₁ A.c Rh.step (by decide)).inv ≫ J.model.s.f 0 =
        formInput J ≫ J.data.high := by
      rw [← J.α_s,comp_f,Cech.Data.map_right,← Category.assoc,formComponent,
        Category.assoc,Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom e w

lemma induced (a : A ⟶ C) :
    Induced (liftCharts J) (liftCharts K) a (J.homEquiv K a) := by
  let x := J.witness K a
  refine ⟨x.f,x.g,x.t,pre J.α x.h,J.arrowMap K a,x.hf,
    Sector.natural Sector.A 0 (L := J.L) (M := K.L) x.f,
    Sector.natural B' 0 (L := J.L) (M := K.L) x.f,
    x.hg,?_,x.ht,?_,x.hp.fst,x.hp.snd,rfl⟩
  · have eg : x.g = Cech.liftMap J.R K.R x.f := (J.exists_real K a).choose_spec.choose_spec
    change Acyclic.aug J.R ≫ x.g.f (-1) = x.f ≫ Acyclic.aug K.R
    rw [eg,Cech.lift_aug]
  intro w
  obtain ⟨y,hy,ey⟩ := x.hh (formInput J w)
  have eq : J.e.inv ≫ Rh.action (L := J.L) (M := K.L) x.f =
      (Disks.Arrow.u a) ≫ K.e.inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,← x.hf,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have ew : twiceMap J.L K.L x.f (formInput J w) = formInput K (Disks.Arrow.w a w) := by
    apply Prod.ext
    · exact map_zero (Rh.action (L := J.L) (M := K.L) x.f).hom
    · exact ConcreteCategory.congr_hom
        (show A.v ≫ J.e.inv ≫ Rh.action (L := J.L) (M := K.L) x.f =
          Disks.Arrow.w a ≫ C.v ≫ K.e.inv by
          rw [eq,← Category.assoc,Disks.Arrow.var,Category.assoc]) w
  rw [ew] at hy
  refine ⟨y,hy,?_⟩
  have e : (doubleXIso₁ A.c Rh.step (by decide)).inv ≫ (pre J.α x.h).v 0 (-1) (by decide) =
      formInput J ≫ (right (Circle.δ J.T)).inv ≫ x.h.v 0 (-1) (by decide) := by
    simp only [pre,Cochain.zero_cochain_comp_v,Cochain.ofHom_v]
    rw [← Category.assoc,formComponent,Category.assoc]
  exact (ConcreteCategory.congr_hom e w).trans ey

abbrev models (A : Disks.Diagram) := (DG.frame A).model

def realization : Disks.Diagram ⥤ PerverseCategory where
  obj A := ⟨_,RhDiagrams.converse A (models A)⟩
  map {A C} a := ObjectProperty.homMk ((DG.frame A).homEquiv (DG.frame C) a)
  map_id A := ObjectProperty.hom_ext Perverse (DG.frame A).hom_id
  map_comp {A B C} f g := ObjectProperty.hom_ext Perverse
    ((DG.frame A).hom_comp (DG.frame B) f g (DG.frame C))

instance : realization.IsEquivalence := by
  have : realization.Full := ⟨by
    intro A C f
    let e := (DG.frame A).homEquiv (DG.frame C)
    exact ⟨e.symm f.hom,ObjectProperty.hom_ext Perverse (e.apply_symm_apply f.hom)⟩⟩
  have : realization.Faithful := ⟨by
    intro A C f g h
    exact ((DG.frame A).homEquiv (DG.frame C)).injective
      (congrArg (fun k : realization.obj A ⟶ realization.obj C => k.hom) h)⟩
  have : realization.EssSurj := ⟨by
    intro P
    obtain ⟨A,⟨e⟩⟩ := chosenEssential models (fun A => (DG.frame A).marked) P
    exact ⟨A,⟨ObjectProperty.isoMk Perverse e⟩⟩⟩
  exact {}
end


namespace BoundaryDR
open HomologicalComplex RhDiagrams RhMonodromy
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

lemma strip (D : Diagram) : Strip D := by
  let N := D.b.comp D.a
  refine ⟨?_,?_,?_,by simp [value]⟩
  · intro z x y l
    have h := ((GeoVolumeTwo.RhPeriod.minusP N z x (l.comp N)).const_add (l x)).sub
      (GeoVolumeTwo.RhPeriod.minusP N z y l)
    change HasDerivAt (fun t => l (RhPeriod.E N (-t) x - P N (-t) y))
      (l (y - N (RhPeriod.E N (-z) x - P N (-z) y))) z
    convert h using 1
    · funext t
      rw [map_sub,GeoVolumeTwo.RhPeriod.connection D.ba,map_add]; rfl
    · simp only [LinearMap.comp_apply,map_sub]
      rw [GeoVolumeTwo.RhPeriod.connection D.ba (-z) y,map_add]
      abel
  · intro z x y
    simp only [value,neg_add,T,Q,GeoVolumeTwo.RhPeriod.exp_add D.ba,
      End.mul_apply,map_sub]
    rw [← GeoVolumeTwo.RhPeriod.addP D.ba]
    abel
  · intro z x
    simp only [value,(restriction D).1.1,LinearMap.comp_apply,add_sub_cancel_right]

open private GeoVolumeTwo.RhStalk.actual GeoVolumeTwo.RhStalk.chart
  GeoVolumeTwo.RhStalk.negOne GeoVolumeTwo.RhStalk.oneG GeoVolumeTwo.RhStalk.posG
  GeoVolumeTwo.RhStalk.negG GeoVolumeTwo.RhStalk.deltaOne from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhStalk

open RhStalk in
lemma reps (D : Diagram) : Representatives D := by
  let := D.finU
  have a := GeoVolumeTwo.RhStalk.actual D.U D.W D.b D.a
  let o := GeoVolumeTwo.RhStalk.oneG
  let p := GeoVolumeTwo.RhStalk.posG D.U D.W
  let q := GeoVolumeTwo.RhStalk.negG D.U D.W D.b
  have hp (x : D.U) (n : ℕ) : (p o x).1.val n = (if n = 0 then (1:ℂ) else 0) • x := by
    change ((if n = 0 then (1:ℂ) else 0) * 1) • x = _
    rw [mul_one]
  refine ⟨_,_,o,p,q,GeoVolumeTwo.RhStalk.chart,?_,a,?_,
    GeoVolumeTwo.RhStalk.negOne D.U D.W D.b 0,?_⟩
  · apply Filter.Eventually.of_forall
    intro z
    have he (n : ℕ) : (o.val n : ℂ) = (if n = 0 then 1 else 0) := by
      change (if n = 0 then (1:ℂ) else 0) * 1 = _
      rw [mul_one]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
    funext n
    by_cases hn : n = 0 <;> simp [he,hn]
  · intro x
    refine ⟨by simp [hp],by simp [hp],rfl,?_⟩
    obtain ⟨d,hd,_,hs⟩ := a.2
    have e := hd o x
    unfold o at e
    rw [GeoVolumeTwo.RhStalk.deltaOne,map_zero,LinearMap.zero_apply,zero_add] at e
    have b : Spencer D (p o x) (d (p o x)) := hs _
    exact (show d (p o x) = q 0 o (D.a x) from e) ▸ b
  · intro loc
    constructor
    · intro x z
      erw [(strip D).2.2.1 z x]
      change x = (p o x).1.val 0
      simp [hp]
    · intro w
      change loc (GeoVolumeTwo.RhStalk.negG D.U D.W D.b 0 GeoVolumeTwo.RhStalk.oneG w) = _
      rw [GeoVolumeTwo.RhStalk.negOne]
      simp [loc]

variable (q : Gluing D A)
lemma pointComparison :
    ∃ j : cx (ModuleCat.ofHom D.a) ⟶ cx A.c,
      Disks.Components j (ModuleCat.ofHom (q.n.inc none)) (ModuleCat.ofHom (q.w.inc none)) ∧
      QuasiIso j := by
  obtain ⟨j,hj⟩ := doubleMap (d := ModuleCat.ofHom D.a) (e := A.c)
    (ModuleCat.ofHom (q.n.inc none)) (ModuleCat.ofHom (q.w.inc none))
    (ModuleCat.hom_ext (LinearMap.ext fun x => (q.c none x).symm))
  let u : ∀ i, near D i →ₗ[ℂ] D.U
    | none => LinearMap.id
    | some _ => 0
  let w : ∀ i, van D i →ₗ[ℂ] D.W
    | none => LinearMap.id
    | some _ => 0
  let v : ∀ i, van D i →ₗ[ℂ] A.near
    | none => 0
    | some α => q.n.inc (some α)
  obtain ⟨p,hp,_⟩ := q.n.lift D.U u
  obtain ⟨r,hr,_⟩ := q.w.lift D.W w
  obtain ⟨s,hs,_⟩ := q.w.lift A.near v
  have ec : r.comp A.c.hom = D.a.comp p := by
    apply q.n.ext
    intro i x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hp,q.c,hr]
    cases i <;> simp [can,u,w]
    rfl
  let n₀ : D.U →ₗ[ℂ] A.near := q.n.inc none
  let w₀ : D.W →ₗ[ℂ] A.van := q.w.inc none
  have en : n₀.comp p + s.comp A.c.hom = LinearMap.id := by
    apply q.n.ext
    intro i x
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hp,q.c,hs]
    cases i <;> simp [can,u,v] <;> rfl
  have ew : w₀.comp r + A.c.hom.comp s = LinearMap.id := by
    apply q.w.ext
    intro i x
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hr,hs]
    cases i with
    | none => simp [w,v]; rfl
    | some α => simp [w,v]; exact q.c (some α) x
  refine ⟨j,hj,quasiDouble hj (fun y => ⟨r y,s y,LinearMap.congr_fun ew y⟩)
    (fun x _ h => q.n.inj none (h.trans (map_zero _).symm)) ?_ ?_⟩
  · intro n hn
    refine ⟨p n,?_,?_⟩
    · change D.a (p n) = 0
      rw [← LinearMap.comp_apply,← ec,LinearMap.comp_apply,hn,map_zero]
    · have e := LinearMap.congr_fun en n
      simpa only [LinearMap.add_apply,LinearMap.comp_apply,hn,map_zero,add_zero,LinearMap.id_apply] using! e
  · intro z
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨p n,?_⟩
      change D.a (p n) = z
      rw [← LinearMap.comp_apply,← ec,LinearMap.comp_apply,hn]
      exact hr none z
    · rintro ⟨x,rfl⟩
      exact ⟨_,q.c none x⟩

variable (M : Disks.Model A)

lemma deformation :
    ∃ (inc : cx (edge M) ⟶ cx (differential q M))
      (π : cx (differential q M) ⟶ cx (edge M)),
      Disks.Components inc (includeFlat D M) (includeFlat D M) ∧
      Disks.Components π (fst D M) (retract q M) ∧
      inc ≫ π = 𝟙 _ ∧ Nonempty (Homotopy (𝟙 _) (π ≫ inc)) := by
  obtain ⟨inc,hi⟩ := doubleMap (d := edge M) (e := differential q M)
    (includeFlat D M) (includeFlat D M) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (edge M x,0) = (edge M x - jump q M 0,0)
      rw [map_zero,sub_zero])
  obtain ⟨π,hp⟩ := doubleMap (d := differential q M) (e := edge M)
    (fst D M) (retract q M) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact sub_add_cancel (edge M x.1) (jump q M x.2))
  refine ⟨inc,π,hi,hp,?_,?_⟩
  · have e := componentsComp hi hp
    have a : includeFlat D M ≫ fst D M = 𝟙 _ := rfl
    have b : includeFlat D M ≫ retract q M = 𝟙 _ := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change x + jump q M 0 = x
      rw [map_zero,add_zero]
    rw [a,b] at e
    exact componentsExt e (by simp [Disks.Components])
  let d := differential q M
  let h : space D M ⟶ space D M := ModuleCat.ofHom
    ((0 : space D M →ₗ[ℂ] (Rh.fiber M.L × Rh.fiber M.L)).prod (forms D M))
  have a : 𝟙 (space D M) = d ≫ h + fst D M ≫ includeFlat D M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x = ((0,x.2) : (Rh.fiber M.L × Rh.fiber M.L) × (D.U × D.U)) + (x.1,0)
    simp
  have b : 𝟙 (space D M) = h ≫ d + retract q M ≫ includeFlat D M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x = ((edge M 0 - jump q M x.2,x.2) :
      (Rh.fiber M.L × Rh.fiber M.L) × (D.U × D.U)) + (x.1 + jump q M x.2,0)
    rw [map_zero]
    apply Prod.ext <;> simp
  have e := componentsComp hp hi
  apply Cech.homotopy _ _ (h ≫ (Circle.left d).inv)
  · apply (cancel_mono (Circle.left d).hom).mp
    rw [Preadditive.add_comp,e.1,id_f,Category.id_comp]
    simpa [Circle.left,Preadditive.comp_add,d] using
      congrArg (fun t => (Circle.left d).hom ≫ t) a
  · apply (cancel_mono (Circle.right d).hom).mp
    rw [Preadditive.add_comp,e.2,id_f,Category.id_comp]
    simpa [Circle.left,Circle.right,Preadditive.comp_add,d,double_d _ Rh.step (by decide),cx] using
      congrArg (fun t => (Circle.right d).hom ≫ t) b

variable (J : DG.Frame A)
lemma comparison : Comparison q J.model (liftCharts J) := by
  obtain ⟨j,hj,qj⟩ := pointComparison q
  obtain ⟨inc,π,hi,hp,eq,ht⟩ := deformation q J.model
  have jumpEq (w : D.W) : jump q J.model (D.b w,D.b w) = formInput J (q.w.inc none w) := by
    change (0,J.e.inv (q.n.inc none (variation D w))) = (0,J.e.inv (A.v (q.w.inc none w)))
    rw [q.v]; rfl
  obtain ⟨r,hr⟩ := doubleMap (d := ModuleCat.ofHom D.a) (e := differential q J.model)
    (sectionMap q J.model) (formMap D J.model) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (0,(D.b (D.a x),D.b (D.a x))) =
        (edge J.model (secInput J (q.n.inc none x)) -
          jump q J.model (D.b (D.a x),D.b (D.a x)),(D.b (D.a x),D.b (D.a x)))
      have e : edge J.model (secInput J (q.n.inc none x)) =
          formInput J (q.w.inc none (D.a x)) := by
        have h := edgeInput J (q.n.inc none x)
        rw [q.c] at h
        exact h
      rw [e,jumpEq,sub_self])
  refine ⟨strip D,reps D,r,j,inc,π,J.data.comparisonMap,hr,hj,qj,hi,hp,eq,ht,
    J.data.comparison_quasi J.pos,⟨J.data.spl,fun _ => rfl,J.data.split_eq,?_,?_⟩,?_⟩
  · intro x
    refine ⟨J.data.lo x,J.data.left_eq x,?_⟩
    exact ConcreteCategory.congr_hom (show (Circle.left (Circle.δ J.T)).inv ≫
      J.data.comparisonMap.f (-1) = J.data.low by rw [J.data.map_left,Iso.inv_hom_id_assoc]) x
  · intro y
    refine ⟨J.data.hi y,J.data.right_eq y,?_⟩
    exact ConcreteCategory.congr_hom (show (Circle.right (Circle.δ J.T)).inv ≫
      J.data.comparisonMap.f 0 = J.data.high by rw [J.data.map_right,Iso.inv_hom_id_assoc]) y
  · have a := componentsComp hr hp
    have b := componentsComp hj (chartComponents J)
    have e : formMap D J.model ≫ retract q J.model =
        ModuleCat.ofHom (q.w.inc none) ≫ formInput J := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      change 0 + jump q J.model (D.b w,D.b w) = _
      rw [zero_add,jumpEq]; rfl
    rw [e] at a
    have c : r ≫ π = j ≫ J.α := componentsExt a b
    rw [← Category.assoc,c,Category.assoc,J.α_s]


lemma natural (q' : Gluing B C) (N : Disks.Model C) (k : Arrow D B)
    (a : Disks.Arrow A C) (ha : Agrees q q' k a) :
    Natural q M q' N k a := by
  let f := (M.e.hom ≫ a.u ≫ N.e.inv).hom
  let p := f.prodMap f
  have ef (x : A.near) : f (M.e.inv x) = N.e.inv (a.u x) := by
    change N.e.inv (a.u (M.e.hom (M.e.inv x))) = _
    simp
  have ei (x : D.U) : f (iota q M x) = iota q' N (k.u x) := by
    change f (M.e.inv (q.n.inc none x)) = _
    rw [ef,ha.1]; rfl
  have en (x : D.U) : k.u (D.b.comp D.a x) = B.b.comp B.a (k.u x) := by
    simp [k.cb,k.ca]
  have ep := GeoVolumeTwo.RhPeriod.P_natural D.ba B.ba k.u en
  have ej (y : D.U × D.U) :
      p (jump q M y) = jump q' N (k.u y.1,k.u y.2) := by
    change (f 0,f (iota q M (P (D.b.comp D.a) (-τ) y.1))) = _
    rw [map_zero,ei,ep]; rfl
  have et (x : Rh.fiber M.L) : f (M.T.hom x) = N.T.hom (f x) := by
    have e : M.T.hom ≫ M.e.hom ≫ a.u ≫ N.e.inv =
        (M.e.hom ≫ a.u ≫ N.e.inv) ≫ N.T.hom := by
      apply (cancel_mono N.e.hom).mp
      have b : (Disks.mon A).hom ≫ a.u = a.u ≫ (Disks.mon C).hom := by
        change (𝟙 _ + A.c ≫ A.v) ≫ a.u = a.u ≫ (𝟙 _ + C.c ≫ C.v)
        rw [Preadditive.add_comp,Preadditive.comp_add,Category.id_comp,Category.comp_id,
          Category.assoc,a.var,← Category.assoc,a.can,Category.assoc]
      simp only [Category.assoc,N.inter,Iso.inv_hom_id_assoc,Iso.inv_hom_id,
        Category.comp_id,← Category.assoc M.T.hom,M.inter]
      simp [b]
    exact ConcreteCategory.congr_hom e x
  have ee (x : two (Rh.fiber M.L)) : p (edge M x) = edge N (p x) := by
    change (f (x.2-x.1),f (M.T.hom x.1-x.2)) =
      (f x.2-f x.1,N.T.hom (f x.1)-f x.2)
    rw [map_sub,map_sub,et]
  refine ⟨?_,?_,?_,?_,rfl,?_,ei,?_⟩
  · intro z x y
    rw [value,value,map_sub,(analyticMap k).2.1,ep]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext ?_ rfl
    change p (edge M x.1 - jump q M x.2) =
      edge N (p x.1) - jump q' N (k.u x.2.1,k.u x.2.2)
    rw [map_sub,ee,ej]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (Prod.ext (ei x) (ei x)) (Prod.ext (en x) (en x))
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (map_zero p) (Prod.ext (k.cb x) (k.cb x))
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change p x.1 + jump q' N (k.u x.2.1,k.u x.2.2) = p (x.1 + jump q M x.2)
    rw [map_add,ej]
  · intro w
    constructor
    · change 0 + jump q M (D.b w,D.b w) = _
      rw [zero_add,q.v]; rfl
    · change 0 + jump q' N (B.b (k.w w),B.b (k.w w)) = _
      rw [zero_add,ha.2,q'.v]; rfl

open RhMonodromy.Cech in
lemma adjunction : Adjunction q J.model (liftCharts J) := by
  intro H l u hH hl hu
  let m := liftCharts J
  let w₀ : D.W →ₗ[ℂ] A.van := q.w.inc none
  let v := H + m.σ.comp w₀
  have hv (w : D.W) : Cech.δ 0 _ (v w) = 0 := by
    change Cech.δ 0 _ (H w + m.σ (q.w.inc none w)) = 0
    rw [map_add,Cech.δ_formula,Cech.δ_formula]
    have e := m.edge (q.w.inc none w)
    rw [q.v] at e
    erw [hH w,e]
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add,Prod.snd_zero,map_neg]
      exact neg_add_cancel _
  obtain ⟨h,hh⟩ := linear_glue 0 v hv
  refine ⟨h,hh,?_,?_⟩
  · intro x
    apply ρ_inj 0
    have e := m.degreeNeg (q.n.inc none x)
    rw [q.c] at e
    erw [map_add,hh (D.a x)]
    change cutPair atlas _ (l x) = cutPair atlas _ (m.lower (q.n.inc none x)) +
      (H (D.a x) + m.σ (q.w.inc none (D.a x)))
    erw [hl x,e]
    exact (show ∀ a b c : Pair atlas (J.model.R.I.X (-1)), a + b = a - c + (b + c) by
      intros; abel) _ _ _
  · intro w
    apply ρ_inj 0
    erw [map_add,ρ_app 0 (J.model.R.I.d (-1) 0) (h w),hh w]
    change cutPair atlas _ (u w) = cutPair atlas _ (m.upper (q.w.inc none w)) +
      (show Pair atlas (J.model.R.I.X 0) from pm 0 (J.model.R.I.d (-1) 0) (H w + m.σ (q.w.inc none w)))
    erw [hu w,m.degreeZero (q.w.inc none w),map_add]
    exact (show ∀ a b : Pair atlas (J.model.R.I.X 0), a = -b + (a+b) by
      intros; abel) _ _

end BoundaryDR

lemma onLine : ∃ F : RegularModules ⥤ Disks.Diagram, Normalized F models (fun A => liftCharts (RhDiagrams.DG.frame A)) ∧ F.IsEquivalence := by
  have cover (X : RegularModules) : ∃ A, Nonempty (Presentation X A) := by
    obtain ⟨D,⟨p⟩⟩ := extract _ X.property
    obtain ⟨A,⟨q⟩⟩ := makeGluing D
    exact ⟨A,⟨⟨D,p,q⟩⟩⟩
  choose obj hp using cover
  let p := fun X => (hp X).some
  choose m hm using fun (X Y : RegularModules) (f : X ⟶ Y) =>
    (rel_forward (p X) (p Y) f).exists
  let F : RegularModules ⥤ Disks.Diagram :=
    { obj := obj
      map := fun {X Y} => m X Y
      map_id := fun X => (rel_forward (p X) (p X) _).unique (hm _ _ _) (rel_id _)
      map_comp := fun {X Y Z} f g => (rel_forward (p X) (p Z) _).unique (hm _ _ _)
        (rel_comp _ (p Y) _ (hm _ _ f) (hm _ _ g)) }
  have : F.Full := ⟨by
    intro X Y g
    obtain ⟨f,hf,_⟩ := rel_backward (p X) (p Y) g
    exact ⟨f,(rel_forward (p X) (p Y) f).unique (hm _ _ f) hf⟩⟩
  have : F.Faithful := ⟨by
    intro X Y f g e
    change m X Y f = m X Y g at e
    exact (rel_backward (p X) (p Y) _).unique (hm _ _ f) (e.symm ▸ hm _ _ g)⟩
  have : F.EssSurj := ⟨by
    intro A
    obtain ⟨D,⟨q⟩⟩ := split A
    obtain ⟨M,hM,⟨r⟩,_⟩ := reconstruct D
    let X : RegularModules := ⟨M,hM⟩
    exact ⟨X,compare (p X) ⟨D,r,q⟩⟩⟩
  exact ⟨F,⟨fun X => (p X).d,fun X => (p X).p,fun X => (p X).q,
    fun X => ⟨extendWeights _ _ X.property (p X).p,transport _,reduced _,localExact _,restricts _ _,BoundaryDR.adjunction _ _,BoundaryDR.comparison _ _⟩,
    fun f => by
      obtain ⟨k,hk,ha⟩ := hm _ _ f
      exact ⟨k,hk,ha,analyticMap k,BoundaryDR.natural _ _ _ _ k _ ha⟩⟩,{}⟩

theorem line : Specs.GeoVolumeTwo.DOP04.line := by
  obtain ⟨F,hF,eF⟩ := onLine
  refine ⟨flow,RhEuler.criterion,RhStalk.analytic,RhStalk.comparison,RhStalk.spencer,RhStalk.integer,RhStalk.nonintegral,
    RhPeriod.horizontal,RhPeriod.interval,RhPeriod.restriction,RhPeriod.derived,
    F,realization.asEquivalence,models,fun A => Iso.refl _,eF,inferInstance,
    atlas,fun A => liftCharts (RhDiagrams.DG.frame A),hF,?_⟩
  intro A B f
  let J := RhDiagrams.DG.frame A
  let K := RhDiagrams.DG.frame B
  change Induced _ _ f (𝟙 _ ≫ J.homEquiv K f ≫ 𝟙 _) ∧
    Disks.Compatible _ _ f (𝟙 _ ≫ J.homEquiv K f ≫ 𝟙 _)
  rw [Category.id_comp,Category.comp_id]
  exact ⟨induced J K f,(J.witness K f).compat⟩

end GeoVolumeTwo.DOP04
