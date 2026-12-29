import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C05_LOCAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ManifoldForms
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ProductPrimitive
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.Alternating.Curry

noncomputable section
open CategoryTheory TopologicalSpace Opposite ContinuousAlternatingMap Filter Complex
open scoped ComplexConjugate ContDiff Topology
universe u
namespace FourVolumes.AN05.LocalDolbeault
open ManifoldForms
open private scalar from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ProductPrimitive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n m k p q : ℕ} {x : Cn n}

instance fdReal : FiniteDimensional ℝ (Alt n k) := by
  induction k with
  | zero =>
    let L : Alt n 0 →ₗ[ℝ] ℂ :=
      { toFun := fun a => a 0
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    apply FiniteDimensional.of_injective L
    intro a b h
    ext v
    rw [Subsingleton.elim v 0]
    exact h
  | succ k ih =>
    exact FiniteDimensional.of_injective curryLeftLI.toLinearMap (LinearIsometry.injective (curryLeftLI (𝕜 := ℝ) (E := Cn n) (F := ℂ) (n := k)))

instance fd : FiniteDimensional ℂ (Alt n k) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ _

/-- Twice contraction with the antiholomorphic part of a real tangent vector. -/
def B (w : Cn n) : Alt n (k+1) →L[ℂ] Alt n k :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => a.curryLeft w + I • a.curryLeft (I • w)
    map_add' := by intros; simp; abel
    map_smul' := by
      intro a c
      ext v
      simp [smul_add]
      ring }

lemma Bval (a : Alt n (k+1)) (w : Cn n) (v : Fin k → Cn n) :
    B w a v = a (Fin.cons w v) + I * a (Fin.cons (I • w) v) := rfl

lemma skew (a : Alt n (k+2)) (w z : Cn n) :
    (a.curryLeft w).curryLeft z = -(a.curryLeft z).curryLeft w := by
  have h := a.curryLeft_same (w+z)
  simp only [map_add, curryLeft_add, _root_.add_apply, curryLeft_same,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

lemma Bskew (a : Alt n (k+2)) (w z : Cn n) :
    B w (a.curryLeft z) = -(B w a).curryLeft z := by
  change (a.curryLeft z).curryLeft w + I • (a.curryLeft z).curryLeft (I • w) = _
  rw [skew a z w, skew a z (I • w)]
  ext v
  simp [Bval, Matrix.vecCons, add_comm]

lemma consScale (c : ℂ) (w : Cn n) (v : Fin k → Cn n) :
    Fin.cons (c • w) (c • v) = c • (Fin.cons w v : Fin (k+1) → Cn n) := by
  funext i
  cases i using Fin.cases <;> simp

lemma Bscale (a : Alt n (k+1)) (c : ℂ) (w : Cn n) :
    B (c • w) a = conj c • B w a := by
  have h := anti_scale a.curryLeft c w
  rw [anti_apply,anti_apply,smul_comm (conj c)] at h
  exact (smul_right_injective _ (by norm_num : (2 : ℂ)⁻¹ ≠ 0)) h

lemma sep (r : ℕ) (hr : r ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ c^r ≠ conj c^r := by
  let z := (Real.pi : ℂ) * I / (2*r)
  refine ⟨exp z, exp_ne_zero _, ?_⟩
  intro he
  have h : exp ((r : ℂ)*z - r*conj z) = 1 := by
    rw [exp_sub, exp_nat_mul, exp_nat_mul, exp_conj, ← he, div_self (by simp)]
  have hz : (r : ℂ)*z - r*conj z = Real.pi*I := by
    simp [z, map_ofNat]
    field_simp
    ring
  rw [hz,exp_pi_mul_I] at h
  norm_num at h



def Free : {k : ℕ} → Alt n k → Prop
  | 0, _ => True
  | _+1, a => ∀ w, B w a = 0

lemma freePure (a : Alt n k) (h : Free a) : Pure k 0 a := by
  change ∀ (c : ℂ) (v : Fin k → Cn n), a (c • v) = (c^k * conj c^0) * a v
  intro c v
  simp only [pow_zero,mul_one]
  induction k with
  | zero => rw [Subsingleton.elim (c • v) v,pow_zero,one_mul]
  | succ k ih =>
    have hf : ∀ w, B w a = 0 := h
    have hs (w : Cn n) : a.curryLeft (c • w) = c • a.curryLeft w := by
      have hi : a.curryLeft (I • w) = I • a.curryLeft w := by
        have hh : a.curryLeft w + I • a.curryLeft (I • w) = 0 := hf w
        rw [eq_neg_of_add_eq_zero_left hh,smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]
      rw [show c • w = c.re • w + c.im • (I • w) by
        rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, re_add_im],
        map_add,map_smul,map_smul,hi,← Complex.coe_smul,← Complex.coe_smul c.im,
        smul_smul,← add_smul,re_add_im]
    have ht (w : Cn n) : Free (a.curryLeft w) := by
      cases k with
      | zero => trivial
      | succ k =>
        intro z
        rw [Bskew,hf,curryLeft_zero]; simp []
    obtain ⟨w,u,rfl⟩ : ∃ w u, v = Fin.cons w u := ⟨_,_,(Fin.cons_self_tail v).symm⟩
    rw [← consScale]
    change a.curryLeft (c • w) (c • u) = c^(k+1) * a.curryLeft w u
    rw [hs,ContinuousAlternatingMap.smul_apply,ih _ (ht w),smul_eq_mul,pow_succ]
    ring

lemma Bweight (a : Alt n (k+1)) (w : Cn n) (c t : ℂ)
    (h : ∀ v, a (c • v) = t * a v) (v : Fin k → Cn n) :
    conj c * B w a (c • v) = t * B w a v := by
  change (conj c • B w a) (c • v) = _
  rw [← Bscale,Bval,smul_comm I c,consScale,consScale,h,h,Bval]
  ring

/-- Repeated antiholomorphic contraction would increase the excess r.
At degree zero distinct scaling characters cannot agree on a nonzero value. -/
lemma noNegative (a : Alt n k) (r : ℕ) (hr : r ≠ 0)
    (h : ∀ c : ℂ, c ≠ 0 → ∀ v, a (c • v) = c^(k+r) / conj c^r * a v) :
    a = 0 := by
  induction k generalizing r with
  | _ =>
    have hf : Free a := by
      first
      | trivial
      | intro w
        rename_i l ih
        apply ih _ (r+1) (by omega)
        intro c hc v
        apply mul_left_cancel₀ (show conj c ≠ 0 by simp [hc])
        rw [Bweight a w c _ (h c hc), Nat.succ_add, Nat.add_succ l r,pow_succ _ r]
        have hcc : conj c ≠ 0 := by simp [hc]
        field_simp
    obtain ⟨c,hc,hn⟩ := sep r hr
    ext v
    have he := h c hc v
    erw [freePure a hf c v, pow_zero,mul_one,pow_add c _ r] at he
    by_contra hv
    change a v ≠ 0 at hv
    apply hn
    have hcc : conj c ≠ 0 := by simp [hc]
    field_simp at he
    exact he.symm



lemma freeZero (a : Alt n (k+1)) (h : Pure (k+1) 0 a) (w : Cn n) : B w a = 0 := by
  apply noNegative _ 1 one_ne_zero
  intro c hc v
  apply mul_left_cancel₀ (show conj c ≠ 0 by simp [hc])
  rw [Bweight a w c _ (h c)]
  simp only [pow_zero,mul_one,pow_one]
  have hcc : conj c ≠ 0 := by simp [hc]
  field_simp

lemma Bpure (a : Alt n (p+q+1)) (h : Pure p (q+1) a) (w : Cn n) :
    Pure p q (B w a) := by
  intro c v
  by_cases hc : c = 0
  · subst c
    cases p <;> cases q
    · rw [show (0 : ℂ) • v = v by funext i; exact Fin.elim0 i]; simp
    all_goals
      rw [zero_smul]
      have hz : B w a (0 : Fin (_+1) → Cn n) = 0 := by
        apply (B w a).map_coord_zero (0 : Fin (_+1))
        rfl
      simp [hz]
  apply mul_left_cancel₀ (show conj c ≠ 0 by simp [hc])
  rw [Bweight a w c _ (h c),pow_succ]
  ring

variable {a : Cn n → Alt n k}

lemma antiComp {l : ℕ} (L : Alt n k →L[ℂ] Alt n l) (ha : DifferentiableAt ℝ a x)
    (w : Cn n) :
    anti n l (fderiv ℝ (L ∘ a) x) w = L (anti n k (fderiv ℝ a x) w) := by
  rw [anti_apply, anti_apply, fderiv_comp x (L.differentiableAt.restrictScalars ℝ) ha,
    (L.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

/-- Cartan identity for a constant antiholomorphic contraction. -/
lemma cartan {f : Cn n → Alt n (k+1)} (ha : DifferentiableAt ℝ f x) (w : Cn n) :
    B w (dbar f x) = (2 : ℂ) • anti n _ (fderiv ℝ f x) w - dbar (B w ∘ f) x := by
  ext v
  rw [Bval,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,
    dbar, dbar, alternatizeUncurryFin_apply,alternatizeUncurryFin_apply,
    alternatizeUncurryFin_apply, Fin.sum_univ_succ (n := k+1), Fin.sum_univ_succ (n := k+1)]
  simp only [Fin.val_zero, pow_zero,one_smul,Fin.cons_zero,Fin.removeNth_zero,
    Fin.tail_cons,anti_scale,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    conj_I,Fin.cons_succ, Fin.val_succ]

  rw [mul_add,Finset.mul_sum,add_add_add_comm,← Finset.sum_add_distrib,
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · rw [← mul_assoc, mul_neg,I_mul_I]; ring
  apply Finset.sum_congr rfl
  intro i _
  have hr (u : Cn n) : i.succ.removeNth (α := fun _ => Cn n) (Fin.cons u v) = (Fin.cons u (i.removeNth v) : Fin (k+1) → Cn n) := Fin.cons_comp_succ_succAbove u v i
  rw [hr,hr]
  rw [antiComp _ ha,Bval]
  simp only [pow_succ,zsmul_eq_mul,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

lemma dzero : dbar (0 : Cn n → Alt n k) x = 0 :=
  holoD (differentiableAt_const _)

lemma closedFree (ha : DifferentiableAt ℝ a x) (hc : dbar a x = 0)
    (hf : ∀ᶠ y in 𝓝 x, Free (a y)) (w : Cn n) :
    anti n k (fderiv ℝ a x) w = 0 := by
  cases k with
  | zero =>
    ext v
    have h := DFunLike.congr_fun hc (Fin.cons w v)
    simpa [dbar,alternatizeUncurryFin_apply] using h
  | succ k =>
    have hb : B w ∘ a =ᶠ[𝓝 x] 0 := hf.mono fun y hy => hy w
    have h := cartan ha w
    rw [hc,_root_.map_zero,congrD hb,dzero,sub_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

lemma holoOfFree (ha : DifferentiableAt ℝ a x) (hc : dbar a x = 0)
    (hf : ∀ᶠ y in 𝓝 x, Free (a y)) : DifferentiableAt ℂ a x := by
  let L := fderiv ℝ a x
  have hs (c : ℂ) (v : Cn n) : L (c • v) = c • L v := by
    have hi : L (I • v) = I • L v := by
      have hh := closedFree ha hc hf v
      rw [anti_apply] at hh
      have he : L v + I • L (I • v) = 0 :=
        (smul_eq_zero.mp hh).resolve_left (by norm_num)
      erw [eq_neg_of_add_eq_zero_left he,smul_neg,smul_smul,I_mul_I]; ext; simp
    erw [show c • v = c.re • v + c.im • (I • v) by
      rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, re_add_im],
      map_add,map_smul,map_smul,hi]
    ext u
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,Complex.real_smul,smul_eq_mul]
    conv => rhs; lhs; rw [← re_add_im c]
    ring
  let M : Cn n →L[ℂ] Alt n k :=
    { toFun := L
      map_add' := map_add _
      map_smul' := hs
      cont := L.continuous }
  have hh : HasFDerivAt a M x := hasFDerivAt_of_restrictScalars ℝ ha.hasFDerivAt rfl
  exact hh.differentiableAt

theorem kernel : Expected.kernel.{u} := by
  intro X A p C U s
  constructor
  · intro hc
    have hv := ((C.smooth 0).image U _).mp ⟨s,rfl⟩
    have ht : Valid A p 0 true ((C.smooth 0).ev U s) := by
      intro y n e he hy
      obtain ⟨hp,hs,_,ht⟩ := hv y n e he hy
      refine ⟨hp,hs,fun _ => holoOfFree (hs.differentiableAt (by simp)) ?_ ?_,ht⟩
      · rw [← C.formula 0 U s y n e he hy,hc,_root_.map_zero]; rfl
      · filter_upwards [hv.pureNear he y hy] with z hz
        cases p with
        | zero => trivial
        | succ p => exact freeZero _ hz
    obtain ⟨t,he⟩ := (C.omega.image U _).mpr ht
    exact ⟨t,(C.smooth 0).inj U ((C.inc_ev U t).trans he)⟩
  · rintro ⟨t,rfl⟩
    have h := congrArg (fun f : C.omega.sheaf ⟶ (C.smooth 1).sheaf =>
      f.hom.app (op U) t) C.closed
    exact h

abbrev unitVec (j : Fin n) : Cn n := Pi.single j 1
abbrev barD (a : Cn n → Alt n k) (j : Fin n) (x : Cn n) :=
  anti n k (fderiv ℝ a x) (unitVec j)

lemma partialCoord (L : Alt n k →L[ℂ] ℂ) (ha : DifferentiableAt ℝ a x) (j : Fin n) :
    partialZBar j (L ∘ a) x = L (barD a j x) := by
  have hd := (L.differentiableAt.restrictScalars ℝ).comp x ha
  have hi : I • unitVec j = Pi.single j I := by
    ext r; simp [unitVec,Pi.single_apply]
  rw [partialZBar,partialX,partialY,hd.lineDeriv_eq_fderiv,hd.lineDeriv_eq_fderiv,
    fderiv_comp x (L.differentiableAt.restrictScalars ℝ) ha,
    (L.hasFDerivAt.restrictScalars ℝ).fderiv,barD,anti_apply,hi]
  simp [unitVec]; ring

lemma barSum {ι : Type} [Fintype ι] (g : ι → Cn n → ℂ) (b : ι → Alt n k)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (j : Fin n) :
    barD (fun y => ∑ i, g i y • b i) j x = ∑ i, partialZBar j (g i) x • b i := by
  have hi : I • unitVec j = Pi.single j I := by
    ext r; simp [unitVec,Pi.single_apply]
  have hd (i : ι) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => g i y • b i) x := (hg i).smul_const _
  rw [barD,anti_apply,hi,fderiv_fun_sum hd]
  simp only [_root_.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  erw [fderiv_smul_const (hg i) (b i),partialZBar,partialX,partialY,
    (hg i).lineDeriv_eq_fderiv,(hg i).lineDeriv_eq_fderiv]
  ext v
  simp [unitVec]
  ring

abbrev box (W : Fin n → Set ℂ) := Set.univ.pi W

/-- Solve in a basis of the prescribed subspace. Extending its coordinate
functionals to the ambient space avoids any constraint outside the box. -/
lemma vectorSolve {W : Fin n → Set ℂ} (hw : ∀ i, IsOpen (W i))
    (j : Fin n) {V : Set ℂ} (hv : IsCompact (closure V)) (hs : closure V ⊆ W j)
    (S : Submodule ℂ (Alt n k)) (ha : ∀ x ∈ box W, ContDiffAt ℝ ∞ a x)
    (hS : ∀ x ∈ box W, a x ∈ S) :
    ∃ b : Cn n → Alt n k, (∀ x, b x ∈ S) ∧ (∀ x ∈ box W, ContDiffAt ℝ ∞ b x) ∧
      (∀ x ∈ box W, x j ∈ V → barD b j x = a x) ∧
      ∀ l, l ≠ j → (∀ x ∈ box W, barD a l x = 0) → ∀ x ∈ box W, barD b l x = 0 := by
  let : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  let e := Module.finBasis ℂ S
  let T := Fin (Module.finrank ℂ S)
  let R := LinearMap.leftInverse (K := ℂ) (V := ↥S) (V' := Alt n k) S.subtype
  let L : T → Alt n k →L[ℂ] ℂ := fun i =>
    ((e.coord i).comp R).toContinuousLinearMap
  have ho : IsOpen (box W) := isOpen_set_pi Set.finite_univ fun i _ => hw i
  have h (i : T) := scalar hw j hv hs (L i ∘ a) (fun y hy =>
    (((L i).restrictScalars ℝ).contDiff.contDiffAt.comp y (ha y hy)).contDiffWithinAt)
  choose g hg hj hl using h
  have hd (x) (hx : x ∈ box W) (i : T) :=
    (hg i).contDiffAt (ho.mem_nhds hx)
  refine ⟨fun y => ∑ i, g i y • (e i).val,
    fun y => S.sum_mem (fun i _ => S.smul_mem _ (e i).property),
    fun y hy => ContDiffAt.sum (fun i _ => (hd y hy i).smul contDiffAt_const),?_,?_⟩
  · intro y hy hyj
    rw [barSum g _ (fun i => (hd y hy i).differentiableAt (by simp))]
    simp only [hj _ y hy hyj]
    let t : S := ⟨a y,hS y hy⟩
    have he : ∀ i, L i (a y) = e.repr t i := by
      intro i
      change e.coord i (R (S.subtype t)) = _
      unfold R
      erw [LinearMap.leftInverse_apply_of_inj (K := ℂ) (V := ↥S) (V' := Alt n k) (f := S.subtype) S.ker_subtype]
      rfl
    simp only [Function.comp_apply,he]
    simpa only [_root_.map_sum,map_smul] using! congrArg S.subtype (e.sum_repr t)
  · intro l hlj hz y hy
    rw [barSum g _ (fun i => (hd y hy i).differentiableAt (by simp))]
    apply Finset.sum_eq_zero
    intro i _
    rw [hl i l hlj _ y hy]
    · ext; simp
    intro z hz'
    rw [partialCoord _ ((ha z hz').differentiableAt (by simp)),hz z hz',_root_.map_zero]



def Kill (w : Cn n) : {k : ℕ} → Alt n k → Prop
  | 0, _ => True
  | _+1, a => B w a = 0

lemma Bdiff (ha : DifferentiableAt ℝ a x) (w : Cn n)
    (h : ∀ᶠ y in 𝓝 x, Kill w (a y)) :
    B w (dbar a x) = (2 : ℂ) • anti n k (fderiv ℝ a x) w := by
  cases k with
  | zero =>
    ext v
    rw [Bval,dbar,alternatizeUncurryFin_apply,alternatizeUncurryFin_apply]
    simp [anti_scale]
    ring_nf
    simp [I_sq]
    ring
  | succ k =>
    have he : B w ∘ a =ᶠ[𝓝 x] 0 := h.mono fun _ hy => hy
    rw [cartan ha,congrD he,dzero,sub_zero]

lemma Banti (a : Alt n (k+2)) (w z : Cn n) :
    B w (B z a) = -B z (B w a) := by
  change B w (a.curryLeft z + I • a.curryLeft (I • z)) = _
  rw [map_add,map_smul,Bskew,Bskew,smul_neg,← neg_add]
  rfl

/-- Pure forms whose antiholomorphic indices belong to s. -/
def restricted (p q : ℕ) (s : Finset (Fin n)) : Submodule ℂ (Alt n (p+q)) where
  carrier := {a | Pure p q a ∧ ∀ i ∉ s, Kill (unitVec i) a}
  zero_mem' := by
    refine ⟨by intro c v; simp, ?_⟩
    intro i _
    cases p+q <;> simp [Kill]
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨fun c v => by simp [ha c v,hb c v,mul_add],?_⟩
    intro i hi
    have H {l} (u v : Alt n l) (hu : Kill (unitVec i) u) (hv : Kill (unitVec i) v) :
        Kill (unitVec i) (u+v) := by
      cases l <;> simp_all only [Kill,map_add,add_zero]
    exact H a b (ha' i hi) (hb' i hi)
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    refine ⟨fun t v => by simp [ha t v]; ring,?_⟩
    intro i hi
    have H {l} (u : Alt n l) (hu : Kill (unitVec i) u) :
        Kill (unitVec i) (c • u) := by
      cases l <;> simp_all only [Kill,map_smul]
      ext
      simp
    exact H a (ha' i hi)

lemma Dadd {b : Cn n → Alt n k} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    dbar (a+b) x = dbar a x + dbar b x := by
  unfold dbar
  rw [fderiv_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)), map_add]
  exact map_add (alternatizeUncurryFinCLM ℝ (Cn n) ℂ) _ _

lemma Dsub {b : Cn n → Alt n k} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    dbar (a-b) x = dbar a x - dbar b x := by
  unfold dbar
  rw [fderiv_sub (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)), map_sub (anti n k)]
  exact map_sub (alternatizeUncurryFinCLM ℝ (Cn n) ℂ) _ _


lemma emptyZero (a : Alt n (p+q+1)) (ha : Pure p (q+1) a)
    (h : ∀ i, B (unitVec i) a = 0) : a = 0 := by
  have hf : Free a := by
    intro w
    have hw : ∑ j, w j • unitVec j = w := by
      ext i
      simp [Finset.sum_apply,unitVec,Pi.single_apply]
    rw [← hw]
    change a.curryLeft _ + I • a.curryLeft (I • ∑ j, w j • unitVec j) = 0
    rw [Finset.smul_sum,_root_.map_sum,_root_.map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => (Bscale a (w i) (unitVec i)).trans (by rw [h]; ext; simp)
  obtain ⟨c,hc,hn⟩ := sep (q+1) (by omega)
  ext v
  have he := ha c v
  erw [freePure a hf c v,pow_zero,mul_one] at he
  change c^(p+(q+1)) * a v = _ at he
  rw [pow_add] at he
  by_contra hv
  change a v ≠ 0 at hv
  exact hn (mul_left_cancel₀ (pow_ne_zero _ hc) (mul_right_cancel₀ hv he))

lemma killedD (ha : DifferentiableAt ℝ a x) (hc : dbar a x = 0)
    (j : Fin n) (h : ∀ᶠ y in 𝓝 x, Kill (unitVec j) (a y)) : barD a j x = 0 := by
  have eq := Bdiff ha _ h
  rw [hc,_root_.map_zero] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left (by norm_num)

lemma Bkill (a : Alt n (k+1)) (w z : Cn n) (h : w = z ∨ B w a = 0) :
    Kill w (B z a) := by
  cases k with
  | zero => trivial
  | succ k =>
    change B w (B z a) = 0
    rcases h with rfl | h
    · have hh := Banti a w w
      ext v
      have he := DFunLike.congr_fun hh v
      simp only [ContinuousAlternatingMap.neg_apply] at he
      exact (mul_eq_zero.mp (show (2 : ℂ) * B w (B w a) v = 0 by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr he)).resolve_left (by norm_num)
    rw [Banti,h,_root_.map_zero,neg_zero]

/-- Correct the j-component on a smaller neighbourhood. The scalar solver
preserves the vanishing derivatives in the already eliminated directions. -/
lemma eliminate {f : Cn n → Alt n (p+q+1)} (s : Finset (Fin n)) (j : Fin n)
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ Pure p (q+1) (f y) ∧ dbar f y = 0 ∧
      ∀ i ∉ insert j s, B (unitVec i) (f y) = 0) :
    ∃ b : Cn n → Alt n (p+q), ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y ∧ Pure p q (b y) ∧
      ∀ i ∉ s, B (unitVec i) (dbar b y) = B (unitVec i) (f y) := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  rw [ball_pi x hr] at hh
  let W := fun i => Metric.ball (x i) r
  let V := Metric.ball (x j) (r/2)
  have hw : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
  have ho : IsOpen (box W) := isOpen_set_pi Set.finite_univ fun i _ => hw i
  have hv : IsCompact (closure V) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hs : closure V ⊆ W j := Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (half_lt_self hr))
  let L : Alt n (p+q+1) →L[ℂ] Alt n (p+q) := (2 : ℂ)⁻¹ • B (unitVec j)
  have hp (y) (hy : y ∈ box W) : L (f y) ∈ restricted p q s := by
    apply (restricted p q s).smul_mem
    refine ⟨Bpure _ (hh hy).2.1 _,?_⟩
    intro i hi
    apply Bkill
    by_cases he : i = j
    · exact Or.inl (by rw [he])
    exact Or.inr ((hh hy).2.2.2 i (by simp [he,hi]))
  obtain ⟨b,hb,hd,hj,hl⟩ := vectorSolve hw j hv hs (restricted p q s)
    (a := L ∘ f) (fun y hy => (L.restrictScalars ℝ).contDiff.contDiffAt.comp y
      (hh hy).1) hp
  refine ⟨b,?_⟩
  have hx : x ∈ box W := fun _ _ => Metric.mem_ball_self hr
  filter_upwards [ho.mem_nhds hx,
    (continuous_apply j).continuousAt.eventually
      (Metric.ball_mem_nhds (x j) (half_pos hr))] with y hy hyv
  refine ⟨hd y hy,(hb y).1,?_⟩
  intro i hi
  rw [Bdiff ((hd y hy).differentiableAt (by simp)) _
    (Eventually.of_forall fun z => (hb z).2 i hi)]
  change (2 : ℂ) • barD b i y = _
  by_cases he : i = j
  · subst i
    rw [hj y hy hyv]
    change (2 : ℂ) • ((2 : ℂ)⁻¹ • B (unitVec j) (f y)) = _
    ext; simp
  have hi' : i ∉ insert j s := by simp [he,hi]
  have hz (z) (hz : z ∈ box W) : barD (L ∘ f) i z = 0 := by
    have df := (hh hz).1.differentiableAt (by simp)
    rw [barD,antiComp L df,show anti n _ (fderiv ℝ f z) (unitVec i) = 0 from
      killedD df (hh hz).2.2.1 i ((ho.eventually_mem hz).mono fun _ ht =>
        (hh ht).2.2.2 i hi'),_root_.map_zero]
  rw [hl i he hz y hy,(hh hy).2.2.2 i hi']
  ext; simp


/-- Induct on the set of remaining antiholomorphic coordinates. -/
theorem solveChart {f : Cn n → Alt n (p+q+1)} (s : Finset (Fin n))
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ Pure p (q+1) (f y) ∧ dbar f y = 0 ∧
      ∀ i ∉ s, B (unitVec i) (f y) = 0) :
    ∃ b : Cn n → Alt n (p+q), ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y ∧ Pure p q (b y) ∧
      dbar b y = f y := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0,?_⟩
    filter_upwards [h] with y hy
    refine ⟨contDiffAt_const,by intro c v; simp,?_⟩
    exact dzero.trans (emptyZero _ hy.2.1 (fun i => hy.2.2.2 i (by simp))).symm
  | @insert j s hj ih =>
    obtain ⟨b,hb⟩ := eliminate s j h
    have hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f - dbar b) y ∧
        Pure p (q+1) ((f - dbar b) y) ∧ dbar (f - dbar b) y = 0 ∧
        ∀ i ∉ s, B (unitVec i) ((f - dbar b) y) = 0 := by
      filter_upwards [h,hb,eventually_eventually_nhds.mpr hb] with y hy ht hn
      have hd := smoothD ht.1
      have hp := pureD (p := p) (q := q) (ht.1.differentiableAt (by simp))
        (hn.mono fun _ hz => hz.2.1)
      refine ⟨hy.1.sub hd,?_,?_,?_⟩
      · intro c v
        change f y (c • v) - dbar b y (c • v) = _ * (f y v - dbar b y v)
        erw [hy.2.1 c v,hp c v,mul_sub]
        rfl
      · rw [Dsub hy.1 hd,hy.2.2.1,squareD ht.1,sub_zero]
      · intro i hi
        rw [Pi.sub_apply,map_sub,ht.2.2 i hi,sub_self]
    obtain ⟨c,hc⟩ := ih hr
    refine ⟨b+c,?_⟩
    filter_upwards [hb,hc] with y hy hz
    refine ⟨hy.1.add hz.1,?_,?_⟩
    · intro t v
      simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,hy.2.1 t v,hz.2.1 t v,mul_add]
    rw [Dadd hy.1 hz.1,hz.2.2,Pi.sub_apply,add_sub_cancel]

lemma smoothOfInjective {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (hi : Function.Injective L) {f : Cn n → E}
    (h : ContDiffAt ℝ ∞ (fun y => L (f y)) x) : ContDiffAt ℝ ∞ f x := by
  have hh := L.leftInverse.toContinuousLinearMap.contDiff.contDiffAt.comp x h
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun y =>
    (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) (f y)).symm)

lemma smoothComp {f : Cn n → Alt m k} {g : Cn n → Cn n →L[ℝ] Cn m}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (f y).compContinuousLinearMap (g y)) x := by
  induction k with
  | zero =>
    let ev (l : ℕ) : Alt l 0 →ₗ[ℝ] ℂ :=
      { toFun := fun a => a 0
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    apply smoothOfInjective (ev n)
    · intro a b h
      ext v
      rw [Subsingleton.elim v 0]
      exact h
    apply ((ev m).toContinuousLinearMap.contDiff.contDiffAt.comp x hf).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro y
    change f y (g y ∘ (0 : Fin 0 → Cn n)) = f y 0
    rw [Subsingleton.elim (g y ∘ (0 : Fin 0 → Cn n)) 0]
  | succ k ih =>
    let L := curryLeftLI (𝕜 := ℝ) (E := Cn n) (F := ℂ) (n := k)
    apply smoothOfInjective (F := Cn n →L[ℝ] Alt n k) L.toLinearMap L.injective
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro w
    have hs : ContDiffAt ℝ ∞ (fun y => (f y).curryLeft (g y w)) x :=
      ((curryLeftLI (𝕜 := ℝ) (E := Cn m) (F := ℂ) (n := k)).toContinuousLinearMap.contDiff.contDiffAt.comp x hf).clm_apply
        (hg.clm_apply contDiffAt_const)
    apply (ih hs).contDiffWithinAt.congr
    all_goals intros; exact curryLeft_compContinuousLinearMap _ _ _

variable {X : TopCat.{u}} {A : ComplexAtlas X}
  {e : OpenPartialHomeomorph X (Cn n)} {d : OpenPartialHomeomorph X (Cn m)}
  {y : X}

lemma changeMem (he : y ∈ e.source) (hd : y ∈ d.source) :
    e y ∈ e.target ∩ e.symm ⁻¹' d.source :=
  ⟨e.map_source he, by simpa only [Set.mem_preimage,e.left_inv he] using hd⟩

lemma changeSmooth (he : e ∈ A.charts n) (hd : d ∈ A.charts m)
    (hy : y ∈ e.source) (hz : y ∈ d.source) :
    ContDiffAt ℝ ∞ (d ∘ e.symm) (e y) := by
  have h := A.change e d he hd
  exact ((contDiffOn_pi.mpr (fun i => holoSmooth h.1 (h.2 i))).restrict_scalars ℝ).contDiffAt
    (h.1.mem_nhds (changeMem hy hz))

lemma changeDiff (he : e ∈ A.charts n) (hd : d ∈ A.charts m)
    (hy : y ∈ e.source) (hz : y ∈ d.source) :
    DifferentiableAt ℂ (d ∘ e.symm) (e y) := by
  have h := A.change e d he hd
  exact ((holomorphicMapIff h.1).mp h).differentiableAt (h.1.mem_nhds (changeMem hy hz))

lemma chain {l : ℕ} {r : OpenPartialHomeomorph X (Cn l)}
    (he : e ∈ A.charts n) (hd : d ∈ A.charts m) (hr : r ∈ A.charts l)
    (hy : y ∈ e.source) (hz : y ∈ d.source) (ht : y ∈ r.source) :
    fderiv ℝ (r ∘ e.symm) (e y) =
      (fderiv ℝ (r ∘ d.symm) (d y)).comp (fderiv ℝ (d ∘ e.symm) (e y)) := by
  have heq : r ∘ e.symm =ᶠ[𝓝 (e y)] (r ∘ d.symm) ∘ (d ∘ e.symm) := by
    filter_upwards [(A.change e d he hd).1.mem_nhds (changeMem hy hz)] with z h
    simp only [Function.comp_apply,d.left_inv h.2]
  have hh : DifferentiableAt ℝ (r ∘ d.symm) ((d ∘ e.symm) (e y)) := by
    rw [Function.comp_apply,e.left_inv hy]
    exact (changeDiff hd hr hz ht).restrictScalars ℝ
  rw [heq.fderiv_eq,fderiv_comp _ hh ((changeDiff he hd hy hz).restrictScalars ℝ),
    Function.comp_apply,e.left_inv hy]

variable {V : Opens X}
/-- Express a form given in e in every chart by pullback. -/
def liftForm (A : ComplexAtlas X) (e : OpenPartialHomeomorph X (Cn n))
    (b : Cn n → Alt n k) (y : V) : Fiber A k y.val :=
  fun _ d => (b (e y.val)).compContinuousLinearMap
    (fderiv ℝ (e ∘ d.val.symm) (d.val y.val))

lemma liftRep {b : Cn n → Alt n k} (_hV : (V : Set X) ⊆ e.source)
    (hd : d ∈ A.charts m) (z : V) (hz : z.val ∈ d.source) :
    rep A (liftForm (V := V) A e b) d hd =ᶠ[𝓝 (d z.val)] pull (e ∘ d.symm) b := by
  apply nearby hd z hz
  intro t ht
  rw [rep_at _ hd t ht,pull,Function.comp_apply,d.left_inv ht]
  rfl

lemma liftValid {b : Cn n → Alt n (p+q)}
    (he : e ∈ A.charts n) (hV : (V : Set X) ⊆ e.source)
    (hb : ∀ z : V, ContDiffAt ℝ ∞ b (e z.val) ∧ Pure p q (b (e z.val))) :
    Valid A p q false (liftForm (V := V) A e b) := by
  intro z m d hd hz
  have ht := hV z.property
  have hs := changeSmooth hd he hz ht
  have hp := pullPure (a := b) (changeDiff hd he hz ht) (p := p) (q := q)
  unfold pull at hp
  rw [Function.comp_apply,d.left_inv hz] at hp
  refine ⟨hp (hb z).2,?_,by simp,?_⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ (liftRep hV hd z hz)
    have h : ContDiffAt ℝ ∞ b ((e ∘ d.symm) (d z.val)) := by
      rw [Function.comp_apply,d.left_inv hz]
      exact (hb z).1
    exact smoothComp (h.comp _ hs) (hs.fderiv_right (m := ∞) (by simp))
  · intro l r hr ht'
    simp only [liftForm]
    rw [chain hd hr he hz ht' ht]
    rfl

theorem exactLocal : Expected.exactLocal.{u} := by
  intro X A p C q U x s hc
  obtain ⟨n,e,he,hx⟩ := A.cover x.val
  let f := (C.smooth (q+1)).ev U s
  have hf : Valid A p (q+1) false f := ((C.smooth (q+1)).image U _).mp ⟨s,rfl⟩
  have hh : ∀ᶠ y in 𝓝 (e x.val), ContDiffAt ℝ ∞ (rep A f e he) y ∧
      Pure p (q+1) (rep A f e he y) ∧ dbar (rep A f e he) y = 0 ∧
      ∀ i ∉ (Finset.univ : Finset (Fin n)), B (unitVec i) (rep A f e he y) = 0 := by
    apply nearby he x hx
    intro z hz
    refine ⟨(hf z n e he hz).2.1,?_,?_,by simp⟩
    · rw [rep_at _ he z hz]
      exact (hf z n e he hz).1
    · unfold f
      rw [← C.formula (q+1) U s z n e he hz,hc,_root_.map_zero]
      rfl
  obtain ⟨b,hb⟩ := solveChart (p := p) (q := q) Finset.univ hh
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp hb
  let V : Opens X := ⟨(U : Set X) ∩ (e.source ∩ e ⁻¹' W),
    U.isOpen.inter (e.isOpen_inter_preimage ho)⟩
  let i : V ⟶ U := homOfLE (fun _ h => h.1)
  have hV : (V : Set X) ⊆ e.source := fun _ h => h.2.1
  have hv := liftValid (b := b) (p := p) (q := q) he hV (fun z =>
    ⟨(hW z.property.2.2).1,(hW z.property.2.2).2.1⟩)
  obtain ⟨t,ht⟩ := ((C.smooth q).image V _).mpr hv
  refine ⟨V,⟨x.property,hx,hw⟩,i,t,(C.smooth (q+1)).inj V ?_⟩
  funext z m D
  obtain ⟨d,hd,hz⟩ := D
  rw [C.formula q V t z m d hd hz,ht,(C.smooth (q+1)).res i s z,congrD (liftRep hV hd z hz)]
  have hy := hV z.property
  have hn := natural (p := p) (q := q) (A.change d e hd he) (changeMem hz hy) b
  rw [Function.comp_apply,d.left_inv hz] at hn
  have hmem : e z.val ∈ W := z.property.2.2
  have eq := hn (hW hmem).1 ((ho.eventually_mem hmem).mono fun _ hu => (hW hu).2.1)
  rw [eq,pull,Function.comp_apply,d.left_inv hz,(hW hmem).2.2]
  have hr : rep A f e he (e z.val) = f (i z) n ⟨e,he,hy⟩ := rep_at f he (i z) hy
  rw [hr]
  exact ((hf (i z) m d hd hz).2.2.2 n e he hy).symm

end FourVolumes.AN05.LocalDolbeault

