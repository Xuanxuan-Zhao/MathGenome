import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhBlocks
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhEuler

noncomputable section
namespace GeoVolumeTwo.RhBlocks
open RH RhEuler RhOpen.Bands Module
attribute [local instance] scalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000
variable {M L : ModD}

lemma nilOn (μ : ℂ) [FiniteDimensional ℂ (weightSpace M μ)]
    (f : End ℂ (weightSpace M μ))
    (hf : ∀ x, (f x).val = T M x.val - μ • x.val) : IsNilpotent f := by
  have h (n : ℕ) (x : weightSpace M μ) :
      ((f^n) x).val = ((T M - μ • 1)^n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,hf,ih]
      rfl
  refine ⟨f.maxGenEigenspaceIndex 0, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x ∈ f.maxGenEigenspace 0 := by
    obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp x.property
    apply (End.mem_maxGenEigenspace _ _ _).mpr
    refine ⟨n,?_⟩
    rw [zero_smul,sub_zero]
    exact Subtype.ext ((h n x).trans hn)
  rw [End.maxGenEigenspace_eq, End.mem_genEigenspace_nat,zero_smul,sub_zero] at hx
  exact hx

def edgeA (M : ModD) : weightSpace M 0 →ₗ[ℂ] weightSpace M (-1) :=
  (downD M).restrict fun x hx => by
    simpa using shift_gen _ _ (downD M) (-1) down_comm 0 x hx

def edgeB (M : ModD) : weightSpace M (-1) →ₗ[ℂ] weightSpace M 0 :=
  (upZ M).restrict fun x hx => by
    simpa using shift_gen _ _ (upZ M) 1 up_comm (-1) x hx

def residueNil (M : ModD) (μ : ℂ) : End ℂ (weightSpace M μ) :=
  (T M).restrict (p := weightSpace M μ) (fun _ h =>
    End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T M)) _ h) - μ • 1

lemma finiteSupport (hm : RegularHolonomic M) :
    {α : Index | Nontrivial (weightSpace M α.val)}.Finite := by
  obtain ⟨s,hs⟩ := (weights M hm).2
  apply ((s.finite_toSet.image (fun t => t - (⌊t.re⌋ : ℂ))).preimage
    ((Subtype.val_injective : Function.Injective (Subtype.val : Index → ℂ)).injOn)).subset
  intro α hα
  have : Nontrivial (weightSpace M α.val) := hα
  obtain ⟨x,hx⟩ := exists_ne (0 : weightSpace M α.val)
  obtain ⟨t,ht,k,hk⟩ := hs α.val (by
    intro e
    apply hx
    apply Subtype.ext
    exact (show weightSpace M α.val ≤ ⊥ from le_of_eq e) x.property)
  refine ⟨t,ht,?_⟩
  have he := congrArg (fun a : ℂ => ⌊a.re⌋) hk
  simp only [Complex.add_re,Complex.intCast_re,Int.floor_add_intCast,α.property.1] at he
  change t - (⌊t.re⌋ : ℂ) = α.val
  rw [show ⌊t.re⌋ = -k by omega,Int.cast_neg,sub_neg_eq_add,hk]

theorem extract : Specs.GeoVolumeTwo.RhBlocks.extract := by
  intro M hm
  have fin : ∀ μ, FiniteDimensional ℂ (weightSpace M μ) := (weights M hm).1
  let D : Diagram := {
    U := ModuleCat.of ℂ (weightSpace M 0)
    W := ModuleCat.of ℂ (weightSpace M (-1))
    V := fun α => ModuleCat.of ℂ (weightSpace M α.val)
    finU := fin _
    finW := fin _
    finV := fun _ => fin _
    support := finiteSupport hm
    a := edgeA M
    b := edgeB M
    N := fun α => residueNil M α.val
    ba := nilOn 0 ((edgeB M).comp (edgeA M)) fun x => by
      rw [zero_smul,sub_zero]
      exact up_down x.val
    ab := nilOn (-1) ((edgeA M).comp (edgeB M)) fun x => by
      rw [neg_smul,one_smul,sub_neg_eq_add]
      exact down_up x.val
    nil := fun α => nilOn α.val (residueNil M α.val) fun _ => rfl }
  exact ⟨D,⟨⟨LinearEquiv.refl ℂ _,LinearEquiv.refl ℂ _,fun _ => LinearEquiv.refl ℂ _,
    fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩⟩⟩

variable {D B : Diagram}

def shift (hm : RegularHolonomic M) (μ ν : ℂ) (h : μ ≠ -1) (e : μ+1 = ν) :
    weightSpace M μ ≃ₗ[ℂ] weightSpace M ν :=
  let b : Set.BijOn (upZ M) (weightSpace M μ) (weightSpace M ν) :=
    e ▸ adjacent M hm μ h
  LinearEquiv.ofBijective ((upZ M).restrict b.mapsTo) b.bijective

lemma shift_back (hm : RegularHolonomic M) (μ ν : ℂ) (h : μ ≠ -1) (e : μ+1 = ν)
    (x : weightSpace M ν) :
    z • ((shift hm μ ν h e).symm x).val = x.val :=
  congrArg Subtype.val ((shift hm μ ν h e).apply_symm_apply x)

lemma nonint (α : Index) (j : ℤ) : α.val + j ≠ -1 := by
  intro e
  have h := congrArg (fun t : ℂ => ⌊t.re⌋) e
  simp [Int.floor_add_intCast,α.property.1] at h
  apply α.property.2
  rw [h] at e
  linear_combination e

def pos (hm : RegularHolonomic M) (p : Frame D M) :
    ∀ n : ℕ, D.U ≃ₗ[ℂ] weightSpace M n
  | 0 => p.u.trans (LinearEquiv.ofEq _ _ (by simp))
  | n+1 => (pos hm p n).trans (shift hm n (↑(n+1 : ℕ)) (by
      intro e
      have := congrArg Complex.re e
      simp at this
      linarith) (by simp))

def neg (hm : RegularHolonomic M) (p : Frame D M) :
    ∀ n : ℕ, D.W ≃ₗ[ℂ] weightSpace M (-(n:ℂ)-1)
  | 0 => p.w.trans (LinearEquiv.ofEq _ _ (by simp))
  | n+1 => (neg hm p n).trans (shift hm (-((n+1 : ℕ):ℂ)-1) (-(n:ℂ)-1) (by
      intro e
      have := congrArg Complex.re e
      simp at this
      linarith) (by push_cast; ring)).symm

lemma recZ {A : ℤ → Type} (x : A 0)
    (s : ∀ j, A j → A (j+1)) (r : ∀ j, A j → A (j-1)) :
    ∃ f : ∀ j, A j, f 0 = x ∧ (∀ j, 0 ≤ j → f (j+1) = s j (f j)) ∧
      ∀ j, j ≤ 0 → f (j-1) = r j (f j) :=
  ⟨fun j => Int.inductionOn' (motive := A) j 0 x (fun j _ => s j) (fun j _ => r j),
    Int.inductionOn'_self, fun _ h => Int.inductionOn'_add_one h,
    fun _ h => Int.inductionOn'_sub_one h⟩

lemma recZ_eval {A : ℤ → Type} {X : Type} (x : A 0)
    (s : ∀ j, A j → A (j+1)) (r : ∀ j, A j → A (j-1))
    (u : ∀ j, A j → X) (Z : X → X)
    (hs : ∀ j y, Z (u j y) = u (j+1) (s j y))
    (hr : ∀ j y, Z (u (j-1) (r j y)) = u j y) :
    ∃ f : ∀ j, A j, f 0 = x ∧ ∀ j, Z (u j (f j)) = u (j+1) (f (j+1)) := by
  obtain ⟨f,hf,a,b⟩ := recZ x s r
  refine ⟨f,hf,fun j => ?_⟩
  by_cases h : 0 ≤ j
  · rw [a j h,hs]
  have t (k : ℤ) (hk : k ≤ 0) : Z (u (k-1) (f (k-1))) = u k (f k) := by rw [b k hk,hr]
  have a := t (j+1) (by omega)
  rw [add_sub_cancel_right] at a
  exact a

lemma orbit_aux (hm : RegularHolonomic M) (X : ModuleCat.{0} ℂ) (μ : ℤ → ℂ)
    (hμ : ∀ j, μ j ≠ -1) (he : ∀ j, μ j + 1 = μ (j+1))
    (e : X ≃ₗ[ℂ] weightSpace M (μ 0)) :
    ∃ v : ∀ j : ℤ, X ≃ₗ[ℂ] weightSpace M (μ j),
      v 0 = e ∧ ∀ j x, z • (v j x).val = (v (j+1) x).val := by
  have hb (j : ℤ) : μ (j-1)+1 = μ j := by rw [he,sub_add_cancel]
  obtain ⟨v,hv,hz⟩ := recZ_eval (A := fun k => X ≃ₗ[ℂ] weightSpace M (μ k)) e
    (fun k f => f.trans (shift hm _ _ (hμ k) (he k)))
    (fun k f => f.trans (shift hm _ _ (hμ (k-1)) (hb k)).symm)
    (fun _ f x => (f x).val) (fun g x => z • g x)
    (fun _ _ => rfl)
    (fun k f => funext fun x => shift_back hm _ _ (hμ (k-1)) (hb k) (f x))
  exact ⟨v,hv,fun j x => congrFun (hz j) x⟩

lemma plusShift (α : Index) (j : ℤ) : α.val + j + 1 = α.val + ((j+1 : ℤ) : ℂ) := by
  rw [Int.cast_add,Int.cast_one,add_assoc]

lemma zeroShift (α : Index) : α.val = α.val + ((0 : ℤ) : ℂ) := by rw [Int.cast_zero,add_zero]

lemma orbit_base (hm : RegularHolonomic M) (X : ModuleCat.{0} ℂ) (μ : ℤ → ℂ)
    (hμ : ∀ j, μ j ≠ -1) (he : ∀ j, μ j + 1 = μ (j+1))
    (a : ℂ) (ha : a = μ 0) (e : X ≃ₗ[ℂ] weightSpace M a) :
    ∃ v : ∀ j : ℤ, X ≃ₗ[ℂ] weightSpace M (μ j),
      (∀ x, (v 0 x).val = (e x).val) ∧ ∀ j x, z • (v j x).val = (v (j+1) x).val := by
  subst a
  obtain ⟨v,hv,hz⟩ := orbit_aux hm X μ hμ he e
  exact ⟨v,by rw [hv]; intro; rfl,hz⟩

lemma orbit (hm : RegularHolonomic M) (p : Frame D M) (α : Index) :
    ∃ v : ∀ j : ℤ, D.V α ≃ₗ[ℂ] weightSpace M (α.val+j),
      (∀ x, (v 0 x).val = (p.v α x).val) ∧
      ∀ j x, z • (v j x).val = (v (j+1) x).val := by
  exact orbit_base hm (D.V α) (fun j => α.val + j) (nonint α)
    (plusShift α) α.val (zeroShift α) (p.v α)

lemma raiseE (x : M) : E • (z • x) = z • (E • x) + z • x := by
  have h := up_comm x
  rw [Int.cast_one,one_smul] at h
  exact h

lemma lowerE {μ : ℂ} (hm : RegularHolonomic M) (h : μ ≠ -1)
    (x y : weightSpace M μ) (e : E • (z • x.val) = z • y.val + z • x.val) :
    E • x.val = y.val := by
  rw [raiseE] at e
  apply (adjacent M hm μ h).injOn _ y.property (add_right_cancel e)
  exact End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T M)) _ x.property

lemma zpos (hm : RegularHolonomic M) (p : Frame D M) (n : ℕ) (x : D.U) :
    z • (pos hm p n x).val = (pos hm p (n+1) x).val := by
  rw [pos]; rfl

lemma zneg (hm : RegularHolonomic M) (p : Frame D M) (n : ℕ) (x : D.W) :
    z • (neg hm p (n+1) x).val = (neg hm p n x).val := by
  rw [neg]
  exact shift_back hm _ _ (by intro e; have := congrArg Complex.re e; simp at this; linarith) (by push_cast; ring) _

lemma dz (x : M) : partialZ • (z • x) = z • (partialZ • x) + x := by
  rw [show z • (partialZ • x) = T M x from up_down x]
  exact down_up x

lemma backD (hm : RegularHolonomic M) {μ : ℂ} (h : μ ≠ -1)
    (x : weightSpace M (μ+1)) (y : weightSpace M μ)
    (e : E • x.val = z • y.val) : partialZ • x.val = y.val := by
  apply (adjacent M hm μ h).injOn _ y.property ((up_down x.val).trans e)
  simpa using shift_gen _ _ (downD M) (-1) down_comm (μ+1) x.val x.property

lemma backD' (hm : RegularHolonomic M) {μ ν : ℂ} (h : μ ≠ -1) (e : μ+1 = ν)
    (x : weightSpace M ν) (y : weightSpace M μ)
    (a : z • (partialZ • x.val) = z • y.val) : partialZ • x.val = y.val := by
  subst ν
  exact backD hm h x y ((up_down x.val).symm.trans a)

lemma z_scalar (a : ℂ) (x : M) : z • (a • x) = a • (z • x) :=
  (upZ M).map_smul a x

lemma orbitD (hm : RegularHolonomic M) (X : ModuleCat.{0} ℂ)
    (μ : ℤ → ℂ) (hn : ∀ j, μ j ≠ -1) (he : ∀ j, μ j + 1 = μ (j+1))
    (a : ℂ) (ha : a = μ 0) (N : End ℂ X)
    (e : X ≃ₗ[ℂ] weightSpace M a)
    (cn : ∀ x, (e (N x)).val = E • (e x).val - a • (e x).val)
    (v : ∀ j, X ≃ₗ[ℂ] weightSpace M (μ j))
    (v0 : ∀ x, (v 0 x).val = (e x).val)
    (zv : ∀ j x, z • (v j x).val = (v (j+1) x).val) (j : ℤ) (x : X) :
    partialZ • (v (j+1) x).val = (v j ((μ j + 1) • x + N x)).val := by
  rw [← zv j x,dz]
  simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,add_smul,one_smul]
  suffices ∀ k : ℤ, E • (v k x).val = μ k • (v k x).val + (v k (N x)).val by
    rw [← mul_smul, ← E,this]; abel
  intro k
  induction k using Int.induction_on with
  | zero => rw [v0,v0,cn,← ha]; abel
  | succ k ih =>
    rw [← zv,raiseE,ih,smul_add,z_scalar,zv,zv]
    simp only [← he,add_smul,one_smul]
    abel
  | pred k ih =>
    have h := lowerE hm (hn (-(k:ℤ)-1)) (v (-(k:ℤ)-1) x)
      (v (-(k:ℤ)-1) (μ (-(k:ℤ)-1) • x + N x))
    simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,smul_add,
      z_scalar,zv] at h
    apply h
    rw [sub_add_cancel,ih]
    have t := he (-(k:ℤ)-1)
    rw [sub_add_cancel] at t
    simp only [← t,add_smul,one_smul]
    abel

lemma pos0 (hm : RegularHolonomic M) (p : Frame D M) (x : D.U) :
    (pos hm p 0 x).val = (p.u x).val := by
  rw [pos,LinearEquiv.trans_apply,LinearEquiv.coe_ofEq_apply]

lemma neg0 (hm : RegularHolonomic M) (p : Frame D M) (x : D.W) :
    (neg hm p 0 x).val = (p.w x).val := by
  rw [neg,LinearEquiv.trans_apply,LinearEquiv.coe_ofEq_apply]

lemma du (hm : RegularHolonomic M) (p : Frame D M) :
    ∀ n x, partialZ • (pos hm p (n+1) x).val =
    (pos hm p n (((n:ℂ)+1) • x + D.b (D.a x))).val := by
  · intro n x
    induction n with
    | zero =>
      rw [← zpos,dz]
      rw [pos0,pos0]
      rw [← p.ca,← p.cb]
      simp [add_comm]
    | succ n ih =>
      rw [← zpos,dz,ih,zpos]
      push_cast
      simp only [add_smul,one_smul,map_add,Submodule.coe_add]
      abel
lemma dw (hm : RegularHolonomic M) (p : Frame D M) :
    ∀ n x, partialZ • (neg hm p n x).val =
    (neg hm p (n+1) ((-(n:ℂ)-1) • x + D.a (D.b x))).val := by
  · intro n x
    apply backD' hm (by
      intro e
      have := congrArg Complex.re e
      simp at this
      linarith) (by push_cast; ring)
    rw [zneg]
    induction n with
    | zero =>
      have h := dz (p.w x).val
      rw [← p.cb,← p.ca] at h
      rw [neg0,neg0]
      simp
      rw [← sub_eq_iff_eq_add.mpr h]; abel
    | succ n ih =>
      have h := dz (neg hm p (n+1) x).val
      rw [zneg] at h
      have he := backD' hm (x := neg hm p n x)
        (y := neg hm p (n+1) ((-(n:ℂ)-1) • x + D.a (D.b x)))
        (by intro e; have := congrArg Complex.re e; simp at this; linarith)
        (by push_cast; ring) (by rw [zneg]; exact ih)
      rw [he] at h
      rw [eq_sub_of_add_eq h.symm]
      push_cast
      simp only [neg_add,sub_smul,add_smul,neg_smul,one_smul,map_add,map_sub,map_neg,
        Submodule.coe_add,Submodule.coe_sub,Submodule.coe_neg]
      abel
theorem extendWeights : Specs.GeoVolumeTwo.RhBlocks.extendWeights := by
  intro D M hm p
  choose v v0 zv using orbit hm p
  refine ⟨⟨pos hm p,neg hm p,v,pos0 hm p,neg0 hm p,v0,
    zpos hm p,zneg hm p,zv,du hm p,dw hm p,?_⟩⟩
  · intro α
    exact orbitD hm (D.V α) (fun j => α.val+j) (nonint α) (plusShift α)
      α.val (zeroShift α) (D.N α) (p.v α) (p.cn α) (v α) (v0 α) (zv α)

section Maps
variable {X Y : ModuleCat.{0} ℂ} {μ : ℂ}
def transport (f : M →ₗ[LineD] L) (e : X ≃ₗ[ℂ] weightSpace M μ)
    (d : Y ≃ₗ[ℂ] weightSpace L μ) : X →ₗ[ℂ] Y :=
  d.symm.toLinearMap.comp (((lin f).restrict (p := weightSpace M μ)
    (q := weightSpace L μ) fun x hx => by
      have h := shift_gen (T M) (T L) (lin f) 0 (fun x => by
        rw [Int.cast_zero,zero_smul,add_zero]
        exact (f.map_smul E x).symm) μ x hx
      rw [Int.cast_zero,add_zero] at h
      exact h).comp e.toLinearMap)

lemma transport_val (f : M →ₗ[LineD] L) (e : X ≃ₗ[ℂ] weightSpace M μ)
    (d : Y ≃ₗ[ℂ] weightSpace L μ) (x : X) :
    (d (transport f e d x)).val = f (e x).val := by
  unfold transport
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

lemma restrictArrow (p : Frame D M) (q : Frame B L) (f : M →ₗ[LineD] L) :
    ∃! g, Matches p q f g := by
  let g : Arrow D B := {
    u := transport f p.u q.u
    w := transport f p.w q.w
    v := fun α => transport f (p.v α) (q.v α)
    ca := by
      intro x
      apply q.w.injective
      apply Subtype.ext
      rw [transport_val,p.ca,map_smul,q.ca,transport_val]
    cb := by
      intro x
      apply q.u.injective
      apply Subtype.ext
      rw [transport_val,p.cb,map_smul,q.cb,transport_val]
    cn := by
      intro α x
      apply (q.v α).injective
      apply Subtype.ext
      rw [transport_val,p.cn,map_sub,map_smul,q.cn,transport_val]
      rw [show f (α.val • (p.v α x).val) = α.val • f (p.v α x).val from
        (lin f).map_smul _ _] }
  have hg : Matches p q f g := ⟨fun x => (transport_val f p.u q.u x).symm,
    fun x => (transport_val f p.w q.w x).symm,
    fun α x => (transport_val f (p.v α) (q.v α) x).symm⟩
  refine ⟨g,hg,?_⟩
  intro k hk
  apply Arrow.ext
  · exact LinearMap.ext fun x => q.u.injective (Subtype.ext ((hk.1 x).symm.trans (hg.1 x)))
  · exact LinearMap.ext fun x => q.w.injective (Subtype.ext ((hk.2.1 x).symm.trans (hg.2.1 x)))
  · exact funext fun α => LinearMap.ext fun x => (q.v α).injective
      (Subtype.ext ((hk.2.2 α x).symm.trans (hg.2.2 α x)))
end Maps

abbrev Grade := Option Index × ℤ

def root : Option Index → ℂ
  | none => 0
  | some α => α.val

def wt (i : Grade) : ℂ := root i.1 + i.2

lemma floor_wt (i : Grade) : ⌊(wt i).re⌋ = i.2 := by
  have h : ⌊(root i.1).re⌋ = 0 := by
    cases i.1 with
    | none => simp [root]
    | some a => exact a.property.1
  simp [wt,Int.floor_add_intCast,h]

lemma wt_inj : Function.Injective wt := by
  rintro ⟨a,j⟩ ⟨b,k⟩ e
  have t := congrArg (fun x : ℂ => ⌊x.re⌋) e
  simp only [floor_wt] at t
  subst k
  have h : root a = root b := add_right_cancel e
  cases a <;> cases b
  · rfl
  · exact False.elim (by rename_i β; exact β.property.2 h.symm)
  · exact False.elim (by rename_i α; exact α.property.2 h)
  · rw [Subtype.ext h]

lemma wt_surj : Function.Surjective wt := by
  intro x
  let k := ⌊x.re⌋
  by_cases h : x - (k:ℂ) = 0
  · exact ⟨(none,k),by change 0 + (k:ℂ) = x; rw [zero_add]; exact (sub_eq_zero.mp h).symm⟩
  have t : ⌊(x - (k:ℂ)).re⌋ = 0 := by simp [k]
  exact ⟨(some ⟨_,t,h⟩,k),sub_add_cancel x _⟩

lemma all_weights (hm : RegularHolonomic M) : ⨆ i, weightSpace M (wt i) = ⊤ := by
  rw [wt_surj.iSup_comp (weightSpace M)]
  apply top_unique
  intro x _
  obtain ⟨U,fin,hx,st⟩ := localFinite M hm x
  exact decompose (T M) U st _ (fun μ y _ hy => le_iSup (weightSpace M) μ hy) hx

lemma assemble (hm : RegularHolonomic M)
    (f : ∀ i, weightSpace M (wt i) →ₗ[ℂ] L) :
    ∃ g : M →ₗ[ℂ] L, ∀ i (x : weightSpace M (wt i)), g x.val = f i x := by
  classical
  let A := fun i => weightSpace M (wt i)
  have h : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((T M).independent_maxGenEigenspace.comp wt_inj) (all_weights hm)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h
  refine ⟨(DirectSum.toModule ℂ Grade L f).comp e.symm.toLinearMap,fun i x => ?_⟩
  have a : e (DirectSum.lof ℂ Grade (fun i => ↥(A i)) i x) = x.val :=
    DirectSum.coeLinearMap_of A i x
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,← a,e.symm_apply_apply,DirectSum.toModule_lof]

variable {p : Frame D M} {q : Frame B L}

lemma wt_pos (n : ℕ) : (n:ℂ) = wt (none,n) := by simp [wt,root]
lemma wt_neg (n : ℕ) : -(n:ℂ)-1 = wt (none,.negSucc n) := by
  simp [wt,root]
  ring

def piece {X Y : ModuleCat.{0} ℂ} {μ ν : ℂ} (h : μ = ν)
    (e : X ≃ₗ[ℂ] weightSpace M μ) (d : Y ≃ₗ[ℂ] weightSpace L μ)
    (a : X →ₗ[ℂ] Y) : weightSpace M ν →ₗ[ℂ] L :=
  (weightSpace L μ).subtype.comp (d.toLinearMap.comp
    (a.comp ((e.trans (LinearEquiv.ofEq _ _ (congrArg (weightSpace M) h))).symm.toLinearMap)))

lemma piece_val {X Y : ModuleCat.{0} ℂ} {μ ν : ℂ} (h : μ = ν)
    (e : X ≃ₗ[ℂ] weightSpace M μ) (d : Y ≃ₗ[ℂ] weightSpace L μ)
    (a : X →ₗ[ℂ] Y) (f : M →ₗ[ℂ] L)
    (k : ∀ x : weightSpace M ν, f x.val = piece h e d a x) (x : X) :
    f (e x).val = (d (a x)).val := by
  subst ν
  rw [k]
  simp [piece]

def pieces (P : Extension p) (Q : Extension q) (g : Arrow D B) :
    ∀ i, weightSpace M (wt i) →ₗ[ℂ] L
  | (none,.ofNat n) => piece (wt_pos n) (P.u n) (Q.u n) g.u
  | (none,.negSucc n) => piece (wt_neg n) (P.w n) (Q.w n) g.w
  | (some α,j) => piece rfl (P.v α j) (Q.v α j) (g.v α)

lemma byGrade (hm : RegularHolonomic M) (P : Extension p) (S : Submodule ℂ M)
    (u : ∀ n x, (P.u n x).val ∈ S)
    (w : ∀ n x, (P.w n x).val ∈ S)
    (v : ∀ α j x, (P.v α j x).val ∈ S) : ∀ x, x ∈ S := by
  have h (X : ModuleCat.{0} ℂ) (μ ν : ℂ) (e : μ = ν)
      (a : X ≃ₗ[ℂ] weightSpace M μ) (k : ∀ x, (a x).val ∈ S) :
      weightSpace M ν ≤ S := by
    subst ν
    intro x hx
    obtain ⟨y,hy⟩ := a.surjective ⟨x,hx⟩
    simpa only [hy] using k y
  suffices ⊤ ≤ S from fun x => this (show x ∈ (⊤ : Submodule ℂ M) from trivial)
  rw [← all_weights hm]
  apply iSup_le
  rintro ⟨_|α,j⟩
  · cases j with
    | ofNat n => exact h _ _ _ (wt_pos n) (P.u n) (u n)
    | negSucc n => exact h _ _ _ (wt_neg n) (P.w n) (w n)
  · exact h _ _ _ rfl (P.v α j) (v α j)

lemma dLinear (f : M →ₗ[ℂ] L) (a : ∀ x, f (z • x) = z • f x)
    (b : ∀ x, f (partialZ • x) = partialZ • f x) (t : LineD) (x : M) :
    f (t • x) = t • f x := by
  let G := ModuleCat.of LineD (M × L)
  let S : Submodule ℂ G := {
    carrier := {y | f y.1 = y.2}
    zero_mem' := map_zero f
    add_mem' := fun {u v} hu hv => (map_add f u.1 v.1).trans (congrArg₂ (· + ·) hu hv)
    smul_mem' := fun c u hu => (map_smul f c u.1).trans (congrArg (c • ·) hu) }
  have st (r : LineD) (h : ∀ y, f (r • y) = r • f y) :
      ∀ y ∈ S, lineAction G r y ∈ S :=
    fun y hy => (h y.1).trans (congrArg (r • ·) (show f y.1 = y.2 from hy))
  exact closed S (st z a) (st partialZ b) t (x,f x) rfl

lemma extendArrow (hm : RegularHolonomic M) (P : Extension p) (Q : Extension q)
    (g : Arrow D B) : ∃ f, Matches p q f g := by
  obtain ⟨f,hf⟩ := assemble hm (pieces P Q g)
  have u (n : ℕ) := piece_val (wt_pos n) (P.u n) (Q.u n) g.u f (hf (none,n))
  have w (n : ℕ) := piece_val (wt_neg n) (P.w n) (Q.w n) g.w f (hf (none,.negSucc n))
  have v (α : Index) (j : ℤ) := piece_val rfl (P.v α j) (Q.v α j) (g.v α) f (hf (some α,j))
  have u0 (x : D.U) : f (p.u x).val = (q.u (g.u x)).val := by
    rw [← P.u0,u,Q.u0]
  have w0 (x : D.W) : f (p.w x).val = (q.w (g.w x)).val := by
    rw [← P.w0,w,Q.w0]
  have comm (r : LineD)
      (a : ∀ n x, f (r • (P.u n x).val) = r • f (P.u n x).val)
      (b : ∀ n x, f (r • (P.w n x).val) = r • f (P.w n x).val)
      (c : ∀ α j x, f (r • (P.v α j x).val) = r • f (P.v α j x).val) :
      ∀ x, f (r • x) = r • f x :=
    byGrade hm P ((f.comp (lineAction M r)).eqLocus ((lineAction L r).comp f)) a b c
  have az : ∀ x, f (z • x) = z • f x := by
    apply comm
    · intro n x; rw [P.zu,u,u,Q.zu]
    · rintro (_|n) x
      · rw [P.w0,← p.cb,u0,g.cb,q.cb,w0]
      · rw [P.zw,w,w,Q.zw]
    · intro α j x; rw [P.zv,v,v,Q.zv]
  have ad : ∀ x, f (partialZ • x) = partialZ • f x := by
    apply comm
    · rintro (_|n) x
      · rw [P.u0,← p.ca,w0,g.ca,q.ca,u0]
      · rw [P.du,u,u,Q.du,map_add,map_smul,g.cb,g.ca]
    · intro n x; rw [P.dw,w,w,Q.dw,map_add,map_smul,g.ca,g.cb]
    · intro α j x
      obtain ⟨k,rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1,by omega⟩
      rw [P.dv,v,v,Q.dv,map_add,map_smul,g.cn]
  let F : M →ₗ[LineD] L := { f.toAddMonoidHom with map_smul' := dLinear f az ad }
  refine ⟨F,u0,w0,?_⟩
  intro α x
  have h := v α 0 x
  rw [P.v0,Q.v0] at h
  exact h

lemma agreeBelow (hl : RegularHolonomic L) (f k : M →ₗ[LineD] L)
    {μ : ℂ} (h : μ ≠ -1) (x : weightSpace M μ)
    (e : f (z • x.val) = k (z • x.val)) : f x.val = k x.val := by
  have mem (r : M →ₗ[LineD] L) : r x.val ∈ weightSpace L μ := by
    have a := shift_gen (T M) (T L) (lin r) 0 (fun y => by
      rw [Int.cast_zero,zero_smul,add_zero]
      exact (r.map_smul E y).symm) μ x.val x.property
    rw [Int.cast_zero,add_zero] at a
    exact a
  rw [map_smul,map_smul] at e
  exact (adjacent L hl μ h).injOn (mem f) (mem k) e

lemma uniqueArrow (hm : RegularHolonomic M) (hl : RegularHolonomic L)
    (P : Extension p) (g : Arrow D B) (f k : M →ₗ[LineD] L)
    (hf : Matches p q f g) (hk : Matches p q k g) : f = k := by
  apply LinearMap.ext
  apply byGrade hm P ((lin f).eqLocus (lin k))
  · intro n x
    change f (P.u n x).val = k (P.u n x).val
    induction n with
    | zero => rw [P.u0,hf.1,hk.1]
    | succ n ih => rw [← P.zu,map_smul,map_smul,ih]
  · intro n x
    change f (P.w n x).val = k (P.w n x).val
    induction n with
    | zero => rw [P.w0,hf.2.1,hk.2.1]
    | succ n ih =>
      apply agreeBelow hl f k _ (P.w (n+1) x)
      · rw [P.zw,ih]
      · intro e; have := congrArg Complex.re e; simp at this; linarith
  · intro α j x
    change f (P.v α j x).val = k (P.v α j x).val
    induction j using Int.induction_on with
    | zero => rw [P.v0,hf.2.2,hk.2.2]
    | succ n ih => rw [← P.zv,map_smul,map_smul,ih]
    | pred n ih =>
      apply agreeBelow hl f k (nonint α _)
      rw [P.zv,sub_add_cancel,ih]

theorem morphisms : Specs.GeoVolumeTwo.RhBlocks.morphisms := by
  intro D B M L hm hl p q
  obtain ⟨P⟩ := extendWeights D M hm p
  obtain ⟨Q⟩ := extendWeights B L hl q
  refine ⟨restrictArrow p q,fun g => ?_⟩
  obtain ⟨f,hf⟩ := extendArrow hm P Q g
  exact ⟨f,hf,fun k hk => uniqueArrow hm hl P g k f hk hf⟩

namespace Model
open GeoVolumeTwo.Differential DirectSum
open scoped Classical
variable (D : Diagram)

def space : Grade → ModuleCat.{0} ℂ
  | (none,.ofNat _) => D.U
  | (none,.negSucc _) => D.W
  | (some α,_) => D.V α

abbrev family (i : Grade) := ↥(space D i)
abbrev Total := ⨁ i, family D i
abbrev inc := lof ℂ Grade (family D)
abbrev u (n : ℕ) : D.U →ₗ[ℂ] Total D := inc D (none,.ofNat n)
abbrev w (n : ℕ) : D.W →ₗ[ℂ] Total D := inc D (none,.negSucc n)
abbrev v (α : Index) (j : ℤ) : D.V α →ₗ[ℂ] Total D := inc D (some α,j)

def up : ∀ i, family D i →ₗ[ℂ] Total D
  | (none,.ofNat n) => u D (n+1)
  | (none,.negSucc 0) => (u D 0).comp D.b
  | (none,.negSucc (n+1)) => w D n
  | (some α,j) => v D α (j+1)

def down : ∀ i, family D i →ₗ[ℂ] Total D
  | (none,.ofNat 0) => (w D 0).comp D.a
  | (none,.ofNat (n+1)) => (u D n).comp (((n:ℂ)+1) • LinearMap.id + D.b.comp D.a)
  | (none,.negSucc n) => (w D (n+1)).comp ((-(n:ℂ)-1) • LinearMap.id + D.a.comp D.b)
  | (some α,j) => (v D α (j-1)).comp ((α.val+j) • LinearMap.id + D.N α)

def Zop : End ℂ (Total D) := toModule ℂ Grade _ (up D)
def Dop : End ℂ (Total D) := toModule ℂ Grade _ (down D)

lemma zu (n : ℕ) (x : D.U) : Zop D (u D n x) = u D (n+1) x :=
  toModule_lof ℂ (φ := up D) (none,.ofNat n) x
lemma zw (n : ℕ) (x : D.W) : Zop D (w D (n+1) x) = w D n x :=
  toModule_lof ℂ (φ := up D) (none,.negSucc (n+1)) x
lemma zb (x : D.W) : Zop D (w D 0 x) = u D 0 (D.b x) :=
  toModule_lof ℂ (φ := up D) (none,.negSucc 0) x
lemma zv (α : Index) (j : ℤ) (x : D.V α) : Zop D (v D α j x) = v D α (j+1) x :=
  toModule_lof ℂ (φ := up D) (some α,j) x
lemma da (x : D.U) : Dop D (u D 0 x) = w D 0 (D.a x) :=
  toModule_lof ℂ (φ := down D) (none,.ofNat 0) x
lemma du (n : ℕ) (x : D.U) :
    Dop D (u D (n+1) x) = u D n (((n:ℂ)+1) • x + D.b (D.a x)) :=
  toModule_lof ℂ (φ := down D) (none,.ofNat (n+1)) x
lemma dw (n : ℕ) (x : D.W) :
    Dop D (w D n x) = w D (n+1) ((-(n:ℂ)-1) • x + D.a (D.b x)) :=
  toModule_lof ℂ (φ := down D) (none,.negSucc n) x
lemma dv (α : Index) (j : ℤ) (x : D.V α) :
    Dop D (v D α j x) = v D α (j-1) ((α.val+j) • x + D.N α x) :=
  toModule_lof ℂ (φ := down D) (some α,j) x

lemma weyl : Dop D * Zop D - Zop D * Dop D = 1 := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change Dop D (Zop D (inc D i x)) - Zop D (Dop D (inc D i x)) = inc D i x
  rcases i with ⟨(_|α),j⟩
  · cases j with
    | ofNat n =>
      change Dop D (Zop D (u D n x)) - Zop D (Dop D (u D n x)) = u D n x
      rw [zu,du]
      cases n with
      | zero => rw [da,zb]; simp
      | succ n =>
        rw [du,zu]
        push_cast
        simp only [add_smul,one_smul,map_add]
        abel
    | negSucc n =>
      change Dop D (Zop D (w D n x)) - Zop D (Dop D (w D n x)) = w D n x
      rw [dw,zw]
      cases n with
      | zero => rw [zb,da]; simp
      | succ n =>
        rw [zw,dw]
        push_cast
        simp only [neg_add,sub_smul,add_smul,neg_smul,one_smul,map_add,map_neg,map_sub]
        abel
  · change Dop D (Zop D (v D α j x)) - Zop D (Dop D (v D α j x)) = v D α j x
    rw [zv,dv,dv,zv,add_sub_cancel_right,sub_add_cancel]
    push_cast
    simp only [add_smul,one_smul,map_add]
    abel

def wordAction : Words 1 →ₐ[ℂ] End ℂ (Total D) :=
  FreeAlgebra.lift ℂ (Sum.elim (fun _ => Zop D) (fun _ => Dop D))

lemma relations {a b : Words 1} (h : WeylRel 1 a b) : wordAction D a = wordAction D b := by
  cases h with
  | xx i j => rw [Subsingleton.elim i j]
  | dd i j => rw [Subsingleton.elim i j]
  | dx i j =>
    rw [ite_eq_left (Subsingleton.elim i j),map_sub,map_mul,map_mul,map_one]
    simp only [Dgen,Xgen,wordAction,FreeAlgebra.lift_ι_apply,Sum.elim_inr,Sum.elim_inl]
    exact weyl D

def action : LineD →ₐ[ℂ] End ℂ (Total D) :=
  RingQuot.liftAlgHom ℂ ⟨wordAction D,fun _ _ => relations D⟩

lemma action_z : action D z = Zop D := by
  rw [action,z,coord,letter,RingQuot.liftAlgHom_mkAlgHom_apply,wordAction,
    FreeAlgebra.lift_ι_apply]
  rfl

lemma action_d : action D partialZ = Dop D := by
  rw [action,partialZ,GeoVolumeTwo.Differential.deriv,letter,RingQuot.liftAlgHom_mkAlgHom_apply,wordAction,
    FreeAlgebra.lift_ι_apply]
  rfl

def model : ModD :=
  letI := Module.compHom (Total D) (action D).toRingHom
  ModuleCat.of LineD (Total D)

def identify : Total D ≃ₗ[ℂ] model D where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change a • x = action D (algebraMap ℂ LineD a) x
    rw [AlgHom.commutes]
    rfl

lemma identify_action (r : LineD) (x : Total D) :
    r • identify D x = identify D (action D r x) := rfl

lemma identify_E (x : Total D) :
    E • identify D x = identify D (Zop D (Dop D x)) := by
  rw [identify_action,E,map_mul,action_z,action_d,End.mul_apply]


def embed (i : Grade) : family D i →ₗ[ℂ] model D :=
  (identify D).toLinearMap.comp (inc D i)

lemma weight_of_nil {X : ModuleCat.{0} ℂ} (f : X →ₗ[ℂ] M)
    (μ : ℂ) (N : End ℂ X) (h : IsNilpotent N)
    (e : ∀ x, E • f x = f (μ • x + N x)) (x : X) : f x ∈ weightSpace M μ := by
  have a (n : ℕ) : ((T M - μ • 1)^n) (f x) = f ((N^n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,ih]
      change E • f _ - μ • f _ = _
      rw [e,map_add,map_smul,add_sub_cancel_left]
  obtain ⟨n,hn⟩ := h
  exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨n,by rw [a,hn,LinearMap.zero_apply,map_zero]⟩

lemma atWeight (i : Grade) (x : family D i) : embed D i x ∈ weightSpace (model D) (wt i) := by
  rcases i with ⟨(_|α),j⟩
  · cases j with
    | ofNat n =>
      apply weight_of_nil (X := D.U) _ _ _ D.ba
      intro y
      change E • identify D (u D n y) =
        identify D (u D n (wt (none,n) • y + D.b (D.a y)))
      rw [identify_E,← wt_pos]
      cases n with
      | zero => rw [da,zb]; simp
      | succ n => rw [du,zu]; simp
    | negSucc n =>
      apply weight_of_nil (X := D.W) _ _ _ D.ab
      intro y
      change E • identify D (w D n y) =
        identify D (w D n (wt (none,.negSucc n) • y + D.a (D.b y)))
      rw [identify_E,← wt_neg,dw,zw]
  · apply weight_of_nil (X := D.V α) _ _ _ (D.nil α)
    intro y
    change E • identify D (v D α j y) =
      identify D (v D α j ((α.val+j) • y + D.N α y))
    rw [identify_E,dv,zv,sub_add_cancel]

lemma span_all (S : Submodule ℂ (model D))
    (h : ∀ i x, embed D i x ∈ S) : ∀ x, x ∈ S := by
  intro x
  obtain ⟨y,rfl⟩ := (identify D).surjective x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | of i y => exact h i y
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

lemma ontoWeight (i : Grade) : weightSpace (model D) (wt i) ≤ LinearMap.range (embed D i) := by
  let R := LinearMap.range (embed D i)
  let B := others (model D) (wt i)
  have s : ∀ x, x ∈ R ⊔ B := by
    apply span_all
    intro k y
    by_cases h : k = i
    · subst k
      exact Submodule.mem_sup_left ⟨y,rfl⟩
    · exact Submodule.mem_sup_right ((le_iSup₂_of_le (wt k)
        (show wt k ≠ wt i from fun e => h (wt_inj e)) le_rfl :
          weightSpace (model D) (wt k) ≤ B) (atWeight D k y))
  intro x hx
  obtain ⟨y,⟨u,rfl⟩,t,ht,rfl⟩ := Submodule.mem_sup.mp (s x)
  have w : t ∈ weightSpace (model D) (wt i) := by
    simpa using (weightSpace (model D) (wt i)).sub_mem hx (atWeight D i u)
  have d : Disjoint (weightSpace (model D) (wt i)) B := by
    apply Disjoint.mono_left (show weightSpace (model D) (wt i) ≤
      ⨆ μ ∈ ({wt i} : Set ℂ), weightSpace (model D) μ from le_iSup₂_of_le _ rfl le_rfl)
    exact (T (model D)).independent_maxGenEigenspace.disjoint_biSup_biSup
      (show Disjoint ({wt i} : Set ℂ) {t | t ≠ wt i} from Set.disjoint_left.mpr fun _ a b => b a)
  rw [Submodule.disjoint_def.mp d t w ht,add_zero]
  exact ⟨u,rfl⟩

def atGrade (i : Grade) (μ : ℂ) (h : wt i = μ) :
    family D i ≃ₗ[ℂ] weightSpace (model D) μ :=
  LinearEquiv.ofBijective ((embed D i).codRestrict _ (fun x => by rw [← h]; exact atWeight D i x))
    (by
      constructor
      · intro x y e
        have a : inc D i x = inc D i y := (identify D).injective (congrArg Subtype.val e)
        exact (lof_apply ℂ i x).symm.trans
          ((congrArg (fun t : Total D => t i) a).trans (lof_apply ℂ i y))
      · intro x
        have a : weightSpace (model D) μ ≤ LinearMap.range (embed D i) := by
          rw [← h]
          exact ontoWeight D i
        obtain ⟨y,hy⟩ := a x.property
        exact ⟨y,Subtype.ext hy⟩)

def frame : Frame D (model D) where
  u := atGrade D (none,.ofNat 0) 0 (by simp [wt,root])
  w := atGrade D (none,.negSucc 0) (-1) (by simp [wt,root])
  v α := atGrade D (some α,0) α.val (by simp [wt,root])
  ca x := by
    change identify D (w D 0 (D.a x)) = partialZ • identify D (u D 0 x)
    rw [identify_action,action_d,da]
  cb x := by
    change identify D (u D 0 (D.b x)) = z • identify D (w D 0 x)
    rw [identify_action,action_z,zb]
  cn α x := by
    change identify D (v D α 0 (D.N α x)) =
      E • identify D (v D α 0 x) - α.val • identify D (v D α 0 x)
    rw [identify_E,dv,zv,sub_add_cancel,Int.cast_zero,add_zero,map_add,map_smul,
      map_add,map_smul,add_sub_cancel_left]

lemma scalar_nil_surj {X : ModuleCat.{0} ℂ} (fin : FiniteDimensional ℂ X)
    (N : End ℂ X) (h : IsNilpotent N) (a : ℂ) (ha : a ≠ 0) (x : X) :
    ∃ y, a • y + N y = x := by
  let f : End ℂ X := a • LinearMap.id + N
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    have e : N y = (-a) • y := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hy
    have p (n : ℕ) : (N^n) y = (-a)^n • y := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',End.mul_apply,ih,map_smul,e,smul_smul,pow_succ]
    obtain ⟨n,hn⟩ := h
    have g := p n
    rw [hn,LinearMap.zero_apply] at g
    exact (smul_eq_zero.mp g.symm).resolve_left (pow_ne_zero n (neg_ne_zero.mpr ha))
  exact LinearMap.surjective_of_injective inj x

attribute [local instance] RhAffine.tower

def baseGrades : Set Grade :=
  {(none,.ofNat 0),(none,.negSucc 0)} ∪
    (fun α => (some α,(0 : ℤ))) '' {α | Nontrivial (D.V α)}

lemma base_finite : (baseGrades D).Finite :=
  (Set.finite_singleton _ |>.insert _).union (D.support.image _)

def generators : Submodule ℂ (model D) :=
  ⨆ i : baseGrades D, LinearMap.range (embed D i.val)

lemma generators_fg : (generators D).FG := by
  have : Finite (baseGrades D) := (base_finite D).to_subtype
  apply Submodule.fg_iSup
  intro i
  have fin : FiniteDimensional ℂ (family D i.val) := by
    rcases i with ⟨⟨(_|α),j⟩,_⟩
    · cases j
      · exact D.finU
      · exact D.finW
    · exact D.finV α
  exact Module.Finite.iff_fg.mp (Module.Finite.range (embed D i.val))

lemma generate (S : Submodule LineD (model D))
    (hS : generators D ≤ S.restrictScalars ℂ) : S = ⊤ := by
  have b (i : Grade) (hi : i ∈ baseGrades D) (x : family D i) : embed D i x ∈ S :=
    hS ((le_iSup (fun k : baseGrades D => LinearMap.range (embed D k.val)) ⟨i,hi⟩)
      (show embed D i x ∈ LinearMap.range (embed D i) from ⟨x,rfl⟩))
  have up' (y : Total D) (hy : identify D y ∈ S) : identify D (Zop D y) ∈ S := by
    rw [← action_z,← identify_action]
    exact S.smul_mem z hy
  have down' (y : Total D) (hy : identify D y ∈ S) : identify D (Dop D y) ∈ S := by
    rw [← action_d,← identify_action]
    exact S.smul_mem partialZ hy
  apply top_unique
  intro x _
  refine span_all D (S.restrictScalars ℂ) ?_ x
  rintro ⟨(_|α),j⟩
  · cases j with
    | ofNat n =>
      change ∀ x : D.U, identify D (u D n x) ∈ S
      induction n with
      | zero => exact b (none,.ofNat 0) (Or.inl (Or.inl rfl))
      | succ n ih => intro x; rw [← zu]; exact up' _ (ih x)
    | negSucc n =>
      change ∀ x : D.W, identify D (w D n x) ∈ S
      induction n with
      | zero => exact b (none,.negSucc 0) (Or.inl (Or.inr rfl))
      | succ n ih =>
        intro x
        obtain ⟨y,rfl⟩ := scalar_nil_surj (X := D.W) D.finW _ D.ab (-(n:ℂ)-1)
          (by intro e; have := congrArg Complex.re e; simp at this; linarith) x
        rw [LinearMap.comp_apply,← dw]
        exact down' _ (ih y)
  · change ∀ x : D.V α, identify D (v D α j x) ∈ S
    induction j using Int.induction_on with
    | zero =>
      cases subsingleton_or_nontrivial (D.V α) with
      | inl h => intro x; rw [Subsingleton.elim x 0,map_zero,map_zero]; exact S.zero_mem
      | inr h => exact b (some α,0) (Or.inr ⟨α,h,rfl⟩)
    | succ n ih => intro x; rw [← zv]; exact up' _ (ih x)
    | pred n ih =>
      intro x
      have ne : α.val + (Int.cast (-(n:ℤ)) : ℂ) ≠ 0 := by
        intro e
        apply nonint α (-(n:ℤ)-1)
        rw [Int.cast_sub,Int.cast_one,← add_sub_assoc,e,zero_sub]
      obtain ⟨y,rfl⟩ := scalar_nil_surj (X := D.V α) (D.finV α) _ (D.nil α) _ ne x
      rw [← dv]
      exact down' _ (ih y)

theorem finite : Module.Finite LineD (model D) := by
  apply Module.Finite.of_fg_top
  have h := generate D (Submodule.span LineD (generators D : Set (model D)))
    (fun _ hx => Submodule.subset_span hx)
  rw [← h]
  exact (generators_fg D).span


lemma eulerFinite : EulerFinite (model D) := by
  apply span_all D (lf (model D))
  intro i x
  have fin : FiniteDimensional ℂ (family D i) := by
    rcases i with ⟨(_|α),j⟩
    · cases j
      · exact D.finU
      · exact D.finW
    · exact D.finV α
  have fw := (atGrade D i _ rfl).finiteDimensional
  exact ⟨weightSpace (model D) (wt i),fw,atWeight D i x,fun _ h =>
    End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T (model D))) _ h⟩

end Model

namespace Order
open GeoVolumeTwo.Differential
attribute [local instance] RhAffine.tower

abbrev step (t : ℤ) := weylStep 1 .order t
abbrev cost (l : List (Letter 1)) := (l.map (degree .order)).sum
abbrev op (l : List (Letter 1)) := (l.map letter).prod

lemma nonneg (l : List (Letter 1)) : 0 ≤ cost l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [cost,List.map_cons,List.sum_cons]
    apply add_nonneg _ ih
    cases a <;> simp [degree]

lemma times {s t : ℤ} {a b : LineD} (ha : a ∈ step s) (hb : b ∈ step t) :
    a*b ∈ step (s+t) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem _ k =>
      obtain ⟨r,hr,rfl⟩ := k
      exact Submodule.subset_span ⟨l++r,by simpa using add_le_add hl hr,by simp⟩

variable {n : ℕ} (v : Fin n → M)

def F (t : ℤ) : Submodule ℂ M where
  carrier := {x | ∃ a : Fin n → LineD, (∀ i, a i ∈ step t) ∧ x = ∑ i, a i • v i}
  zero_mem' := ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨fun i => a i+b i,fun i => Submodule.add_mem _ (ha i) (hb i),
      by simp [add_smul,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨a,ha,rfl⟩
    exact ⟨fun i => c • a i,fun i => Submodule.smul_mem _ _ (ha i),
      by simp [Finset.smul_sum,smul_assoc]⟩

lemma monoF : Monotone (F v) := by
  rintro s t h _ ⟨a,ha,rfl⟩
  exact ⟨a,fun i => (Submodule.span_mono (fun p hp => by
    obtain ⟨l,hl,rfl⟩ := hp
    exact ⟨l,hl.trans h,rfl⟩) : step s ≤ step t) (ha i),rfl⟩

lemma compatible (s t : ℤ) (a : LineD) (ha : a ∈ step s) (x : M) (hx : x ∈ F v t) :
    a • x ∈ F v (s+t) := by
  obtain ⟨b,hb,rfl⟩ := hx
  exact ⟨fun i => a*b i,fun i => times ha (hb i),by simp [Finset.smul_sum,mul_smul]⟩

lemma generator (i : Fin n) : v i ∈ F v 0 := by
  have one : (1 : LineD) ∈ step 0 := Submodule.subset_span ⟨[],le_rfl,rfl⟩
  refine ⟨fun k => if k=i then 1 else 0,fun k => ?_,?_⟩
  · dsimp only; split
    · exact one
    · exact Submodule.zero_mem _
  · simp [ite_smul]

lemma negative : F v (-1) = ⊥ := by
  have neg : step (-1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact False.elim ((show ¬ (0:ℤ) ≤ -1 by decide) ((nonneg l).trans hl))
  apply bot_unique
  rintro _ ⟨a,ha,rfl⟩
  have h (i : Fin n) : a i = 0 := neg (ha i)
  simp [h]

lemma letter_mem (a : Letter 1) : letter a ∈ step (degree .order a) :=
  Submodule.subset_span ⟨[a],by simp,by simp⟩

lemma wordEuler (l : List (Letter 1)) (x : M) (hx : x ∈ F v 0) (he : T M x ∈ F v 0) :
    T M (op l • x) ∈ F v (cost l) := by
  induction l with
  | nil => simpa [op,cost] using he
  | cons a l ih =>
    have h := compatible v _ _ _ (letter_mem a) _ ih
    have m : op l • x ∈ F v (cost l) := by
      simpa using compatible v (cost l) 0 (op l)
        (Submodule.subset_span ⟨l,le_rfl,rfl⟩) x hx
    have k := compatible v _ _ _ (letter_mem a) _ m
    rw [op,List.map_cons,List.prod_cons,mul_smul,cost,List.map_cons,List.sum_cons]
    cases a with
    | inl i =>
      rw [Subsingleton.elim i 0] at *
      rw [show T M (letter (.inl (0 : Fin 1)) • (l.map letter).prod • x) =
        _ from up_comm ((l.map letter).prod • x)]
      exact Submodule.add_mem _ h (Submodule.smul_mem _ _ k)
    | inr i =>
      rw [Subsingleton.elim i 0] at *
      rw [show T M (letter (.inr (0 : Fin 1)) • (l.map letter).prod • x) =
        _ from down_comm ((l.map letter).prod • x)]
      exact Submodule.add_mem _ h (Submodule.smul_mem _ _ k)

lemma stable (h : ∀ i, T M (v i) ∈ F v 0) (t : ℤ) (x : M) (hx : x ∈ F v t) :
    T M x ∈ F v t := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  generalize hq : a i = q
  have hq' : q ∈ step t := hq ▸ ha i
  clear hq
  induction hq' using Submodule.span_induction with
  | mem _ hl =>
    obtain ⟨l,hl,rfl⟩ := hl
    exact monoF v hl (wordEuler v l _ (generator v i) (h i))
  | zero => simp
  | add _ _ _ _ u w => rw [add_smul,map_add]; exact Submodule.add_mem _ u w
  | smul c _ _ u => rw [smul_assoc,map_smul]; exact Submodule.smul_mem _ _ u

lemma symbol (h : ∀ i, T M (v i) ∈ F v 0) :
    Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X ∈ symbolIdeal M (F v) := by
  refine Ideal.subset_span ⟨Polynomial.X,1,by simp,?_⟩
  intro k m hm
  simp only [Polynomial.eval₂_X,pow_one,Nat.cast_one,add_sub_cancel_right]
  exact stable v h k m hm

lemma good (gen : ∀ S : Submodule LineD M, (∀ i, v i ∈ S) → S = ⊤) :
    WeylGood 1 .order M (F v) := by
  refine ⟨monoF v,?_,⟨-1,negative v⟩,compatible v,n,fun _ => 0,v,generator v,?_⟩
  · let P : Submodule ℂ M := ⨆ t, F v t
    have mem (x : M) : x ∈ P ↔ ∃ t, x ∈ F v t :=
      Submodule.mem_iSup_of_directed _ (monoF v).directed_le
    have letterClosed (a : Letter 1) (x : M) (hx : x ∈ P) : letter a • x ∈ P := by
      obtain ⟨t,ht⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨_,compatible v _ _ _ (letter_mem a) _ ht⟩
    let S : Submodule LineD M := {
      carrier := P
      zero_mem' := P.zero_mem
      add_mem' := P.add_mem
      smul_mem' := closed P (letterClosed (.inl 0)) (letterClosed (.inr 0)) }
    have t := gen S fun i => (mem _).mpr ⟨0,generator v i⟩
    intro x
    exact (mem _).mp (show x ∈ S from t.symm ▸ Submodule.mem_top)
  · rintro t _ ⟨a,ha,rfl⟩
    exact ⟨a,by simpa using ha,by simp⟩

open Polynomial
set_option maxHeartbeats 400000 in
lemma dim_le (I : Ideal (ℂ[X][X])) (h : C (X : ℂ[X]) * X ∈ I) :
    ringKrullDim (ℂ[X][X] ⧸ I) ≤ 1 := by
  have a := ringKrullDim_succ_le_of_surjective (R := ℂ[X][X]) (S := ℂ[X][X] ⧸ I) (Ideal.Quotient.mk I)
    (Ideal.Quotient.mk_surjective (I := I)) (r := C (X : ℂ[X]) * X)
    (mem_nonZeroDivisors_of_ne_zero (by simp)) (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [ringKrullDim_of_isNoetherianRing,ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field,zero_add] at a
  exact (WithBot.add_le_add_iff_right' (α := ℕ) (c := 1) (by simp) (by decide)).mp a

open RhAffine.Order (ev lower)
set_option maxHeartbeats 300000


lemma word_lower (l : List (Letter 1)) (k : ℕ) (h : cost l ≤ k) :
    lower (k+1) (op l) := by
  induction l generalizing k with
  | nil =>
    apply RhAffine.Order.mono (n := 1) _ (by omega)
    simpa [op] using RhAffine.Order.term 1 0
  | cons a l ih =>
    change degree .order a + cost l ≤ k at h
    rw [op,List.map_cons,List.prod_cons]
    cases a with
    | inl i =>
      rw [Subsingleton.elim i 0]
      change lower _ (z * op l)
      rw [← show ev X = z from aeval_X z]
      exact RhAffine.Order.left _ (ih _ (by change 0 + cost l ≤ k at h; omega))
    | inr i =>
      rw [Subsingleton.elim i 0]
      change 1 + cost l ≤ k at h
      cases k with
      | zero => have := nonneg l; omega
      | succ k => exact RhAffine.Order.raise (ih k (by omega))

lemma step_lower (k : ℕ) {a : LineD} (h : a ∈ step k) : lower (k+1) a := by
  induction h using Submodule.span_induction with
  | zero => exact RhAffine.Order.zero _
  | mem _ h => obtain ⟨l,hl,rfl⟩ := h; exact word_lower l k hl
  | add _ _ _ _ h k => exact RhAffine.Order.plus h k
  | smul c _ _ h => simpa [Algebra.smul_def] using RhAffine.Order.left (C c) h

lemma ev_closed (p : ℂ[X]) {t : ℤ} {x : M} (h : x ∈ F v t) : ev p • x ∈ F v t := by
  induction p using Polynomial.induction_on generalizing x with
  | C c => rw [aeval_C]; exact (F v t).smul_mem c h
  | add p q i j => rw [map_add,add_smul]; exact Submodule.add_mem _ (i h) (j h)
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,mul_smul]
    apply ih
    simpa using compatible v 0 t z (letter_mem (.inl 0)) x h

lemma d_closed (k : ℕ) {x : M} (h : x ∈ F v 0) : partialZ^k • x ∈ F v k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_smul]
    simpa [add_comm] using compatible v 1 k partialZ (letter_mem (.inr 0)) _ ih

lemma lower_closed (k : ℕ) {a : LineD} (ha : lower k a) {x : M} (h : x ∈ F v 0) :
    a • x ∈ F v ((k:ℤ)-1) := by
  induction k generalizing a with
  | zero => change a = 0 at ha; simp [ha]
  | succ k ih =>
    obtain ⟨p,y,hy,rfl⟩ := ha
    rw [Nat.cast_succ,add_sub_cancel_right,add_smul,mul_smul]
    exact Submodule.add_mem _ (ev_closed v p (d_closed v k h)) (monoF v (by omega) (ih hy))


def Drops (p : ℂ[X]) (r : ℕ) : Prop :=
  ∀ t : ℤ, ∀ x ∈ F v t, (ev p * partialZ^r) • x ∈ F v (t + r - 1)

lemma bounded (gen : ∀ S : Submodule LineD M, (∀ i, v i ∈ S) → S = ⊤)
    (st : ∀ i, T M (v i) ∈ F v 0)
    {p : ℂ[X]} {r : ℕ} (hp : Drops v p r) (hne : p.coeff 0 ≠ 0) :
    F v r = ⊤ := by
  have d (x : M) (hx : x ∈ F v 0) : partialZ^(r+1) • x ∈ F v r := by
    have a := hp 1 _ (show partialZ • x ∈ F v 1 by simpa using d_closed v 1 hx)
    rw [mul_smul,← mul_smul (partialZ^r),← pow_succ,show (1:ℤ)+r-1 = r by omega] at a
    have b := ev_closed v p.divX (stable v st _ _ (d_closed v r hx))
    apply (F v r).smul_mem_iff hne |>.mp
    rw [← divX_mul_X_add p,map_add,add_smul,map_mul,aeval_X,aeval_C] at a
    have c := (F v r).sub_mem a b
    change _ - ev p.divX • E • partialZ^r • x ∈ F v r at c
    rw [E,pow_succ',mul_smul,mul_smul,mul_smul,add_sub_cancel_left] at c
    rw [pow_succ',mul_smul]
    exact c
  have le : F v (↑r+1) ≤ F v r := by
    rintro _ ⟨a,ha,rfl⟩
    apply Submodule.sum_mem
    intro i _
    obtain ⟨q,y,hy,h⟩ := step_lower (r+1) (a := a i) (by simpa using ha i)
    rw [h,add_smul,mul_smul]
    apply Submodule.add_mem _ (ev_closed v q (d _ (generator v i)))
    simpa using lower_closed v (r+1) hy (generator v i)
  let S : Submodule LineD M := {
    carrier := F v r
    zero_mem' := (F v r).zero_mem
    add_mem' := (F v r).add_mem
    smul_mem' := closed (F v r)
      (fun x hx => by change z • x ∈ _; simpa using compatible v 0 r z (letter_mem (.inl 0)) x hx)
      (fun x hx => le (by change partialZ • x ∈ _; simpa [add_comm] using compatible v 1 r partialZ (letter_mem (.inr 0)) x hx)) }
  have t := gen S fun i => monoF v (show (0:ℤ) ≤ r by omega) (generator v i)
  exact top_unique fun x _ => show x ∈ S from t.symm ▸ Submodule.mem_top

lemma comm_ev (p : ℂ[X]) : partialZ * ev p = ev p * partialZ + ev (derivative p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [derivative_C,map_zero,add_zero,aeval_C,Algebra.commutes]
  | add p q hp hq => rw [derivative_add,map_add,map_add,mul_add,hp,hq,add_mul,add_add_add_comm]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul _ (C c * X^n),map_mul _ (derivative _),aeval_X,← mul_assoc,ih,
      add_mul,mul_assoc _ partialZ,RhAffine.dz]
    noncomm_ring

lemma faithful_poly [Nontrivial M] (p : ℂ[X]) (h : ∀ x : M, ev p • x = 0) : p = 0 := by
  induction p using (measure (fun p : ℂ[X] => p.natDegree)).wf.induction with
  | h p ih =>
    have hd : derivative p = 0 := by
      by_contra hn
      apply hn
      apply ih _ (natDegree_derivative_lt (derivative_ne_zero.mp hn))
      intro x
      have a := congrArg (fun r : LineD => r • x) (comm_ev p)
      rw [mul_smul,h,smul_zero,add_smul,mul_smul,h,zero_add] at a
      exact a.symm
    rw [eq_C_of_derivative_eq_zero hd] at h ⊢
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    have a : p.coeff 0 • x = 0 := by rw [aeval_C] at h; exact h x
    rw [(smul_eq_zero.mp a).resolve_right hx,map_zero]

lemma lowerAxis (I : Ideal (ℂ[X][X])) (f : ℂ[X][X] →+* ℂ[X])
    (hf : Function.Surjective f) (h : ∀ a ∈ I, f a = 0) :
    1 ≤ ringKrullDim (ℂ[X][X] ⧸ I) := by
  have a := ringKrullDim_le_of_surjective (R := ℂ[X][X] ⧸ I) (S := ℂ[X]) (Ideal.Quotient.lift I f h)
    (Ideal.Quotient.lift_surjective_of_surjective I h hf)
  rwa [ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add] at a

lemma dim_ge [Nontrivial M] (gen : ∀ S : Submodule LineD M, (∀ i, v i ∈ S) → S = ⊤)
    (st : ∀ i, T M (v i) ∈ F v 0) :
    1 ≤ ringKrullDim (ℂ[X][X] ⧸ symbolIdeal M (F v)) := by
  by_cases h : ∀ p : ℂ[X], ∀ r : ℕ, Drops v p r → p.coeff 0 = 0
  · refine lowerAxis _ (mapRingHom constantCoeff)
      (Polynomial.map_surjective _ (fun c => ⟨C c,coeff_C_zero⟩)) ?_
    change symbolIdeal M (F v) ≤ RingHom.ker (mapRingHom constantCoeff)
    apply Ideal.span_le.mpr
    rintro _ ⟨p,r,rfl,hp⟩
    change mapRingHom constantCoeff (C p * X ^ r) = (0 : ℂ[X])
    rw [map_mul,show mapRingHom constantCoeff (C p) = C (constantCoeff p) from map_C constantCoeff]
    rw [show constantCoeff p = 0 from h p r hp,map_zero,zero_mul]
  push Not at h
  obtain ⟨q,r,hq,hn⟩ := h
  have b := bounded v gen st hq hn
  refine lowerAxis _ constantCoeff (fun p => ⟨C p,coeff_C_zero⟩) ?_
  change symbolIdeal M (F v) ≤ RingHom.ker constantCoeff
  apply Ideal.span_le.mpr
  rintro _ ⟨p,k,rfl,hp⟩
  change constantCoeff (C p * X ^ k) = (0 : ℂ[X])
  rw [map_mul,map_pow,show constantCoeff (X : ℂ[X][X]) = 0 from coeff_X_zero,show constantCoeff (C p) = p from coeff_C_zero]
  cases k with
  | succ k => simp
  | zero =>
    have a : Drops v p 0 := hp
    have dec (t : ℤ) (x : M) (hx : x ∈ F v t) : ev p • x ∈ F v (t-1) := by
      simpa using a t x hx
    have kill (m : ℕ) (x : M) (hx : x ∈ F v ((m:ℤ)-1)) : ev (p^m) • x = 0 := by
      induction m generalizing x with
      | zero =>
        rw [Nat.cast_zero,zero_sub,negative] at hx
        rw [show x = 0 from hx,smul_zero]
      | succ m ih =>
        rw [pow_succ,map_mul,mul_smul]
        apply ih
        simpa using dec _ x hx
    have hp0 := faithful_poly (M := M) (p^(r+1)) (fun x =>
      kill _ x (by rw [Nat.cast_succ,add_sub_cancel_right,b]; exact Submodule.mem_top))
    rw [eq_zero_of_pow_eq_zero hp0,zero_mul]

theorem filtration (D : Diagram) [Nontrivial (Model.model D)] : SymbolBound (Model.model D) := by
  obtain ⟨U,fin,inc,st⟩ := bound_lf (Model.eulerFinite D) _ (Model.generators_fg D)
  obtain ⟨n,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.iff_fg.mp fin)
  have le : U ≤ F v 0 := by
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact generator v i
  have st' : ∀ i, T (Model.model D) (v i) ∈ F v 0 := fun i =>
    le (st (v i) (show v i ∈ U from hv ▸ Submodule.subset_span (Set.mem_range_self i)))
  have gen : ∀ S : Submodule LineD (Model.model D), (∀ i, v i ∈ S) → S = ⊤ := by
    intro S hs
    apply Model.generate D S
    apply inc.trans
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs i

  have a := symbol v st'
  exact ⟨F v,good v gen,Ideal.le_radical a,le_antisymm (dim_le _ a) (dim_ge v gen st')⟩

theorem holonomic (D : Diagram) : Holonomic (Model.model D) := by
  refine ⟨Model.finite D,?_⟩
  cases subsingleton_or_nontrivial (Model.model D) with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨G,hg,_,hd⟩ := filtration D
    exact Or.inr ⟨G,hg,hd⟩

end Order
end GeoVolumeTwo.RhBlocks
noncomputable section
namespace GeoVolumeTwo.RhBlocks.Model
open RH RhEuler Module DirectSum
open RhOpen.Laurent (power power_mem expansion)
open scoped Classical
attribute [local instance] scalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable (D : Diagram)

abbrev fiber := ⨆ a : Option Index, weightSpace (model D) (wt (a,0))

def basePt (a : Option Index) : family D (a,0) →ₗ[ℂ] fiber D :=
  (embed D (a,0)).codRestrict _ (fun x =>
    (le_iSup (fun b => weightSpace (model D) (wt (b,0))) a) (atWeight D _ x))

lemma fiber_le : fiber D ≤ generators D := by
  apply iSup_le
  intro a
  apply (ontoWeight D (a,0)).trans
  by_cases h : (a,(0:ℤ)) ∈ baseGrades D
  · exact le_iSup (fun i : baseGrades D => LinearMap.range (embed D i.val)) ⟨(a,0),h⟩
  cases a with
  | none => exact False.elim (h (Or.inl (Or.inl rfl)))
  | some α =>
    have s : Subsingleton (D.V α) := not_nontrivial_iff_subsingleton.mp
      (fun k => h (Or.inr ⟨α,k,rfl⟩))
    rintro x ⟨y,rfl⟩
    have e : y = 0 := s.elim _ _
    rw [e,map_zero]
    exact Submodule.zero_mem _

instance fiber_fin : FiniteDimensional ℂ (fiber D) := by
  have := Module.Finite.iff_fg.mpr (generators_fg D)
  exact FiniteDimensional.of_injective (Submodule.inclusion (fiber_le D))
    (Submodule.inclusion_injective _)

lemma fiber_stable : ∀ x ∈ fiber D, T (model D) x ∈ fiber D := by
  intro x hx
  refine Submodule.iSup_induction _ (motive := fun y => T (model D) y ∈ fiber D) hx ?_ ?_ ?_
  · intro a x h
    exact (le_iSup (fun b => weightSpace (model D) (wt (b,0))) a)
      (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T (model D))) _ h)
  · simp
  · intro a b i j; rw [map_add]; exact Submodule.add_mem _ i j

lemma embed_z_u (n : ℕ) (x : D.U) :
    z • embed D (none,.ofNat n) x = embed D (none,.ofNat (n+1)) x := by
  change z • identify D (u D n x) = identify D (u D (n+1) x)
  rw [identify_action,action_z,zu]
lemma embed_z_w (n : ℕ) (x : D.W) :
    z • embed D (none,.negSucc (n+1)) x = embed D (none,.negSucc n) x := by
  change z • identify D (w D (n+1) x) = identify D (w D n x)
  rw [identify_action,action_z,zw]
lemma embed_z_b (x : D.W) :
    z • embed D (none,.negSucc 0) x = embed D (none,0) (D.b x) := by
  change z • identify D (w D 0 x) = identify D (u D 0 (D.b x))
  rw [identify_action,action_z,zb]
lemma embed_z_v (α : Index) (j : ℤ) (x : D.V α) :
    z • embed D (some α,j) x = embed D (some α,j+1) x := by
  change z • identify D (v D α j x) = identify D (v D α (j+1) x)
  rw [identify_action,action_z,zv]

lemma spread (P : model D → Prop) (h0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hb : ∀ x : fiber D, P x.val) (hz : ∀ x, P (z • x) ↔ P x) : ∀ x, P x := by
  intro x
  obtain ⟨y,rfl⟩ := (identify D).surjective x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | add _ _ i j => rw [map_add]; exact add _ _ i j
  | of i x =>
    change P (embed D i x)
    rcases i with ⟨(_|α),j⟩
    · cases j with
      | ofNat n =>
        change P (identify D (u D n x))
        induction n with
        | zero => exact hb (basePt D none x)
        | succ n ih => exact (embed_z_u D n x) ▸ (hz _).mpr (ih x)
      | negSucc n =>
        change P (identify D (w D n x))
        induction n with
        | zero =>
          apply (hz _).mp
          change P (z • embed D (none,.negSucc 0) x)
          rw [embed_z_b]
          exact hb (basePt D none _)
        | succ n ih =>
          apply (hz _).mp
          change P (z • embed D (none,.negSucc (n+1)) x)
          rw [embed_z_w]
          exact ih x
    · change P (identify D (v D α j x))
      induction j using Int.induction_on with
      | zero => exact hb (basePt D (some α) x)
      | succ n ih =>
        change P (embed D (some α,(n:ℤ)+1) x)
        rw [← embed_z_v,hz]
        exact ih x
      | pred n ih =>
        apply (hz _).mp
        change P (z • embed D (some α,-(n:ℤ)-1) x)
        rw [embed_z_v,sub_add_cancel]
        exact ih x

variable {n : ℕ} (b : Basis (Fin n) ℂ (fiber D))

def constVec : fiber D →ₗ[ℂ] (Fin n → K) where
  toFun x i := algebraMap ℂ K (b.equivFun x i)
  map_add' := by intro x y; ext i; simp
  map_smul' := by intro a x; ext i; simp [Algebra.smul_def]

def normalize : ∀ i : Grade, family D i →ₗ[ℂ] fiber D
  | (none,.ofNat _) => basePt D none
  | (none,.negSucc _) => (basePt D none).comp D.b
  | (some α,_) => basePt D (some α)

def loc : model D →ₗ[ℂ] (Fin n → K) :=
  (toModule ℂ Grade (Fin n → K) (M := family D) (fun i =>
    power i.2 • ((constVec D b).comp (normalize D i)))).comp (identify D).symm.toLinearMap

lemma loc_embed (i : Grade) (x : family D i) :
    loc D b (embed D i x) = power i.2 • constVec D b (normalize D i x) := by
  simp only [loc,embed,inc,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,toModule_lof,LinearMap.smul_apply]

lemma loc_base (x : fiber D) : loc D b x.val = constVec D b x := by
  refine Submodule.iSup_induction' (fun a : Option Index => weightSpace (model D) (wt (a,0)))
    (motive := fun y hy => loc D b y = constVec D b ⟨y,hy⟩) ?_ ?_ ?_ x.property
  · intro a y hy
    obtain ⟨u,rfl⟩ := ontoWeight D (a,0) hy
    rw [loc_embed]
    change power 0 • _ = _
    rw [power,zpow_zero,one_smul]
    cases a <;> rfl
  · change loc D b 0 = constVec D b 0
    simp
  · intro y z hy hz i j
    rw [map_add,i,j,← map_add]
    rfl

lemma loc_z (x : model D) : loc D b (z • x) = Z • loc D b x := by
  let L : End ℂ (Fin n → K) := Z • LinearMap.id
  change ((loc D b).comp (upZ (model D))) x = (L.comp (loc D b)) x
  refine span_all D (((loc D b).comp (upZ (model D))).eqLocus (L.comp (loc D b))) ?_ x
  intro i y
  change loc D b (z • embed D i y) = Z • loc D b (embed D i y)
  have t (k j : ℤ) (e : j+1 = k) (u : fiber D) :
      power k • constVec D b u = Z • power j • constVec D b u := by
    rw [power,power,← e,zpow_add_one₀ RhOpen.Model.nz,mul_comm,mul_smul]
  rcases i with ⟨(_|α),j⟩
  · cases j with
    | ofNat k =>
      rw [embed_z_u,loc_embed,loc_embed]
      exact t _ _ (by dsimp) _
    | negSucc k =>
      cases k with
      | zero =>
        rw [embed_z_b,loc_embed,loc_embed]
        exact t _ _ (by dsimp) _
      | succ k =>
        rw [embed_z_w,loc_embed,loc_embed]
        exact t _ _ (by dsimp; omega) _
  · rw [embed_z_v,loc_embed,loc_embed]
    exact t _ _ rfl _

def residue : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' <| b.equivFun.toLinearMap.comp
    (((T (model D)).restrict (fiber_stable D)).comp b.equivFun.symm.toLinearMap)

lemma constEuler (x : fiber D) :
    loc D b (E • x.val) = RhOpen.Model.op (residue D b) (loc D b x.val) := by
  let y : fiber D := ⟨E • x.val,fiber_stable D _ x.property⟩
  have e : (residue D b).mulVec (b.equivFun x) = b.equivFun y := by
    rw [residue,LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  change loc D b y.val = _
  rw [loc_base,loc_base]
  funext i
  change algebraMap ℂ K (b.equivFun y i) = RhOpen.Model.δ (algebraMap ℂ K (b.equivFun x i)) +
    ∑ j, algebraMap ℂ K (residue D b i j) * algebraMap ℂ K (b.equivFun x j)
  rw [Derivation.map_algebraMap,zero_add,← e]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]

lemma loc_E (x : model D) :
    loc D b (E • x) = RhOpen.Model.op (residue D b) (loc D b x) := by
  revert x
  apply spread D
  · funext i; simp [RhOpen.Model.op]
  · intro x y hx hy
    rw [smul_add,map_add,map_add,hx,hy]
    funext i
    simp only [RhOpen.Model.op,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    abel
  · exact constEuler D b
  · intro x
    have e (t : Fin n → K) : RhOpen.Model.op (residue D b) (Z • t) =
        Z • RhOpen.Model.op (residue D b) t + Z • t := by
      funext i
      rw [RhOpen.Model.op_mul,RhOpen.Model.δ_Z]
      rfl
    rw [raiseE,map_add,loc_z,loc_z,e,add_left_inj]
    constructor
    · intro h; simpa only [inv_smul_smul₀ RhOpen.Model.nz] using congrArg (fun w : Fin n → K => Z⁻¹ • w) h
    · intro h; rw [h]

lemma loc_d (x : model D) :
    loc D b (partialZ • x) = (RhOpen.Model.conn (residue D b)).nabla (loc D b x) := by
  have a := loc_E D b x
  rw [E,mul_smul,loc_z] at a
  change loc D b (partialZ • x) = Z⁻¹ • RhOpen.Model.op (residue D b) (loc D b x)
  rw [← a,inv_smul_smul₀ RhOpen.Model.nz]

lemma loc_sections (x : model D) : loc D b x ∈ (RhOpen.Model.conn (residue D b)).sections := by
  change ∀ j, loc D b x j ∈ RhOpen.R
  obtain ⟨y,rfl⟩ := (identify D).surjective x
  induction y using DirectSum.induction_on with
  | zero => simp
  | add _ _ i j => intro k; rw [map_add,map_add,Pi.add_apply]; exact RhOpen.R.add_mem (i k) (j k)
  | of i y =>
    intro k
    change loc D b (embed D i y) k ∈ RhOpen.R
    rw [loc_embed,Pi.smul_apply,smul_eq_mul]
    exact RhOpen.R.mul_mem (power_mem _) (RhOpen.R.algebraMap_mem _)

lemma loc_pow (m : ℕ) (x : model D) : loc D b (z^m • x) = Z^m • loc D b x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',pow_succ',mul_smul,loc_z,ih,mul_smul]

def liftCoord (i : Fin n) : K →ₗ[ℂ] model D :=
  (Finsupp.linearCombination ℂ (fun j : ℤ => z^j.toNat • (b i).val)).comp expansion

def liftVector (v : Fin n → K) : model D := ∑ i, liftCoord D b i (v i)

lemma lift_add (x y : Fin n → K) :
    liftVector D b (x+y) = liftVector D b x + liftVector D b y := by
  simp [liftVector,Finset.sum_add_distrib]

lemma lift_const (m : ℕ) (x : fiber D) :
    liftVector D b (Z^m • constVec D b x) = z^m • x.val := by
  have aux (i : Fin n) :
      liftCoord D b i ((Z^m • constVec D b x) i) =
        z^m • (b.equivFun x i • (b i).val) := by
    have a : expansion (power m) = Finsupp.single (m:ℤ) 1 := by
      ext k
      exact (RhOpen.Laurent.coeff_power k m).trans (Finsupp.single_apply.symm)
    have t : (Z^m • constVec D b x) i = b.equivFun x i • power m := by
      change Z^m * algebraMap ℂ K _ = _
      rw [Algebra.smul_def,power,zpow_natCast,mul_comm]
    rw [t,map_smul,liftCoord,LinearMap.comp_apply,a,Finsupp.linearCombination_single,
      one_smul,Int.toNat_natCast]
    exact ((lineAction (model D) (z^m)).map_smul _ _).symm
  unfold liftVector
  simp_rw [aux]
  rw [← Finset.smul_sum]
  have a := congrArg (fiber D).subtype (b.sum_equivFun x)
  rw [map_sum] at a
  exact congrArg (fun y : model D => z^m • y) a

lemma recovery (x : model D) :
    ∃ N : ℕ, ∀ m ≥ N, liftVector D b (Z^m • loc D b x) = z^m • x := by
  revert x
  apply spread D
  · exact ⟨0,fun m _ => by simp [liftVector]⟩
  · rintro x y ⟨N,hN⟩ ⟨L,hL⟩
    refine ⟨max N L, fun m hm => ?_⟩
    rw [map_add,smul_add,lift_add,hN m (by omega),hL m (by omega),smul_add]
  · intro x
    exact ⟨0,fun m _ => by rw [loc_base,lift_const]⟩
  · intro x
    simp only [loc_z,← mul_smul,← pow_succ]
    constructor
    · rintro ⟨N,hN⟩
      refine ⟨N+1,fun m hm => ?_⟩
      obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
      exact hN k (by omega)
    · rintro ⟨N,hN⟩
      exact ⟨N,fun m hm => hN (m+1) (by omega)⟩

lemma loc_kernel (x : model D) :
    loc D b x = 0 ↔ ∃ m : ℕ, z^m • x = 0 := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := recovery D b x
    exact ⟨N,by simpa [h,liftVector] using (hN N le_rfl).symm⟩
  · rintro ⟨m,hm⟩
    have a := loc_pow D b m x
    rw [hm,map_zero] at a
    exact (smul_eq_zero.mp a.symm).resolve_left (pow_ne_zero _ RhOpen.Model.nz)

def covered : Submodule ℂ (Fin n → K) where
  carrier := {y | ∃ N : ℕ, ∀ m ≥ N, Z^m • y ∈ LinearMap.range (loc D b)}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨N,hN⟩ ⟨L,hL⟩
    exact ⟨max N L,fun m hm => by
      rw [smul_add]
      exact Submodule.add_mem _ (hN m (by omega)) (hL m (by omega))⟩
  smul_mem' := by
    rintro a y ⟨N,hN⟩
    exact ⟨N,fun m hm => by
      rw [smul_comm]
      exact Submodule.smul_mem _ a (hN m hm)⟩

lemma covered_power (j : ℤ) (x : fiber D) :
    power j • constVec D b x ∈ covered D b := by
  refine ⟨(-j).toNat,fun m hm => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (k:ℤ) = m+j := ⟨((m:ℤ)+j).toNat,by omega⟩
  refine ⟨z^k • x.val,?_⟩
  rw [loc_pow,loc_base,← mul_smul,power,← zpow_natCast,← zpow_natCast,← zpow_add₀ RhOpen.Model.nz,hk]

lemma covered_grid (y : Fin n → K) (hy : ∀ i, y i ∈ RhOpen.R) :
    y ∈ covered D b := by
  let B := Pi.basisFun K (Fin n)
  have t (i : Fin n) : B i = constVec D b (b i) := by
    ext k
    by_cases h : i = k <;> simp [B,Pi.basisFun_apply,constVec,h,eq_comm]
  rw [← B.sum_repr y]
  apply Submodule.sum_mem
  intro i _
  rw [show B.repr y i = y i from Pi.basisFun_repr _ _ _ _,t]
  have h := RhOpen.Laurent.mem_span (hy i)
  generalize y i = c at h ⊢
  induction h using Submodule.span_induction with
  | mem c hc => obtain ⟨j,rfl⟩ := hc; exact covered_power D b j _
  | zero => simp
  | add _ _ _ _ i j => rw [add_smul]; exact Submodule.add_mem _ i j
  | smul a _ _ i => rw [smul_assoc]; exact Submodule.smul_mem _ a i

theorem restriction : Restriction (model D) (RhOpen.Model.conn (residue D b)).toTorusConnection := by
  refine ⟨(loc D b).toAddMonoidHom,?_,loc_z D b,loc_d D b,loc_sections D b,loc_kernel D b,?_⟩
  · intro a x
    change loc D b (a • x) = algebraMap ℂ K a • loc D b x
    rw [map_smul]
    ext i
    exact Algebra.smul_def a _
  · intro y hy
    obtain ⟨N,hN⟩ := covered_grid D b y hy
    exact ⟨N,hN N le_rfl⟩

end GeoVolumeTwo.RhBlocks.Model

namespace GeoVolumeTwo.RhBlocks
open RH Module

theorem reconstruct : Specs.GeoVolumeTwo.RhBlocks.reconstruct := by
  intro D
  let b := finBasis ℂ (Model.fiber D)
  let C := RhOpen.Model.conn (Model.residue D b)
  have r : Restriction (Model.model D) C.toTorusConnection := Model.restriction D b
  have h := (RhEuler.criterion _ _ (Order.holonomic D) r).mpr C.regular
  exact ⟨Model.model D,h,⟨Model.frame D⟩,fun _ => Order.filtration D,_,r,C.regular⟩

end GeoVolumeTwo.RhBlocks
noncomputable section
namespace GeoVolumeTwo.RhBlocks
open RH
variable {D B A : Diagram} {M L H : ModD} {p : Frame D M} {q : Frame B L}
  {r : Frame A H} {f : M →ₗ[LineD] L} {k : L →ₗ[LineD] H} {g : Arrow D B} {h : Arrow B A}

def Arrow.identity (D : Diagram) : Arrow D D :=
  ⟨LinearMap.id,LinearMap.id,fun _ => LinearMap.id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

def Arrow.comp (h : Arrow B A) (g : Arrow D B) : Arrow D A where
  u := h.u.comp g.u
  w := h.w.comp g.w
  v α := (h.v α).comp (g.v α)
  ca x := by simp only [LinearMap.comp_apply,g.ca,h.ca]
  cb x := by simp only [LinearMap.comp_apply,g.cb,h.cb]
  cn α x := by simp only [LinearMap.comp_apply,g.cn,h.cn]

lemma Matches.identity (p : Frame D M) : Matches p p LinearMap.id (Arrow.identity D) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

lemma Matches.comp (a : Matches q r k h) (b : Matches p q f g) :
    Matches p r (k.comp f) (h.comp g) := by
  refine ⟨fun x => ?_,fun x => ?_,fun α x => ?_⟩
  · rw [LinearMap.comp_apply,b.1,a.1]; rfl
  · rw [LinearMap.comp_apply,b.2.1,a.2.1]; rfl
  · rw [LinearMap.comp_apply,b.2.2,a.2.2]; rfl

theorem moduleComparison (hm : RegularHolonomic M) (hl : RegularHolonomic L)
    (p : Frame D M) (q : Frame D L) :
    ∃ e : M ≃ₗ[LineD] L, Matches p q e.toLinearMap (Arrow.identity D) := by
  obtain ⟨a,ha,_⟩ := (morphisms _ _ _ _ hm hl p q).2 (Arrow.identity D)
  obtain ⟨b,hb,_⟩ := (morphisms _ _ _ _ hl hm q p).2 (Arrow.identity D)
  have i : b.comp a = LinearMap.id :=
    ((morphisms _ _ _ _ hm hm p p).2 (Arrow.identity D)).unique (hb.comp ha) (.identity p)
  have j : a.comp b = LinearMap.id :=
    ((morphisms _ _ _ _ hl hl q q).2 (Arrow.identity D)).unique (ha.comp hb) (.identity q)
  exact ⟨{ a with invFun := b
                  left_inv := fun x => LinearMap.congr_fun i x
                  right_inv := fun x => LinearMap.congr_fun j x },ha⟩

theorem diagramComparison (p : Frame D M) (q : Frame B M) :
    ∃ a : Arrow D B, ∃ b : Arrow B D, Matches p q LinearMap.id a ∧
      Matches q p LinearMap.id b ∧ b.comp a = Arrow.identity D ∧ a.comp b = Arrow.identity B := by
  obtain ⟨a,ha,_⟩ := restrictArrow p q LinearMap.id
  obtain ⟨b,hb,_⟩ := restrictArrow q p LinearMap.id
  exact ⟨a,b,ha,hb,(restrictArrow p p LinearMap.id).unique (hb.comp ha) (.identity p),
    (restrictArrow q q LinearMap.id).unique (ha.comp hb) (.identity q)⟩

end GeoVolumeTwo.RhBlocks
