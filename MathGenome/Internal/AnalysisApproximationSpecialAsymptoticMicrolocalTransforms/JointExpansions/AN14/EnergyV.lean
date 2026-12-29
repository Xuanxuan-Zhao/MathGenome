import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyV
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow
namespace Fifth

set_option maxHeartbeats 1500000

private theorem dc (x a : ℂ) : HasDerivAt (fun _ => a) 0 x :=
  hasDerivAt_const x a

variable (p : Parameters) (x y : ℂ)

private theorem my (hy : y ≠ 0) (hd : y-1 ≠ 0) :
    HasDerivAt (V.m x) (-2 * A .V x y * V.m x y) y := by
  have i := hasDerivAt_id' y
  have d := i.sub_const 1
  refine ((dc y (x^2)).fun_div (i.fun_mul (d.fun_pow 2)) (mul_ne_zero hy (pow_ne_zero 2 hd))).congr_deriv ?_
  simp [A, m, equation]
  field_simp

private theorem mx : deriv (fun t => V.m t y) x = 2*x/(y*(y-1)^2) := by
  simp [m, equation]

private theorem cy (hx : x ≠ 0) (hy : y ≠ 0) (hd : y-1 ≠ 0) :
    deriv (V.c p x) y + 2 * V.m x y * C .V p x y = 0 := by
  have i := hasDerivAt_id' y
  have d := i.sub_const 1
  have h := ((((i.const_mul (-2*p.α)).fun_add ((dc y (2*p.β)).fun_div i hy)).fun_add
    ((dc y (2*p.γ*x)).fun_div d hd)).fun_add
    ((i.const_mul (2*p.δ*x^2)).fun_div (d.fun_pow 2) (pow_ne_zero 2 hd))).deriv
  erw [h]
  simp [equation, m, C]
  field_simp
  ring

private theorem cx : deriv (fun t => V.c p t y) x =
    2*p.γ/(y-1) + 4*p.δ*x*y/(y-1)^2 := by
  have i := hasDerivAt_id' x
  have h := (((dc x (-2*p.α*y + 2*p.β/y)).fun_add
    ((i.const_mul (2*p.γ)).div_const (y-1))).fun_add
    ((((i.fun_pow 2).const_mul (2*p.δ)).mul_const y).div_const ((y-1)^2))).deriv
  simp [c, equation] at h ⊢
  rw [h]
  ring

def prim (_x y : ℂ) := -8/(y+1)+8/(y+1)^2
def ell (x y : ℂ) := 2*(y-1)^2/(x*(y+1)^2)
def remV (p : Parameters) (x y : ℂ) :=
  -2*(4*(y-1)*(p.α*y+p.β)+p.γ*x*(3*y-1)+2*p.δ*x^2*y)/(x*(y+1)^2)

attribute [local fun_prop] analyticAt_fst analyticAt_snd
private theorem analyticRem (hx : x ≠ 0) (hs : y+1 ≠ 0) : VAnalytic (remV p) x y := by
  unfold VAnalytic remV
  fun_prop (disch := simp [hx,hs])

private theorem lv (hx : x ≠ 0) (hy : y ≠ 0) (hd : y-1 ≠ 0) (hs : y+1 ≠ 0) :
    V.L x y = ell x y := by
  have i := hasDerivAt_id' y
  have h := ((dc y (-4*x)).fun_div ((i.sub_const 1).fun_mul (i.add_const 1))
    (mul_ne_zero hd hs)).deriv
  unfold L
  rw [mx]
  erw [h]
  simp [equation, B, A, m, n, ell]
  field_simp
  ring

private theorem pv (hx : x ≠ 0) (hy : y ≠ 0) (hd : y-1 ≠ 0) (hs : y+1 ≠ 0) :
    V.PrimitiveAt p prim x y := by
  have i := (hasDerivAt_id' y).add_const 1
  refine (((dc y (-8)).fun_div i hs).fun_add
    ((dc y 8).fun_div (i.fun_pow 2) (pow_ne_zero 2 hs))).congr_deriv ?_
  unfold D
  erw [add_assoc _ (deriv (V.c p x) y), cy p x y hx hy hd, lv x y hx hy hd hs]
  simp [equation, B, n, ell]
  field_simp
  ring

private theorem rv (hx : x ≠ 0) (hy : y ≠ 0) (hd : y-1 ≠ 0) (hs : y+1 ≠ 0) :
    V.R p x y = remV p x y := by
  unfold R
  rw [cx, lv x y hx hy hd hs]
  simp only [equation, C, n, c, ell, remV]
  field_simp
  ring

private theorem full : VFinite .V p (-1) prim ell
    (fun x y => remV p x y + ell x y * prim x y) := by
  constructor
  · intro x y h
    simp [regular, admissibleBase, ordinary, base, exceptional, equation, reference] at h
    have hx : x ≠ 0 := by tauto
    have hy : y ≠ 0 := by tauto
    have hd : y-1 ≠ 0 := sub_ne_zero.mpr (by tauto)
    have hs : y+1 ≠ 0 := by rw [Ne, add_eq_zero_iff_eq_neg]; tauto
    refine ⟨my x y hy hd, pv p x y hx hy hd hs, lv x y hx hy hd hs, ?_⟩
    unfold J
    rw [rv p x y hx hy hd hs, lv x y hx hy hd hs]
    simp [prim]
  · intro x y hx hy
    have hs : y+1 ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq_neg]
    have hp : VAnalytic prim x y := by
      unfold VAnalytic prim
      fun_prop (disch := simp [hs])
    have hl : VAnalytic ell x y := by
      unfold VAnalytic ell
      fun_prop (disch := simp [hs,hx])
    exact ⟨hp, hl, (analyticRem p x y hx hs).add (hl.mul hp)⟩

private theorem zeroRow : VFinite .V₀ p 1 (fun _ _ => 0) (fun _ _ => 0)
    (fun x y => 2*p.γ/(y-1) + 4*p.δ*x*y/(y-1)^2) := by
  constructor
  · intro x y h
    simp [regular, admissibleBase, ordinary, base, exceptional, equation, reference] at h
    have hx : x ≠ 0 := by tauto
    have hy : y ≠ 0 := by tauto
    have hd : y-1 ≠ 0 := sub_ne_zero.mpr (by tauto)
    have hl : V₀.L x y = 0 := by
      unfold L
      erw [mx x y, (dc y 0).deriv]
      simp [equation, B, n, m]
      left
      field_simp
      ring
    refine ⟨my x y hy hd, ?_, hl, ?_⟩
    · refine (dc y 0).congr_deriv ?_
      unfold D
      rw [add_assoc _ (deriv (V₀.c p x) y)]
      erw [cy p x y hx hy hd]
      simp [n]
    · unfold J R
      erw [cx p x y]
      simp [hl, n]
  · intro x y hx hy
    have hd := sub_ne_zero.mpr hy
    refine ⟨analyticAt_const, analyticAt_const, ?_⟩
    unfold VAnalytic
    fun_prop (disch := simp [hd])

def ellOne (x y : ℂ) := (y-1)/(x*y)
def remOne (p : Parameters) (x y : ℂ) :=
  -2*(2*p.β*(y-1)+p.γ*x*y)/(x*y^2)

private theorem oneRow : VFinite .V₁ p 0 (fun _ y => -2/y) ellOne
    (fun x y => remOne p x y + ellOne x y * (-2/y)) := by
  constructor
  · intro x y h
    simp [regular, admissibleBase, ordinary, base, exceptional, equation, reference] at h
    have hx : x ≠ 0 := by tauto
    have hy : y ≠ 0 := by tauto
    have hd : y-1 ≠ 0 := sub_ne_zero.mpr (by tauto)
    have i := hasDerivAt_id' y
    have hl : V₁.L x y = ellOne x y := by
      have dn := ((dc y (-2*x)).fun_div (i.fun_mul (i.sub_const 1)) (mul_ne_zero hy hd)).deriv
      unfold L
      erw [mx x y, dn]
      simp [equation, B, A, n, m, ellOne]
      field_simp; ring
    refine ⟨my x y hy hd, ?_, hl, ?_⟩
    · refine ((dc y (-2)).fun_div i hy).congr_deriv ?_
      unfold D
      rw [add_assoc _ (deriv (V₁.c p x) y)]
      erw [cy p x y hx hy hd, hl]
      simp [equation, B, n, ellOne]
      field_simp; ring
    · have hr : V₁.R p x y = remOne p x y := by
        unfold R
        erw [cx p x y, hl]
        simp only [equation, C, n, c, ellOne, remOne]
        field_simp; ring
      simp [J, hr, hl]
  · intro x y hx hy
    unfold VAnalytic ellOne remOne
    exact ⟨by fun_prop (disch := simp [hy]), by fun_prop (disch := simp [hx,hy]),
      by fun_prop (disch := simp [hx,hy])⟩

private theorem atInfinity :
    VInfinity prim ∧ VInfinity ell ∧ VInfinity (fun x y => remV p x y + ell x y * prim x y) := by
  let g : ℂ → ℂ → ℂ := fun _ u => -8*u/(u+1)+8*u^2/(u+1)^2
  let l : ℂ → ℂ → ℂ := fun x u => 2*(1-u)^2/(x*(u+1)^2)
  let r : ℂ → ℂ → ℂ := fun x u =>
    -2*(4*(1-u)*(p.α+p.β*u)+p.γ*x*(3-u)*u+2*p.δ*x^2*u)/(x*(u+1)^2)
  have an (x u : ℂ) (hx : x ≠ 0) (hu : u ≠ -1) :
      VAnalytic g x u ∧ VAnalytic l x u ∧ VAnalytic r x u := by
    have hs : u+1 ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq_neg]
    unfold VAnalytic g l r
    exact ⟨by fun_prop (disch := simp [hs]), by fun_prop (disch := simp [hs,hx]),
      by fun_prop (disch := simp [hs,hx])⟩
  have overlap (x u : ℂ) (hx : x ≠ 0) (hu : u ≠ -1) (hz : u ≠ 0) :
      g x u = prim x u⁻¹ ∧ l x u = ell x u⁻¹ ∧ r x u = remV p x u⁻¹ := by
    have hs : u+1 ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq_neg]
    have he : u⁻¹+1 = (u+1)/u := by field_simp; ring
    unfold g l r prim ell remV
    rw [he]
    constructor
    · field_simp <;> ring
    constructor
    · field_simp <;> ring
    · field_simp <;> ring
  refine ⟨⟨g, fun x u hx hu => (an x u hx hu).1, fun x u hx hu hz => (overlap x u hx hu hz).1⟩,
    ⟨l, fun x u hx hu => (an x u hx hu).2.1, fun x u hx hu hz => (overlap x u hx hu hz).2.1⟩,
    ⟨fun x u => r x u + l x u * g x u, ?_, ?_⟩⟩
  · intro x u hx hu
    obtain ⟨hg,hl,hr⟩ := an x u hx hu
    exact hr.add (hl.mul hg)
  · intro x u hx hu hz
    obtain ⟨hg,hl,hr⟩ := overlap x u hx hu hz
    simp only [hg, hl, hr]

end Fifth

theorem energyV : Spec.energyV := by
  intro p
  exact ⟨⟨_, _, _, Fifth.full p, Fifth.atInfinity p⟩,
    ⟨_, _, _, Fifth.zeroRow p⟩, ⟨_, _, _, Fifth.oneRow p⟩⟩

end JointExpansions.AN14.Painleve.EnergyRow
