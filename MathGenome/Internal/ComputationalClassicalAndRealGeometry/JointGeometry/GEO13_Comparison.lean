import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Comparison
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set FirstOrder
open Specs.JointGeometry.GEO13_Comparison

open private D dCongr dPull dAnd dNot dImp dAll dEx dLe dScalarSection
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dExistsScalar dOr dPositive dRingEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private dCoordinateEq dMulEqOne from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

private theorem dAbsGraph {ι : Type*} (i j : ι) : D E (fun z => z j = |z i|) := by
  letI := Ring.compatibleRingOfRing F
  have hn : D E (fun z => z j = -z i) :=
    dRingEq (E := E) (.var j) (-Language.Term.var i)
  have hp := dScalarSection (dLe (E := E) (.inr 0 : ι ⊕ Fin 1) (.inl j)) 0
  apply dCongr (dAnd hp (dOr (dCoordinateEq j i) hn))
  intro z
  change z j = |z i| ↔ 0 ≤ z j ∧ (z j = z i ∨ z j = -z i)
  constructor
  · intro h
    rw [h]
    exact ⟨abs_nonneg _, abs_choice _⟩
  · rintro ⟨hj, he | he⟩
    · rw [he, abs_of_nonneg (he ▸ hj)]
    · rw [he, abs_of_nonpos (neg_nonneg.mp (he ▸ hj))]

private theorem dScalarGraph {ι κ : Type*} {A : Set (ι → F)} {f : A → F}
    (hf : DefinableMap E (fun x : A => fun _ : Fin 1 => f x))
    (p : ι → κ) (j : κ) :
    D E (fun z => ∃ x : A, z ∘ p = x.val ∧ z j = f x) := by
  apply dCongr (dPull hf (Sum.elim p (fun _ => j)))
  intro z
  change (∃ x : A, _ ∧ _) ↔
    ∃ x : A, (z ∘ Sum.elim p (fun _ : Fin 1 => j)) ∘ Sum.inl = x.val ∧
      (z ∘ Sum.elim p (fun _ : Fin 1 => j)) ∘ Sum.inr = fun _ => f x
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, funext fun _ => hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, congrFun hy 0⟩

private theorem dAbsScalarGraph {ι κ : Type*} {A : Set (ι → F)} {f : A → F}
    (hf : DefinableMap E (fun x : A => fun _ : Fin 1 => f x))
    (p : ι → κ) (j : κ) :
    D E (fun z => ∃ x : A, z ∘ p = x.val ∧ z j = |f x|) := by
  have h := dExistsScalar
    (P := fun (z : κ → F) t => (∃ x : A, z ∘ p = x.val ∧ t = f x) ∧ z j = |t|)
    (dAnd (dScalarGraph hf (Sum.inl ∘ p) (.inr 0)) (dAbsGraph (.inr 0 : κ ⊕ Fin 1) (.inl j)))
  apply dCongr h
  intro z
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, hy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, hy⟩

private theorem definableAbsMap {ι : Type*} {A : Set (ι → F)} {f : A → F}
    (hf : DefinableMap E (fun x : A => fun _ : Fin 1 => f x)) :
    DefinableMap E (fun x : A => fun _ : Fin 1 => |f x|) := by
  apply dCongr (dAbsScalarGraph hf Sum.inl (Sum.inr 0))
  intro z
  change (∃ x : A, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = fun _ => |f x|) ↔ _
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, congrFun hy 0⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, funext fun i => Fin.eq_zero i ▸ hy⟩

private theorem dSuperlevel {ι κ : Type*} {A : Set (ι → F)} {g : A → F}
    (hg : DefinableMap E (fun x : A => fun _ : Fin 1 => g x))
    (p : ι → κ) (j : κ) :
    D E (fun z => ∃ x : A, z ∘ p = x.val ∧ z j ≤ |g x|) := by
  have h := dExistsScalar
    (P := fun (z : κ → F) t => (∃ x : A, z ∘ p = x.val ∧ t = |g x|) ∧ z j ≤ t)
    (dAnd (dAbsScalarGraph hg (Sum.inl ∘ p) (.inr 0)) (dLe (.inl j : κ ⊕ Fin 1) (.inr 0)))
  apply dCongr h
  intro z
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨|g x|, ⟨x, hx, rfl⟩, hy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, hy⟩

private theorem dThresholdValues {ι κ : Type*} [Finite ι] {A : Set (ι → F)} {f g : A → F}
    (hf : DefinableMap E (fun x : A => fun _ : Fin 1 => f x))
    (hg : DefinableMap E (fun x : A => fun _ : Fin 1 => g x))
    (r y : κ) :
    D E (fun z => ∃ x : A, z r ≤ |g x| ∧ z y = |f x|) := by
  apply dCongr (dEx (dAnd (dSuperlevel hg Sum.inr (.inl r))
    (dAbsScalarGraph hf Sum.inr (.inl y))))
  intro z
  change _ ↔ ∃ p : ι → F, (∃ x : A, p = x.val ∧ z r ≤ |g x|) ∧
    (∃ x : A, p = x.val ∧ z y = |f x|)
  constructor
  · rintro ⟨x, hr, hy⟩
    exact ⟨x.val, ⟨x, rfl, hr⟩, ⟨x, rfl, hy⟩⟩
  · rintro ⟨p, ⟨x, hx, hr⟩, ⟨q, hq, hy⟩⟩
    have he : x = q := Subtype.ext (hx.symm.trans hq)
    exact ⟨x, hr, he ▸ hy⟩

private theorem dMinimum {ι κ : Type*} [Finite ι] {A : Set (ι → F)} {f g : A → F}
    (hf : DefinableMap E (fun x : A => fun _ : Fin 1 => f x))
    (hg : DefinableMap E (fun x : A => fun _ : Fin 1 => g x))
    (r y : κ) :
    D E (fun z => IsLeast {t : F | ∃ x : A, z r ≤ |g x| ∧ t = |f x|} (z y)) := by
  have h := dAnd (dThresholdValues hf hg r y)
    (dAll (dImp (dThresholdValues hf hg (.inl r : κ ⊕ Fin 1) (.inr 0))
      (dLe (.inl y) (.inr 0))))
  apply dCongr h
  intro z
  change (_ ∧ ∀ t : F, (∃ x : A, z r ≤ |g x| ∧ t = |f x|) → z y ≤ t) ↔
    (_ ∧ ∀ t : Fin 1 → F, (∃ x : A, z r ≤ |g x| ∧ t 0 = |f x|) → z y ≤ t 0)
  exact ⟨fun ⟨hz, hl⟩ => ⟨hz, fun t => hl (t 0)⟩,
    fun ⟨hz, hl⟩ => ⟨hz, fun t => hl (fun _ => t)⟩⟩

private theorem dIntervalMem {ι : Type*} (j : ι) (M : F) :
    D E (fun z => z j ∈ Ioc 0 M) :=
  dAnd (dPositive j) (dScalarSection (dLe (.inl j : ι ⊕ Fin 1) (.inr 0)) M)

/-- Extrema on the closed superlevel set, using the same ambient coordinates as `A`. -/
private theorem existsLeastAtThreshold (ho : IsOMinimal E)
    {m : ℕ} {A : Set (Fin m → F)} {f g : A → F}
    (hclosed : IsClosed A) (hB : ∃ B : F, ∀ x ∈ A, ∀ i : Fin m, |x i| ≤ B)
    (hf : DefinableMap E (fun x : A => fun _ : Fin 1 => f x))
    (hg : DefinableMap E (fun x : A => fun _ : Fin 1 => g x))
    (hfc : Continuous f) (hgc : Continuous g)
    (r : F) (b : A) (hb : r ≤ |g b|) :
    ∃ a, IsLeast {y : F | ∃ x : A, r ≤ |g x| ∧ y = |f x|} a := by
  let S : Set (Fin m → F) := {z | ∃ x : A, z = x.val ∧ r ≤ |g x|}
  have hS : Definable E S := by
    apply dCongr (dScalarSection (dSuperlevel hg Sum.inl (.inr 0)) r)
    intro z
    change _ ↔ ∃ x : A, z = x.val ∧ r ≤ |g x|
    rfl
  have hSc : IsClosed S := by
    have hc : IsClosed {x : A | r ≤ |g x|} :=
      isClosed_le continuous_const hgc.abs
    convert hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hc using 1
    ext z
    exact ⟨fun ⟨x, hx, hr⟩ => ⟨x, hr, hx.symm⟩,
      fun ⟨x, hr, hx⟩ => ⟨x, hx.symm, hr⟩⟩
  have hSA : S ⊆ A := by
    rintro _ ⟨x, rfl, _⟩
    exact x.property
  let lift : S → A := fun x => ⟨x.val, hSA x.property⟩
  have hfd : DefinableMap E (fun x : S => fun _ : Fin 1 => |f (lift x)|) := by
    apply dCongr (dAnd (dPull hS Sum.inl) (definableAbsMap hf))
    intro z
    change (∃ x : S, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (fun _ => |f (lift x)|)) ↔
      (z ∘ Sum.inl) ∈ S ∧ ∃ x : A, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (fun _ => |f x|)
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨hx ▸ x.property, lift x, hx, hy⟩
    · rintro ⟨hs, x, hx, hy⟩
      have he : lift ⟨_, hs⟩ = x := Subtype.ext hx
      exact ⟨⟨_, hs⟩, rfl, he ▸ hy⟩
  have hcont : Continuous (fun x : S => |f (lift x)|) :=
    hfc.abs.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨B, hB⟩ := hB
  obtain ⟨p, _, hp⟩ := definable_extreme_value E ho hS hSc
    ⟨b.val, b, rfl, hb⟩ ⟨B, fun z hz => hB z (hSA hz)⟩ hfd hcont
  refine ⟨|f (lift p)|, ?_, ?_⟩
  · obtain ⟨x, hx, hr⟩ := p.property
    have he : lift p = x := Subtype.ext hx
    exact ⟨x, hr, he ▸ rfl⟩
  · rintro _ ⟨x, hr, rfl⟩
    exact (hp ⟨x.val, x, rfl, hr⟩).1

theorem definable_lower_comparison : lowerComparisonStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m A f g h
  obtain ⟨hA, hc, hne, hB, hf, hg, hfc, hgc, hzero⟩ := h
  obtain ⟨_, b, hb⟩ := definable_extreme_value E ho hA hc hne hB (definableAbsMap hg) hgc.abs
  have hM (x : A) : |g x| ≤ |g b| := (hb x).2
  let I := Ioc (0 : F) |g b|
  let S (r : F) := {y : F | ∃ x : A, r ≤ |g x| ∧ y = |f x|}
  have hmin (r : F) (hr : r ∈ I) : ∃ a, IsLeast (S r) a :=
    existsLeastAtThreshold ho hc hB hf hg hfc hgc r b hr.2
  let a (r : F) := if hr : r ∈ I then (hmin r hr).choose else 0
  have ha (r : F) (hr : r ∈ I) : IsLeast (S r) (a r) := by
    simpa only [a, dite_eq_left hr] using (hmin r hr).choose_spec
  refine ⟨b, hM, a, ?_, ?_, ?_, ?_⟩
  · apply dCongr (dAnd (dIntervalMem 0 |g b|) (dMinimum hf hg 0 1))
    intro z
    change (_ ∧ _) ↔ z 0 ∈ I ∧ IsLeast (S (z 0)) (z 1)
    exact and_congr_right fun hz => ⟨fun he => he ▸ ha _ hz, fun hm => (ha _ hz).unique hm⟩
  · intro r hr s hs hrs
    obtain ⟨x, hx, he⟩ := (ha s hs).1
    exact (ha r hr).2 (show a s ∈ S r from ⟨x, hrs.trans hx, he⟩)
  · intro r hr
    obtain ⟨x, hx, he⟩ := (ha r hr).1
    refine ⟨?_, ha r hr⟩
    rw [he]
    exact abs_pos.mpr fun hz => (abs_pos.mp (hr.1.trans_le hx)) (hzero x hz)
  · intro x hx
    exact (ha _ ⟨abs_pos.mpr hx, hM x⟩).2 (show |f x| ∈ S |g x| from ⟨x, le_rfl, rfl⟩)

/-- Applying reciprocal to the input and output of a definable graph,
with zero extension off the domain of the transformed graph. -/
private theorem definableReciprocalExtension (a : F → F) (M : F)
    (ha : D E (fun z : Fin 2 → F => z 0 ∈ Ioc 0 M ∧ a (z 0) = z 1))
    (hpos : ∀ r ∈ Ioc 0 M, 0 < a r) :
    D E (fun z : Fin 2 → F =>
      (if (z 0)⁻¹ ∈ Ioc 0 M then (a ((z 0)⁻¹))⁻¹ else 0) = z 1) := by
  let I := Ioc (0 : F) M
  have hdom : D E (fun z : Fin 2 → F => (z 0)⁻¹ ∈ I) := by
    apply dCongr (dExistsScalar
      (P := fun (z : Fin 2 → F) r => z 0 * r = 1 ∧ r ∈ I)
      (dAnd (dMulEqOne (.inl 0 : Fin 2 ⊕ Fin 1) (.inr 0)) (dIntervalMem (.inr 0 : Fin 2 ⊕ Fin 1) M)))
    intro z
    constructor
    · intro hz
      have hne : z 0 ≠ 0 := by
        intro h
        exact (lt_irrefl (0 : F)) (by simpa [h] using hz.1)
      exact ⟨_, mul_inv_cancel₀ hne, hz⟩
    · rintro ⟨r, hr, hI⟩
      rwa [eq_inv_of_mul_eq_one_right hr] at hI
  have hbranch : D E (fun z : Fin 2 → F =>
      (z 0)⁻¹ ∈ I ∧ (a ((z 0)⁻¹))⁻¹ = z 1) := by
    let hpair : Fin 2 → Fin 2 ⊕ Fin 2 := fun i => .inr i
    have hrel := dAnd (dPull ha hpair)
      (dAnd (dMulEqOne (.inl 0 : Fin 2 ⊕ Fin 2) (.inr 0))
        (dMulEqOne (.inr 1 : Fin 2 ⊕ Fin 2) (.inl 1)))
    apply dCongr (dEx hrel)
    intro z
    change _ ↔ ∃ y : Fin 2 → F,
      ((y 0 ∈ I ∧ a (y 0) = y 1) ∧ z 0 * y 0 = 1 ∧ y 1 * z 1 = 1)
    constructor
    · rintro ⟨hz, hv⟩
      have hne : z 0 ≠ 0 := by
        intro h
        exact (lt_irrefl (0 : F)) (by simpa [h] using hz.1)
      refine ⟨![(z 0)⁻¹, a ((z 0)⁻¹)], ⟨hz, rfl⟩, mul_inv_cancel₀ hne, ?_⟩
      change a ((z 0)⁻¹) * z 1 = 1
      rw [← hv, mul_inv_cancel₀ (hpos _ hz).ne']
    · rintro ⟨y, ⟨hy, he⟩, ht, hs⟩
      rw [eq_inv_of_mul_eq_one_right ht] at hy he
      exact ⟨hy, he.symm ▸ (eq_inv_of_mul_eq_one_right hs).symm⟩
  have hzero : D E (fun z : Fin 2 → F => z 1 = 0) :=
    dScalarSection (dCoordinateEq (.inl 1 : Fin 2 ⊕ Fin 1) (.inr 0)) 0
  apply dCongr (dOr hbranch (dAnd (dNot hdom) hzero))
  intro z
  change (if (z 0)⁻¹ ∈ I then (a ((z 0)⁻¹))⁻¹ else 0) = z 1 ↔
    ((z 0)⁻¹ ∈ I ∧ (a ((z 0)⁻¹))⁻¹ = z 1) ∨ ((z 0)⁻¹ ∉ I ∧ z 1 = 0)
  by_cases hz : (z 0)⁻¹ ∈ I <;> simp [hz, eq_comm]

theorem definable_power_comparison : powerComparisonStatement.{u,v,w} := by
  intro F _ _ _ _ E ho hp m A f g h
  obtain ⟨b, hb, a, had, ham, hap, hac⟩ :=
    definable_lower_comparison E ho h
  by_cases hz : ∀ x : A, g x = 0
  · exact ⟨1, 1, le_rfl, zero_lt_one, fun x => by simp [hz x, abs_nonneg]⟩
  push Not at hz
  obtain ⟨x, hx⟩ := hz
  let M := |g b|
  have hM : 0 < M := (abs_pos.mpr hx).trans_le (hb x)
  let I := Ioc (0 : F) M
  let q (t : F) := if t⁻¹ ∈ I then (a (t⁻¹))⁻¹ else 0
  obtain ⟨N, hN, L, hL⟩ := hp q (definableReciprocalExtension a M had fun r hr => (hap r hr).1)
  let T := max L (max 1 M⁻¹) + 1
  have hT : 0 < T := by
    have ht : (1 : F) ≤ max L (max 1 M⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
    exact zero_lt_one.trans_le (ht.trans (le_add_of_nonneg_right zero_le_one))
  have hTL : L < T := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hTM : M⁻¹ ≤ T := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  let r₀ := T⁻¹
  have hr₀ : r₀ ∈ I := by
    refine ⟨inv_pos.mpr hT, ?_⟩
    simpa only [inv_inv] using (inv_le_inv₀ hT (inv_pos.mpr hM)).mpr hTM
  have ha₀ := (hap r₀ hr₀).1
  let C := max (1 : F) (M ^ N / a r₀)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨N, C, hN, zero_lt_one.trans_le hC, ?_⟩
  intro y
  by_cases hy : g y = 0
  · rw [hy, abs_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hN)]
    exact mul_nonneg (zero_le_one.trans hC) (abs_nonneg _)
  let r := |g y|
  have hr : r ∈ I := ⟨abs_pos.mpr hy, hb y⟩
  have hary : a r ≤ |f y| := hac y hy
  by_cases hsmall : r < r₀
  · have ht : T < r⁻¹ := by
      simpa only [r₀, inv_inv] using (inv_lt_inv₀ hr₀.1 hr.1).mpr hsmall
    have hq := hL r⁻¹ (hTL.trans ht)
    have hqi : (r⁻¹)⁻¹ ∈ I := by simpa using hr
    have hapr := (hap r hr).1
    have hInv : (a r)⁻¹ ≤ (r ^ N)⁻¹ := by
      simpa only [q, ite_eq_left hqi, inv_inv, abs_of_pos (inv_pos.mpr hapr), inv_pow] using hq
    calc
      r ^ N ≤ a r := (inv_le_inv₀ hapr (pow_pos hr.1 _)).mp hInv
      _ ≤ |f y| := hary
      _ ≤ C * |f y| := le_mul_of_one_le_left (abs_nonneg _) hC
  · have hlarge := le_of_not_gt hsmall
    have ha₀y := (ham hr₀ hr hlarge).trans hary
    have hMC : M ^ N ≤ C * a r₀ := (div_le_iff₀ ha₀).mp (le_max_right _ _)
    calc
      r ^ N ≤ M ^ N := pow_le_pow_left₀ hr.1.le hr.2 _
      _ ≤ C * a r₀ := hMC
      _ ≤ C * |f y| := mul_le_mul_of_nonneg_left ha₀y (zero_le_one.trans hC)

end JointGeometry.GEO13
