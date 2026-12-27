import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TorusKernel
import Batteries.Tactic.OpenPrivate

open TopologicalSpace ExpandedFA.PartIV.Periodic
open JointAnalysis.AN07 JointAnalysis.AN07.TorusProductSpec

namespace JointAnalysis.AN11.D04_01
open private tensorLinear from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_05
open private joint from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TorusKernel
variable {a b d : ℕ}

-- Deleting a block of length zero preserves the coordinates and the open set.
private theorem transfer (e : d = b) (p : Space d → Space b)
    (hp : ∀ x (i : Fin b) (j : Fin d), i.val = j.val → p x i = x j)
    (W : Opens (Space d)) (V : Opens (Space b)) (hw : ∀ x, x ∈ W ↔ p x ∈ V)
    (L : DistributionSpace ℂ V) :
    ∃ K : DistributionSpace ℂ W, ∀ (g : TestSpace ℂ V) (h : TestSpace ℂ W),
      (∀ x, h x = g (p x)) → L g = K h := by
  subst d
  have pe : p = id := by
    funext x
    ext i
    exact hp x i i rfl
  subst p
  have w : W = V := SetLike.ext hw
  subst W
  exact ⟨L, fun g h he => congrArg L (TestFunction.ext he).symm⟩

private theorem pointTest (U : Opens (Space 0)) (hu : (0 : Space 0) ∈ U) :
    ∃ u : TestSpace ℂ U, ∀ f : TestSpace ℂ U, f = f 0 • u := by
  have all : ∀ x : Space 0, x ∈ U := fun x => (Subsingleton.elim (0 : Space 0) x) ▸ hu
  let u : TestSpace ℂ U :=
    ⟨fun _ => 1, contDiff_const, HasCompactSupport.of_compactSpace _, fun x _ => all x⟩
  refine ⟨u, fun f => TestFunction.ext fun x => ?_⟩
  change f x = f 0 * 1
  rw [mul_one, Subsingleton.elim x 0]

private theorem emptyTest (U : Opens (Space 0)) (hu : (0 : Space 0) ∉ U)
    (f : TestSpace ℂ U) : f = 0 := by
  apply TestFunction.ext
  intro x
  rw [Subsingleton.elim x 0]
  exact image_eq_zero_of_notMem_tsupport (fun hx => hu (f.tsupport_subset hx))

private theorem existsKernel (U : Opens (Space a)) (V : Opens (Space b))
    (B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ)
    (hl : ∀ g, Continuous fun f => B f g) (hr : ∀ f, Continuous (B f)) :
    ∃ K : DistributionSpace ℂ (productOpen U V), Expected.Represents (fun f g => B f g) K := by
  by_cases ha : a = 0
  · subst a
    by_cases hu : (0 : Space 0) ∈ U
    · obtain ⟨u, eu⟩ := pointTest U hu
      obtain ⟨K, hk⟩ := transfer (Nat.zero_add b) (fun x => (splitCoords 0 b x).2)
        (by
          intro x i j hij
          change x (Fin.natAdd 0 i) = x j
          exact congrArg x (Fin.ext (by simp [hij])))
        (productOpen U V) V (fun x => and_iff_right
          (show (splitCoords 0 b x).1 ∈ U by rw [Subsingleton.elim (splitCoords 0 b x).1 0]; exact hu))
        ⟨B u, hr u⟩
      refine ⟨K, fun f g h he => ?_⟩
      refine Eq.trans ?_ (hk (f 0 • g) h ?_)
      · change B f g = B u (f 0 • g)
        conv => lhs; rw [eu f, map_smul]
        rw [map_smul]
        rfl
      · intro x
        rw [he, Subsingleton.elim (splitCoords 0 b x).1 0]
        rfl
    · refine ⟨0, fun f g h _ => ?_⟩
      simp [emptyTest U hu f]
  by_cases hb : b = 0
  · subst b
    by_cases hv : (0 : Space 0) ∈ V
    · obtain ⟨v, ev⟩ := pointTest V hv
      obtain ⟨K, hk⟩ := transfer (Nat.add_zero a) (fun x => (splitCoords a 0 x).1)
        (by
          intro x i j hij
          change x (Fin.castAdd 0 i) = x j
          exact congrArg x (Fin.ext hij))
        (productOpen U V) U (fun x => and_iff_left
          (show (splitCoords a 0 x).2 ∈ V by rw [Subsingleton.elim (splitCoords a 0 x).2 0]; exact hv))
        ⟨B.flip v, hl v⟩
      refine ⟨K, fun f g h he => ?_⟩
      refine Eq.trans ?_ (hk (g 0 • f) h ?_)
      · change B f g = B (g 0 • f) v
        conv => lhs; rw [ev g, map_smul]
        rw [map_smul]
        rfl
      · intro x
        rw [he, Subsingleton.elim (splitCoords a 0 x).2 0, mul_comm]
        rfl
    · refine ⟨0, fun f g h _ => ?_⟩
      simp [emptyTest V hv g]
  exact ((schwartzKernel a b (by omega) (by omega) U V).1 B |>.mp ⟨hl, hr⟩).exists

theorem euclidean : Spec.Euclidean := by
  intro a b U V
  have unique (B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ)
      (s : (∀ g, Continuous fun f => B f g) ∧ (∀ f, Continuous (B f))) :
      ∃! K : DistributionSpace ℂ (productOpen U V), Expected.Represents (fun f g => B f g) K := by
    obtain ⟨K, hk⟩ := existsKernel U V B s.1 s.2
    exact ⟨K, hk, fun L hl => kernelUniqueness a b U V L K fun f g h e =>
      (hl f g h e).symm.trans (hk f g h e)⟩
  refine ⟨fun B => ⟨unique B, ?_⟩, ?_, ?_⟩
  · rintro ⟨K, hk, _⟩
    have eq : ∀ f g, B f g = kernelOperator K f g :=
      fun f g => hk f g (productTest f g) (fun _ => rfl)
    have s := operatorSeparate a b U V (kernelOperator K)
    exact ⟨fun g => (s.1 g).congr fun f => (eq f g).symm,
      fun f => (s.2 f).congr fun g => (eq f g).symm⟩
  · intro A
    exact unique ((ContinuousLinearMap.coeLM ℂ).comp A.toLinearMap) (operatorSeparate a b U V A)
  · intro K
    refine ⟨kernelOperator K, fun f g h e => ?_, fun A ha => ?_⟩
    · rw [show h = productTest f g from TestFunction.ext e]; rfl
    · exact ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g =>
        ha f g (productTest f g) (fun _ => rfl)

private theorem transferTorus (e : d = b) (p : Torus d → Torus b)
    (hp : ∀ x (i : Fin b) (j : Fin d), i.val = j.val → p x i = x j)
    (L : TorusDistribution ℂ b) :
    ∃ K : TorusDistribution ℂ d, ∀ (g : Smooth ℂ b) (h : Smooth ℂ d),
      (∀ x, h.val x = g.val (p x)) → L g = K h := by
  subst d
  have pe : p = id := funext fun x => funext fun i => hp x i i rfl
  subst p
  exact ⟨L, fun g h he => congrArg L (Subtype.ext (funext he)).symm⟩

private theorem torusExists (B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ)
    (s : (∀ g, Continuous fun f => B f g) ∧ (∀ f, Continuous (B f))) :
    ∃ K : TorusDistribution ℂ (a+b), ∀ f g, B f g = K (tensor f g) := by
  let u : Smooth ℂ 0 := ⟨fun _ => 1, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ExpandedFA.Distributions.Domain 0 => (1 : ℂ))
    exact contDiff_const⟩
  have eu : ∀ f : Smooth ℂ 0, f = f.val 0 • u := by
    intro f
    apply Subtype.ext
    funext x
    change f.val x = f.val 0 * 1
    rw [mul_one, Subsingleton.elim x 0]
  by_cases ha : a = 0
  · subst a
    obtain ⟨K, hk⟩ := transferTorus (Nat.zero_add b) (fun x => (blocks 0 b _ x).2)
      (by
        intro x i j hij
        change x (Fin.natAdd 0 i) = x j
        exact congrArg x (Fin.ext (by simp [hij]))) ⟨B u, s.2 u⟩
    refine ⟨K, fun f g => Eq.trans ?_ (hk (f.val 0 • g) (tensor f g) ?_)⟩
    · change B f g = B u (f.val 0 • g)
      conv => lhs; rw [eu f, map_smul]
      rw [map_smul]
      rfl
    · intro x
      change f.val (blocks 0 b _ x).1 * _ = f.val 0 * g.val (blocks 0 b _ x).2
      rw [Subsingleton.elim (blocks 0 b _ x).1 0]
  by_cases hb : b = 0
  · subst b
    obtain ⟨K, hk⟩ := transferTorus (Nat.add_zero a) (fun x => (blocks a 0 _ x).1)
      (by
        intro x i j hij
        exact congrArg x (show Fin.castAdd 0 i = j from Fin.ext hij)) ⟨B.flip u, s.1 u⟩
    refine ⟨K, fun f g => Eq.trans ?_ (hk (g.val 0 • f) (tensor f g) ?_)⟩
    · change B f g = B (g.val 0 • f) u
      conv => lhs; rw [eu g, map_smul]
      rw [map_smul]
      rfl
    · intro x
      change f.val (blocks a 0 _ x).1 * g.val (blocks a 0 _ x).2 = g.val 0 * _
      rw [Subsingleton.elim (blocks a 0 _ x).2 0, mul_comm]
  exact ((TorusKernel.forms a b (by omega) (by omega) B).1.mp s).exists

private theorem torusSeparate (A : Smooth ℂ a →L[ℂ] StrongDual ℂ (Smooth ℂ b)) :
    (∀ g, Continuous fun f => A f g) ∧ (∀ f, Continuous (A f)) :=
  ⟨fun g => (AN07.StrongDual.evaluation ℂ (Smooth ℂ b) g).comp A.continuous,
    fun f => (A f).continuous⟩

theorem forms : Spec.Forms := by
  intro a b B sep
  constructor
  · constructor
    · intro s
      obtain ⟨K, hk⟩ := torusExists B s
      refine ⟨K, hk, fun L hl => ?_⟩
      apply uniqueness
      funext n
      unfold distributionCoeff
      rw [TorusProduct.chars a b]
      exact (hl _ _).symm.trans (hk _ _)
    · rintro ⟨K, hk, _⟩
      have h : Continuous (fun z : Smooth ℂ a × Smooth ℂ b => B z.1 z.2) :=
        (K.continuous.comp (TorusProduct.joint a b)).congr fun z => (hk z.1 z.2).symm
      exact ⟨fun g => h.comp (continuous_id.prodMk continuous_const),
        fun f => h.comp (continuous_const.prodMk continuous_id)⟩
  · constructor
    · intro s
      let L : Smooth ℂ a →ₗ[ℂ] StrongDual ℂ (Smooth ℂ b) :=
        { toFun := fun f => ⟨B f, s.2 f⟩
          map_add' := fun f g => ContinuousLinearMap.coe_injective (map_add B f g)
          map_smul' := fun c f => ContinuousLinearMap.coe_injective (map_smul B c f) }
      have hc := ContinuousLinearMap.continuous_of_continuous_uncurry L (joint B s)
      exact ⟨⟨L, hc⟩, fun _ _ => rfl, fun A h =>
        ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => (h f g).symm⟩
    · rintro ⟨A, h, _⟩
      have s := torusSeparate A
      exact ⟨fun g => (s.1 g).congr fun f => (h f g).symm,
        fun f => (s.2 f).congr fun g => (h f g).symm⟩

theorem operators : Spec.Operators := by
  intro a b
  constructor
  · intro A
    exact (forms a b ((ContinuousLinearMap.coeLM ℂ).comp A.toLinearMap)).1.mp (torusSeparate A)
  · intro K
    let B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ := tensorLinear.compr₂ K.toLinearMap
    have h := K.continuous.comp (TorusProduct.joint a b)
    obtain ⟨A, ha, uniq⟩ := (forms a b B).2.mp
      ⟨fun g => h.comp (continuous_id.prodMk continuous_const),
       fun f => h.comp (continuous_const.prodMk continuous_id)⟩
    exact ⟨A, fun f g => (ha f g).symm, fun C hc => uniq C fun f g => (hc f g).symm⟩

end JointAnalysis.AN11.D04_01
