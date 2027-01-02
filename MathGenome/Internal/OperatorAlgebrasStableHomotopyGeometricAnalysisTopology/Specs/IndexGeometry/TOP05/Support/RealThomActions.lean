import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Convolution

noncomputable section
open JointTopology.Bundles.Frames
open scoped RealInnerProductSpace
namespace IndexGeometry.TOP05.RealThomActions
open OrthogonalSpec ConvolutionSpec ThomLevels ThomRingSpec

private def liftIso {a b : ℕ} (f : V a → V b)
    (h : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫) : J a b :=
  OnePoint.some ⟨(show V a →ₗ[ℝ] V b from {
    toFun := f
    map_add' := by
      intro x y
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h]
      ring
    map_smul' := by
      intro r x
      change f (r • x) = r • f x
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h]
      ring }).isometryOfInner h, 0, by simp⟩

private theorem parts {a b : ℕ} (x y : V (a+b)) :
    ⟪(split a b x).ofLp.1,(split a b y).ofLp.1⟫ +
    ⟪(split a b x).ofLp.2,(split a b y).ofLp.2⟫ = ⟪x,y⟫ := by
  rw [← WithLp.prod_inner_apply, LinearIsometryEquiv.inner_map_map]

def swapBlocks (a b : ℕ) : J (a+b) (b+a) :=
  liftIso (fun x => joinV (split a b x).ofLp.2 (split a b x).ofLp.1) (by
    intro x y
    unfold joinV
    rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply, add_comm]
    exact parts x y)

def associateBlocks (a b c : ℕ) : J (a+(b+c)) (a+b+c) :=
  liftIso (fun x => let p := (split a (b+c) x).ofLp
                    let q := (split b c p.2).ofLp
                    joinV (joinV p.1 q.1) q.2) (by
    intro x y
    simp only [joinV, LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply,
      WithLp.ofLp_toLp, add_assoc, parts])

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame ℝ r N × Std ℝ r → T r N} {A : Tower ℝ T ev}

structure Action (R : ThomRingSpec.Ring A) where
  act : ∀ {m n}, J m n → A.level m → A.level n
  valid : IsSpectrum ⟨A.level,act⟩
  natural : ∀ {a b c d} (i : J a c) (j : J b d) x y,
    R.mul c d (act i x) (act j y) = act (directSum i j) (R.mul a b x y)
  flip : ∀ a b x, act (swapBlocks a b) x = R.act finAddFlip x
  reassoc : ∀ a b c x, act (associateBlocks a b c) x = R.act (finCongr (Nat.add_assoc a b c).symm) x
  insert : ∀ n r x, act (OnePoint.some (standard n r)) x = shift R n r x

def Result : Prop :=
  (∃ (B : Otower) (R : ThomRingSpec.Ring B),
    B.finiteReduction ∧ B.blocks ∧ comparison R ∧ Nonempty (Action R)) ∧
  (∃ (B : SOtower) (R : ThomRingSpec.Ring B),
    B.finiteReduction ∧ B.blocks ∧ comparison R ∧ Nonempty (Action R))

end IndexGeometry.TOP05.RealThomActions
