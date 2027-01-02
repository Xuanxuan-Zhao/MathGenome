import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_04

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open Geometry Forms Spin Kahler C0504 Function
namespace Total
variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {q n r : ℕ} {a b x : M}

def antiSpace {V B : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] [Module ℂ B] [SMulCommClass ℝ ℂ B]
    (J : V → V) (k : ℕ) : Submodule ℂ (AlternatingMap ℝ V B (Fin k)) where
  carrier := {u | ∀ v i, u (update v i (J (v i))) = (-Complex.I) • u v}
  zero_mem' := by intro v i; simp
  add_mem' := by intro u w hu hw v i; simp [hu v i, hw v i, smul_add]
  smul_mem' := by
    intro c u hu v i
    simp only [AlternatingMap.smul_apply, hu v i]
    exact smul_comm _ _ _
abbrev Fiber (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (q : ℕ) (x : M) :=
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  antiSpace (B := W.fiber x) (complexStructure A x) q

abbrev SumFiber (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (x : M) :=
  ∀ j : Fin (A.n+1), ↥(Fiber A W j.val x)

def component (q : ℕ) (x : M) (u : SumFiber A W x) : Alt ℂ (W.fiber x) x q :=
  if h : q < A.n+1 then (u ⟨q,h⟩).val else 0

def smoothOn (U : Set M) (u : BundleForm W q) : Prop :=
  ∀ V, IsOpen V → V ⊆ U → ∀ X : Fin q → TangentField M,
    (∀ i, VectorFieldOn M V (X i)) → W.SectionOn V (fun y => u y (fun i => X i y))

def pair (h : W.Metric) (x : M) (b : Frame M x) (u v : SumFiber A W x) : ℂ :=
  ∑ j : Fin (A.n+1), (j.val.factorial : ℂ)⁻¹ *
    ∑ t : Fin j.val → Fin M.dim, h.h x ((u j).val (b ∘ t)) ((v j).val (b ∘ t))

def create (g : RiemannianMetric M) (x : M) (p : Tangent M x) (u : SumFiber A W x) :
    (k : ℕ) → (Fin k → Tangent M x) → W.fiber x
  | 0, _ => 0
  | k+1, v => ∑ i : Fin (k+1), ((-1 : ℂ)^i.val *
      (((g.g x p (v i) : ℂ) + Complex.I * g.g x p (complexStructure A x (v i))) / 2)) •
      (@id (W.fiber x) (component k x u (i.removeNth v)))
end Total

open Total
variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {g : RiemannianMetric M} {h : W.Metric} {D : W.Connection}

structure CanonicalExterior (A : ComplexAtlas M) (g : RiemannianMetric M)
    {W : SmoothBundle M ℂ} (h : W.Metric) (D : W.Connection) where
  E : SmoothBundle M ℂ
  K : CliffordModule g E
  G : Grading K
  identify : ∀ x, E.fiber x ≃ₗ[ℂ] SumFiber A W x
  section_iff : ∀ U, IsOpen U → ∀ s : Sec E, E.SectionOn U s ↔
    ∀ j : Fin (A.n+1), smoothOn U (q := j.val) (W := W) (fun x => (identify x (s x) j).val)
  parity : ∀ x u j, identify x (G.gamma x u) j = (-1 : ℂ)^j.val • identify x u j
  metric : ∀ x b, orthonormal g x b → ∀ u v,
    K.h.h x u v = pair h x b (identify x u) (identify x v)
  connection : ∀ U, IsOpen U → ∀ s, E.SectionOn U s → ∀ x ∈ U, ∀ p q v,
    component q x (identify x (covD K.D s x p)) v =
      Direct.deriv g D (fun y => component q y (identify y (s y))) x p v
  action : ∀ x p u q v, component q x (identify x (K.c x p u)) v =
    root • (create g x p (identify x u) q v -
      (@id (W.fiber x) (component (q+1) x (identify x u) (Matrix.vecCons p v))))

def CanonicalExterior.part (T : CanonicalExterior A g h D) (q : ℕ) (s : Sec T.E) :
    BundleForm W q := fun x => component q x (T.identify x (s x))
namespace CanonicalExterior
variable (T : CanonicalExterior A g h D)

theorem part_fin (j : Fin (A.n+1)) (s : Sec T.E) (x : M) :
    T.part j.val s x = (T.identify x (s x) j).val := by
  simp only [part, component, dif_pos j.isLt]

theorem part_zero {q : ℕ} (hq : A.n < q) (s : Sec T.E) :
    T.part q s = 0 := by
  funext x
  simp only [part, component, dif_neg (show ¬q < A.n+1 by omega), Pi.zero_apply]

theorem part_anti (q : ℕ) (s : Sec T.E) : Direct.anti A (T.part q s) := by
  intro x v i
  by_cases hq : q < A.n+1
  · rw [show T.part q s x = _ from T.part_fin ⟨q,hq⟩ s x]
    exact (T.identify x (s x) ⟨q,hq⟩).property v i
  · rw [T.part_zero (by omega)]
    simp

theorem part_smooth {U : Set M} (ho : IsOpen U) {s : Sec T.E}
    (hs : T.E.SectionOn U s) (q : ℕ) : smoothOn U (T.part q s) := by
  by_cases hq : q < A.n+1
  · have e : T.part q s = fun x => (T.identify x (s x) ⟨q,hq⟩).val :=
      funext (T.part_fin ⟨q,hq⟩ s)
    rw [e]
    exact (T.section_iff U ho s).mp hs ⟨q,hq⟩
  · rw [T.part_zero (by omega)]
    intro V _ _ X _ a i
    simp only [Pi.zero_apply, AlternatingMap.zero_apply, map_zero]
    exact contMDiffOn_const

end CanonicalExterior


def exteriorResult : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W)
    (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
    Represents H D (fun a => form A (gramH H h a)) → Nonempty (CanonicalExterior A g h D)

end IndexGeometry.GEO12.D01_10
