import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutCharts
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric SmoothManifolds.ModelData
open scoped Topology
namespace IndexGeometry.TOP08.NormalShearCharts
open CutCharts
open private straighten box chart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutCharts

variable {n : ℕ}
local notation "D" => (Fin (n+1) → ℝ)
local notation "j" => Fin.last n

private lemma shear (v : D) (p : D → ℝ) (hv : v ≠ 0) (hp : Continuous p)
    (shift : ∀ y t, p (y + (t : ℝ) • v) = p y + t) :
    ∃ (e : D ≃ₜ D) (m : (D × ℝ) →ᵃ[ℝ] D),
      (∀ y, m (y, p y) = e y) ∧ ∀ y, e y j = p y := by
  obtain ⟨L,hL⟩ := straighten v hv
  let t (y : D) := p y - L y j
  let u (z : D) := z j - p (L.symm z)
  let f (y : D) := L y + t y • (1 : D)
  let g (z : D) := L.symm z + u z • v
  have c := L.toLinearMap.continuous_of_finiteDimensional
  have d := L.symm.toLinearMap.continuous_of_finiteDimensional
  have hf : Continuous f := c.add ((hp.sub ((continuous_apply j).comp c)).smul continuous_const)
  have hg : Continuous g := d.add (((continuous_apply j).sub (hp.comp d)).smul continuous_const)
  have fj (y : D) : f y j = p y := by simp [f,t]
  have gf : Function.LeftInverse g f := by
    intro y
    have back : L.symm (f y) = y + t y • v := by
      have h : L.symm 1 = v := L.symm_apply_eq.mpr hL.symm
      unfold f
      rw [map_add, L.symm_apply_apply, map_smul, h]
    unfold g u
    rw [back, fj, shift, show p y - (p y + t y) = -t y by ring, neg_smul]
    abel
  have fg : Function.RightInverse g f := by
    intro z
    have forward : L (g z) = z + u z • (1 : D) := by
      unfold g
      rw [map_add, L.apply_symm_apply, map_smul, hL]
    have cancel : t (g z) = -u z := by
      unfold t
      rw [forward, show p (g z) = p (L.symm z) + u z from shift _ _]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      unfold u
      ring
    unfold f
    rw [forward, cancel, neg_smul]
    abel
  let e : D ≃ₜ D := ⟨⟨f,g,gf,fg⟩,hf,hg⟩
  let A := L.toLinearMap.comp (LinearMap.fst ℝ D ℝ)
  let b := LinearMap.snd ℝ D ℝ - (LinearMap.proj j : D →ₗ[ℝ] ℝ).comp A
  exact ⟨e, (A + b.smulRight (1 : D)).toAffineMap, fun _ => rfl, fj⟩

theorem exists_chart :
  ∀ {n : ℕ} {Y : Set (Fin (n+1) → ℝ)} (x : ↥Y)
    (v : Fin (n+1) → ℝ) (p : (Fin (n+1) → ℝ) → ℝ),
    v ≠ 0 → Continuous p →
    (∀ y t, p (y + (t : ℝ) • v) = p y + t) →
    (∀ᶠ y in 𝓝 x.val, y ∈ Y ↔ 0 ≤ p y) →
    ∃ (a : ModelChart (n+1) .halfSpace ↥Y)
      (G : Set ((Fin (n+1) → ℝ) →ᵃ[ℝ] ℝ))
      (m : ((Fin (n+1) → ℝ) × ℝ) →ᵃ[ℝ] (Fin (n+1) → ℝ)),
      x ∈ a.source ∧ G.Finite ∧
      (∀ z : ↥Y, z ∈ a.source ↔ ∀ g ∈ G, 0 < g z.val) ∧
      Function.Injective (fun y => m (y, p y)) ∧
      (∀ z ∈ a.source, m (z.val, p z.val) = (a z).val) ∧
      ∀ z ∈ a.source, (a z).val ∉ interior (modelSet (n+1) .halfSpace) ↔
        z.val ∈ frontier Y := by
  intro n Y x v p hv hp shift localY
  obtain ⟨e,m,hm,last⟩ := shear v p hv hp shift
  obtain ⟨r,hr,sub⟩ := Metric.eventually_nhds_iff.mp localY
  let H := modelSet (n+1) .halfSpace
  have agree (y : Fin (n+1) → ℝ) (hy : y ∈ ball x.val r) : e y ∈ H ↔ y ∈ Y := by
    change 0 ≤ e y (Fin.last n) ↔ _
    rw [last]
    exact (sub hy).symm
  obtain ⟨a,ha,he⟩ := chart (B := H) x e e.symm e.continuous e.symm.continuous
    (ball x.val r) univ isOpen_ball isOpen_univ (mem_ball_self hr)
    (fun y hy => ⟨e.symm_apply_apply y, mem_univ _, agree y hy⟩)
    (fun z _ _ => e.apply_symm_apply z)
  obtain ⟨G,hG,_,tests⟩ := box x.val hr
  let diag := (AffineMap.id ℝ (Fin (n+1) → ℝ)).prod (AffineMap.id ℝ (Fin (n+1) → ℝ))
  refine ⟨a, (fun g => g.comp diag) '' G, m, ?_, hG.image _, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    exact mem_ball_self hr
  · intro z
    rw [ha, forall_mem_image]
    exact (tests (z.val,z.val)).symm
  · intro y z h
    apply e.injective
    rw [← hm, ← hm]
    exact h
  · intro z hz
    exact (hm _).trans (he z hz).symm
  · intro z hz
    rw [he z hz]
    rw [ha] at hz
    have nb : ball x.val r ∈ 𝓝 z.val := isOpen_ball.mem_nhds hz
    have eq : e z.val ∈ interior H ↔ z.val ∈ interior Y := by
      change z.val ∈ e ⁻¹' interior H ↔ _
      rw [e.preimage_interior, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
      constructor
      · intro h
        exact Filter.mem_of_superset (Filter.inter_mem nb h) fun y hy => (agree y hy.1).mp hy.2
      · intro h
        exact Filter.mem_of_superset (Filter.inter_mem nb h) fun y hy => (agree y hy.1).mpr hy.2
    exact (not_congr eq).trans (and_iff_right (subset_closure z.property)).symm

end IndexGeometry.TOP08.NormalShearCharts
