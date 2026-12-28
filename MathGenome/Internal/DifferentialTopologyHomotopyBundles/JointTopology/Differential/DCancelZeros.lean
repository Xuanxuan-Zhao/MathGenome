import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCancelZeros
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCancelFrame
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCancelDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCancelFill

namespace JointTopology.CancelZeros
open SmoothManifolds DoubleData BundleDefs Filter Topology Set
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    {B : NormalBundle S T f} {t : DetData.SmoothOrientation T}
    {σ τ : NormalSection B} {x : M} {s : ℝ}

theorem signOfAgreement (h : ∀ᶠ y in 𝓝 x, σ.val y = τ.val y)
    (hs : HasZeroSign B t σ x s) : HasZeroSign B t τ x s := by
  obtain ⟨D,L,p,e,⟨hz,hD,hg⟩,rest⟩ := hs
  refine ⟨D,L,p,e,⟨h.self_of_nhds.symm.trans hz,hD,?_⟩,rest⟩
  intro i hi j
  obtain ⟨g,hg',hv⟩ := hg i hi j
  refine ⟨g,hg'.trans (Germ.coe_eq.mpr ?_),hv⟩
  filter_upwards [h] with y hy
  rw [hy]

theorem signZero (hs : HasZeroSign B t σ x s) : σ.val x = 0 := by
  obtain ⟨_,_,_,_,⟨hz,_⟩,_⟩ := hs
  exact hz

theorem preserveSigns {a b : M}
    (hz : ∀ y, τ.val y = 0 ↔ σ.val y = 0 ∧ y ≠ a ∧ y ≠ b)
    (ha : ∀ y, σ.val y = 0 → y ≠ a → y ≠ b → ∀ᶠ z in 𝓝 y, τ.val z = σ.val z)
    (y : M) (ya : y ≠ a) (yb : y ≠ b) (q : ℝ) :
    HasZeroSign B t τ y q ↔ HasZeroSign B t σ y q := by
  constructor
  · intro h
    exact signOfAgreement (ha y ((hz y).mp (signZero h)).1 ya yb) h
  · intro h
    exact signOfAgreement ((ha y (signZero h) ya yb).mono fun _ e => e.symm) h

open CancelFrame (Patch radius region)

theorem gluePatch {U : Set M} (ho : IsOpen U) (hp : Patch σ U) :
    ∃ τ : NormalSection B, (∀ y ∈ U, τ.val y ≠ 0) ∧
      ∀ y ∉ U, ∀ᶠ z in 𝓝 y, τ.val z = σ.val z := by
  classical
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  obtain ⟨w,hw,hn,hc⟩ := hp
  let v := fun y => if y ∈ U then w y else σ.val y
  have away (y) (hy : y ∉ U) : ∀ᶠ z in 𝓝 y, v z = σ.val z := by
    filter_upwards [hc y hy] with z hz
    by_cases h : z ∈ U <;> simp [v,h,hz]
  refine ⟨⟨v,?_⟩,fun y hy => by change v y ≠ 0; simpa [v,hy] using hn y hy,away⟩
  intro i y hy
  let φ := fun (s : ∀ y, NormalFiber B y) y =>
    (B.quotient.bundle.trivialization i ⟨y, s y⟩).2
  suffices ∃ g : M → ModelData.Euclidean ((m+m)-m), g =ᶠ[𝓝 y] φ v ∧ ContinuousAt g y ∧
      ∀ c ∈ S.smoothStructure.val, y ∈ c.source →
      ∃ W : Set (ModelData.Euclidean m), IsOpen W ∧ (c y).val ∈ W ∧
        ∃ F : ModelData.Euclidean m → ModelData.Euclidean ((m+m)-m), ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
          (fun q => F (c q).val) =ᶠ[𝓝 y] g by
    obtain ⟨g,he,hg,hg'⟩ := this
    refine ⟨hg.congr he,fun c h1 h2 => ?_⟩
    obtain ⟨W,hW,hY,F,hF,H⟩ := hg' c h1 h2
    exact ⟨W,hW,hY,F,hF,H.trans he⟩
  by_cases h : y ∈ U
  · refine ⟨φ w,?_,hw i y ⟨hy,h⟩⟩
    filter_upwards [ho.mem_nhds h] with z hz
    simp [φ,v,hz]
  · refine ⟨φ σ.val,?_,σ.property i y hy⟩
    filter_upwards [away y h] with z hz
    simp only [φ,hz]

theorem regionOpen (c : ModelChart m .euclidean M) {h : M → M}
    (hh : IsDiffeomorphism S S h) (a : M) (r : ℝ) : IsOpen (region c h a r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy,hr⟩
  have hc : ContinuousAt h y := (hh.1 y).1
  have hd : Continuous (radius c a) :=
    (((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      continuous_subtype_val).dist continuous_const)
  exact inter_mem (hc.preimage_mem_nhds (c.open_source.mem_nhds hy))
    ((hd.continuousAt.comp (f := c ∘ h) ((c.continuousAt hy).comp hc)).preimage_mem_nhds
      (gt_mem_nhds hr))

/-- Cancellation on a single enclosed disk, before gluing to the exterior. -/
def diskProblem : Prop :=
  ∀ {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N},
    2 ≤ m → ∀ (B : NormalBundle S T f) (t : DetData.SmoothOrientation T)
    (σ : NormalSection B) (a b : M), a ≠ b → ∀ s : ℝ, HasZeroSign B t σ a s →
    HasZeroSign B t σ b (-s) →
    ∀ E : Manifold m .euclidean M, IsSmooth S E id → IsSmooth E S id →
    ∀ c ∈ E.smoothStructure.val, ∀ h : M → M, IsDiffeomorphism S S h →
    ∀ r : ℝ, 0 < r → h a = a → a ∈ c.source → h b ∈ c.source →
    radius c a (c (h b)) < r →
    (∀ z, radius c a z ≤ r → z ∈ c.target ∧
      ∀ x, σ.val x = 0 → x ≠ a → x ≠ b → h x ≠ c.symm z) →
    Patch σ (region c h a r)

set_option maxHeartbeats 650000 in
theorem cancelOfDisk (disk : diskProblem.{u}) : cancelType.{u} := by
  intro m k l M N _ _ _ S T f hS hm B t σ hfin a b hab s ha hb
  let A := {y | σ.val y = 0 ∧ y ≠ a ∧ y ≠ b}
  have hA : A.Finite := hfin.subset fun _ h => h.1
  obtain ⟨E,hSE,hES,c,hc,h,hh,r,hr,hfix,hac,hbc,hbr,havoid⟩ :=
    MovePoints.enclosingBall S hS.2 hm A hA a (fun e => e.2.1 rfl)
      b (fun e => e.2.2 rfl) hab
  have avoid : ∀ z, radius c a z ≤ r → z ∈ c.target ∧
      ∀ x, σ.val x = 0 → x ≠ a → x ≠ b → h x ≠ c.symm z :=
    fun z hz => ⟨(havoid z hz).1,fun x hx h1 h2 => (havoid z hz).2 x ⟨hx,h1,h2⟩⟩
  obtain ⟨τ,hn,he⟩ := gluePatch (regionOpen c hh a r)
    (disk hm B t σ a b hab s ha hb E hSE hES c hc h hh r hr hfix hac hbc hbr avoid)
  have outside (x) (hx : σ.val x = 0) (h1 : x ≠ a) (h2 : x ≠ b) :
      x ∉ region c h a r :=
    fun hx' => (avoid _ hx'.2.le).2 x hx h1 h2 (c.left_inv hx'.1).symm
  have hin : a ∈ region c h a r := by
    change h a ∈ c.source ∧ radius c a (c (h a)) < r
    rw [hfix]
    exact ⟨hac,by simpa [radius] using hr⟩
  have hz : ∀ x, τ.val x = 0 ↔ σ.val x = 0 ∧ x ≠ a ∧ x ≠ b := by
    intro x
    constructor
    · intro hx
      have ho : x ∉ region c h a r := fun H => hn x H hx
      exact ⟨(he x ho).self_of_nhds.symm.trans hx,fun e => ho (e.symm ▸ hin),
        fun e => ho (e.symm ▸ (show b ∈ region c h a r from ⟨hbc,hbr⟩))⟩
    · rintro ⟨hx,h1,h2⟩
      exact (he x (outside x hx h1 h2)).self_of_nhds.trans hx
  exact ⟨E,hSE,hES,c,hc,h,hh,r,hr,hfix,hac,hbc,hbr,avoid,τ,hz,
    fun x H => he x (fun hx => H _ hx.2 (c.left_inv hx.1).symm),
    preserveSigns hz (fun x hx h1 h2 => he x (outside x hx h1 h2))⟩

open scoped ContDiff

/-- Enclose both regular zeros strictly inside a smaller sphere. Its
normalized map kills a nonzero integral class, so the filling can be
chosen smooth, nonvanishing and unchanged on an outer collar. -/
private theorem fillOpposite (hm : 2 ≤ m)
    (g : DiskSpec.E m → DiskSpec.E m) (p q : DiskSpec.E m)
    (hpq : p ≠ q) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (hs : ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ ∞ g x)
    (hz : ∀ x, ‖x‖ ≤ 1 → (g x = 0 ↔ x = p ∨ x = q))
    (bp : Function.Bijective (fderiv ℝ g p))
    (bq : Function.Bijective (fderiv ℝ g q))
    (hop : Real.sign (LinearMap.det (fderiv ℝ g p).toLinearMap) =
      -Real.sign (LinearMap.det (fderiv ℝ g q).toLinearMap)) :
    ∃ (G : DiskSpec.E m → DiskSpec.E m) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ x, ‖x‖ < 1 → ContDiffAt ℝ ∞ G x ∧ G x ≠ 0) ∧
      ∀ x, r < ‖x‖ → ‖x‖ < 1 → G x = g x := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ d =>
    have hd : 1 ≤ d := Nat.le_of_succ_le_succ hm
    obtain ⟨ρ,hρ,hρ1⟩ := exists_between (max_lt hp hq)
    have hpρ := (le_max_left _ _).trans_lt hρ
    have hqρ := (le_max_right _ _).trans_lt hρ
    have hρ0 := (norm_nonneg p).trans_lt hpρ
    have hn : ∀ x, ρ ≤ ‖x‖ → ‖x‖ ≤ 1 → g x ≠ 0 := by
      intro x hx hx1 he
      rcases (hz x hx1).mp he with rfl | rfl
      · exact hpρ.not_ge hx
      · exact hqρ.not_ge hx
    let A := (LinearEquiv.ofBijective (fderiv ℝ g p).toLinearMap bp).toContinuousLinearEquiv
    let B := (LinearEquiv.ofBijective (fderiv ℝ g q).toLinearMap bq).toContinuousLinearEquiv
    have hA : HasFDerivAt g A.toContinuousLinearMap p :=
      ((hs p hp.le).differentiableAt (by simp)).hasFDerivAt
    have hB : HasFDerivAt g B.toContinuousLinearMap q :=
      ((hs q hq.le).differentiableAt (by simp)).hasFDerivAt
    have bound : ∀ x ∈ Metric.closedBall (0 : DiskSpec.E (d+1)) 1, ‖x‖ ≤ 1 :=
      fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨f,hf,c,hc,he⟩ := CancelDegree.degree d hd g
      (fun x hx => hs x (bound x hx)) p q hpq (fun x hx => hz x (bound x hx))
      A B hA hB (by rw [LinearEquiv.coe_det, LinearEquiv.coe_det]; exact hop) ρ hρ0 hρ1 hpρ hqρ
    exact Differential.DCancelFill.fill d hd g ρ hρ0 hρ1 hs hn f hf c hc he

theorem cancelInDisk : diskProblem.{u} := by
  intro m k l M N _ _ S T f hm B t σ a b hab s ha hb E hSE hES c hc h hh r hr
    hfix hac hbc hbr avoid
  obtain ⟨g,p,q,hpq,hp,hq,hs,hz,bp,bq,hop,pull⟩ :=
    CancelFrame.frame hm B t σ a b hab s ha hb E hSE hES c hc h hh r hr
      hfix hac hbc hbr avoid
  obtain ⟨G,ρ,hρ,hρ1,hG,he⟩ := fillOpposite hm g p q hpq hp hq hs hz bp bq hop
  exact pull G (fun x hx => (hG x hx).1) (fun x hx => (hG x hx).2) ρ hρ hρ1 he

/-- Cancel a pair of opposite transverse normal zeros without changing the
immersion or the section germs at any other zero. -/
theorem cancel : cancelType.{u} := cancelOfDisk cancelInDisk

end JointTopology.CancelZeros
