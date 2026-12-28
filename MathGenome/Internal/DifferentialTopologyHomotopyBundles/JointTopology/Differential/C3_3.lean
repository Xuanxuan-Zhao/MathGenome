import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
import MathGenome.Internal.MultivariableAnalysis.D04.C05.Morse
import MathGenome.Internal.MultivariableAnalysis.D04.C05.MorseIndex

namespace JointTopology.LocalMorse
open SmoothManifolds MorseData Filter Topology Set
open scoped ContDiff
noncomputable section
universe u

theorem hessian : LocalMorseContracts.hessian.{u} :=
  ⟨Hessian.chartExists, Hessian.change, Hessian.symmetric, Hessian.intrinsic, Hessian.isolated⟩

variable {n : ℕ}
private abbrev coord (n : ℕ) : D04.E n ≃L[ℝ] Euclidean n :=
  (D04.coordinates n).toContinuousLinearEquiv

private lemma indices (H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ)
    (Q : QuadraticForm ℝ (Euclidean n)) (eq : ∀ v, Q v = H v v) :
    sigNeg Q = negativeIndex H := by
  have A := Morse.negativeIndex_isGreatest H
  have B := sigNeg_isGreatest Q
  apply le_antisymm
  · obtain ⟨V,hV,h⟩ := B.1
    apply A.2
    refine ⟨V,hV,?_⟩
    intro v hv hn
    rw [← eq, ← neg_pos]
    exact h ⟨v,hv⟩ (fun e => hn (congrArg Subtype.val e))
  · obtain ⟨V,hV,h⟩ := A.1
    apply B.2
    refine ⟨V,hV,?_⟩
    intro v hv
    change 0 < -Q v.val
    rw [neg_pos, eq]
    exact h _ v.property (fun e => hv (Subtype.ext e))

private lemma count (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) (hd : A.det ≠ 0) :
    sigPos A.toQuadraticForm' + sigNeg A.toQuadraticForm' = n := by
  obtain ⟨_,w,hw,_,_,hp,hq⟩ := D04.Morse.sign_diagonalization A hs hd
  have he : {i | w i < 0} = {i | 0 < w i}ᶜ := by
    ext i
    rcases hw i with h|h <;> simp [h]
  rw [hp,hq,he,ncard_add_ncard_compl]
  simp

private lemma applyMorse (U : Set (Euclidean n)) (g : Euclidean n → ℝ) (z : Euclidean n)
    (ho : IsOpen U) (hz : z ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hzero : fderiv ℝ g z = 0) (hn : IsNonsingular (chartHessian g z)) :
    ∃ l k, l + k = n ∧ negativeIndex (chartHessian g z) = k ∧
      Specs.D04.C05.Morse.NormalForm ∞ (coord n ⁻¹' U) (g ∘ coord n) ((coord n).symm z) l := by
  let e := coord n
  let a := e.symm z
  let f := g ∘ e
  let V := e ⁻¹' U
  have ea : e a = z := e.apply_symm_apply _
  have hv : IsOpen V := ho.preimage e.continuous
  have ha : a ∈ V := show e a ∈ U by rwa [ea]
  have sf : D04.SmoothOn V f := fun r => (D04.crOn_iff_contDiffOn r V f hv).mpr
    ((hg.of_le (by simp)).comp e.contDiff.contDiffOn (mapsTo_preimage _ _))
  have ht := D04.crOn_timesDifferentiableAt 2 V f hv (sf 2) a ha
  have grad : fderiv ℝ f =ᶠ[𝓝 a] fun x => (fderiv ℝ g (e x)).comp e.toContinuousLinearMap := by
    filter_upwards [hv.mem_nhds ha] with x hx
    exact (((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      e.toContinuousLinearMap.hasFDerivAt).fderiv
  have gz : D04.totalDerivative f a = 0 := by
    change fderiv ℝ f a = 0
    rw [grad.eq_of_nhds, ea, hzero]
    rfl
  have sg : ContDiffAt ℝ ∞ g (e a) := hg.contDiffAt (ho.mem_nhds ha)
  have D := ((((sg.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
    a e.toContinuousLinearMap.hasFDerivAt).clm_comp
      (hasFDerivAt_const e.toContinuousLinearMap a (𝕜 := ℝ))).congr_of_eventuallyEq grad
  let A := D04.hessian f a
  have eq (v w : Euclidean n) : dotProduct v (A.mulVec w) = chartHessian g z v w := by
    have h := D04.higherDifferential_two_hessian V f a ht (e.symm v) (e.symm w)
    change iteratedFDeriv ℝ 2 f a ![e.symm v,e.symm w] =
      dotProduct (e (e.symm v)) (A.mulVec (e (e.symm w))) at h
    rw [iteratedFDeriv_two_apply, D.fderiv] at h
    simpa [chartHessian,ea] using h.symm
  have hd : A.det ≠ 0 := by
    intro he
    obtain ⟨v,hv',hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    apply hv'
    apply hn
    intro w
    have sym := sg.isSymmSndFDerivAt (by simp)
    rw [ea] at sym
    rw [show chartHessian g z v w = chartHessian g z w v from sym v w, ← eq, hv0]
    simp
  have hi := indices (chartHessian g z) A.toQuadraticForm' (by
    intro v
    exact (D04.hessianQuadraticForm_apply f a (e.symm v)).trans (eq v v))
  have hs := D04.hessian_symmetric V f a ht
  have hc := count A hs hd
  exact ⟨_,_,hc,hi.symm,D04.Morse.morse_smooth V f a _ _ hv ha sf gz hs hd rfl rfl hc⟩

private def blocks (l k : ℕ) : Euclidean (l+k) ≃ₗ[ℝ] Euclidean k × Euclidean l where
  toFun x := (fun i => x (Fin.natAdd l i), fun i => x (Fin.castAdd k i))
  invFun y := Fin.append y.2 y.1
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv y := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma reorder (l k : ℕ) (h : l + k = n) :
    ∃ b : D04.E n ≃L[ℝ] Euclidean k × Euclidean l, ∀ y,
      Specs.D04.C05.Morse.standardQuadratic l y = quadraticModel (b y).1 (b y).2 := by
  subst n
  refine ⟨(coord _).trans (blocks l k).toContinuousLinearEquiv, ?_⟩
  intro y
  unfold Specs.D04.C05.Morse.standardQuadratic
  rw [Fin.sum_univ_add, Fin.sum_univ_add (fun i : Fin (l+k) => if l ≤ i.val then (y i)^2 else 0)]
  change _ = -(∑ i : Fin k, y (Fin.natAdd l i) ^ 2) + ∑ i : Fin l, y (Fin.castAdd k i) ^ 2
  simp [Nat.not_le_of_gt, sub_eq_add_neg, add_comm]

private lemma ambient {a : ModelKind} (x : ModelSpace n a)
    (hx : x.val ∉ BoundaryData.modelFace n a) :
    ModelData.modelSet n a ∈ 𝓝 x.val := by
  cases a with
  | euclidean => exact univ_mem
  | halfSpace =>
    cases n with
    | zero => exact univ_mem
    | succ m =>
      have h : 0 < x.val (Fin.last m) := lt_of_le_of_ne x.property (Ne.symm hx)
      exact mem_of_superset ((isOpen_lt continuous_const (continuous_apply (Fin.last m))).mem_nhds h)
        (fun y hi => show 0 ≤ y (Fin.last m) from le_of_lt hi)

private lemma shrink {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (c : ModelChart n a M) (p : M) (hp : p ∈ c.source)
    (hi : (c p).val ∉ BoundaryData.modelFace n a)
    (g : Euclidean n → ℝ) (f : M → ℝ) (he : (fun q => g (c q).val) =ᶠ[𝓝 p] f) :
    ∃ W : Set (Euclidean n), IsOpen W ∧ (c p).val ∈ W ∧ W ⊆ Subtype.val '' c.target ∧
      ∀ q ∈ c.source, (c q).val ∈ W → g (c q).val = f q := by
  obtain ⟨V,hs,ho,hm⟩ := mem_nhds_iff.mp he
  obtain ⟨T,hT,eq⟩ := isOpen_induced_iff.mp (c.symm.isOpen_inter_preimage ho)
  have ht : (c p).val ∈ T := by
    change c p ∈ Subtype.val ⁻¹' T
    rw [eq]
    exact ⟨c.map_source hp, show c.symm (c p) ∈ V by rwa [c.left_inv hp]⟩
  refine ⟨T ∩ interior (ModelData.modelSet n a), hT.inter isOpen_interior,
    ⟨ht, mem_interior_iff_mem_nhds.mpr (ambient _ hi)⟩, ?_, ?_⟩
  · rintro z ⟨hz,hz'⟩
    let y : ModelSpace n a := ⟨z, interior_subset hz'⟩
    have hy : y ∈ Subtype.val ⁻¹' T := hz
    rw [eq] at hy
    exact ⟨y,hy.1,rfl⟩
  · intro q hq h
    have hy : c q ∈ Subtype.val ⁻¹' T := h.1
    rw [eq] at hy
    apply hs
    simpa [c.left_inv hq] using (show c.symm (c q) ∈ V from hy.2)

theorem normalForm : LocalMorseContracts.normalForm.{u} := by
  rintro n a M _ S f p ⟨c,g,H,⟨hc,rfl⟩,hn⟩ hi
  obtain ⟨⟨hC,hp,U,ho,hz,hg,he⟩,hzero⟩ := id hc
  obtain ⟨W,hw,hwz,hwt,hwf⟩ := shrink c p hp (fun h => hi ⟨c,hC,hp,h⟩) g f he
  obtain ⟨l,k,hd,hi',X,Y,χ,ψ,hX,hY,hx,_,hsub,hbij,hmap,hl,hr,hχ,_,sχ,sψ,hform⟩ :=
    applyMorse (U ∩ W) g (c p).val (ho.inter hw) ⟨hz,hwz⟩
      (hg.mono inter_subset_left) hzero hn
  obtain ⟨b,hb⟩ := reorder l k hd
  let e := coord n
  refine ⟨k,l,⟨c,g,_,⟨hc,rfl⟩,hi'⟩,(Nat.add_comm _ _).trans hd,c,hC,hp,
    e.symm ⁻¹' X,b.symm ⁻¹' Y,b ∘ χ ∘ e.symm,e ∘ ψ ∘ b.symm,
    hX.preimage e.symm.continuous,hY.preimage b.symm.continuous,hx,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz'
    have hw' : e (e.symm z) ∈ W := (hsub hz').2
    exact hwt (by simpa using hw')
  · intro z hz'
    change b.symm (b (χ (e.symm z))) ∈ Y
    rw [b.symm_apply_apply]
    exact hbij.mapsTo hz'
  · intro y hy
    change e.symm (e (ψ (b.symm y))) ∈ X
    rw [e.symm_apply_apply]
    exact hmap hy
  · intro z hz'
    simp only [Function.comp_apply, b.symm_apply_apply, show ψ (χ (e.symm z)) = e.symm z from hl hz',
      e.apply_symm_apply]
  · intro y hy
    simp only [Function.comp_apply, e.symm_apply_apply, show χ (ψ (b.symm y)) = b.symm y from hr hy,
      b.apply_symm_apply]
  · exact b.contDiff.comp_contDiffOn (sχ.comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  · exact e.contDiff.comp_contDiffOn (sψ.comp b.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  · simp only [Function.comp_apply, e, hχ, map_zero]
  · intro q hq hq'
    let x := e.symm (c q).val
    have hx' : x ∈ X := hq'
    have hw' : e x ∈ W := (hsub hx').2
    have hh := hform (χ x) (hbij.mapsTo hx')
    rw [hl hx', hb] at hh
    change g (e x) = g (c p).val + quadraticModel (b (χ x)).1 (b (χ x)).2 at hh
    have ex : e x = (c q).val := e.apply_symm_apply _
    rw [ex] at hw' hh
    rw [hwf q hq hw', he.eq_of_nhds] at hh
    exact hh

end
end JointTopology.LocalMorse
