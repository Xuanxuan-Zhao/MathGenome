import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BoundaryPush
noncomputable section
namespace IndexGeometry.TOP08.BoundaryPush
open Structures DualCells Set Metric SmoothManifolds.ModelData
open scoped Topology
open Classical
variable {M : PLManifold} {U : Set M}

private structure Patch (M : PLManifold) (U : Set M) where
  c : ModelChart M.dim M.kind M
  atlas : c ∈ M.data.atlas
  i : Fin M.dim
  model : modelSet M.dim M.kind = {v | 0 ≤ v i}
  a : Euclidean M.dim
  pos : 0 < a i
  R : ℝ
  hr : 0 < R
  fits : ∀ v : ModelSpace M.dim M.kind, dist v.val a ≤ R → v ∈ c.target ∧ c.symm v ∈ U

private lemma coord {n : ℕ} {k : SmoothManifolds.ModelKind} (v : Euclidean n)
    (h : v ∉ interior (modelSet n k)) : ∃ i : Fin n, modelSet n k = {w | 0 ≤ w i} := by
  cases k <;> cases n <;> first | exact ⟨Fin.last _, rfl⟩ | simp [modelSet, halfSpaceSet] at h

namespace Patch
variable (p : Patch M U)
private def D : Set M := {z | z ∈ p.c.source ∧ dist (p.c z).val p.a ≤ p.R}
private def N : Set M := {z | z ∈ p.c.source ∧ dist (p.c z).val p.a < p.R}

private lemma exists_patch {x : M} (hx : x ∈ bd M) (ho : IsOpen U) (hu : x ∈ U) :
    ∃ p : Patch M U, x ∈ p.N := by
  obtain ⟨c,hc,hs,hn⟩ := hx
  obtain ⟨i,hi⟩ := coord _ hn
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (c.isOpen_inter_preimage_symm ho) (c x)
    ⟨c.map_source hs, by simpa [c.left_inv hs]⟩
  let a : Euclidean M.dim := fun j => (c x).val j + r/4
  have ha : dist (c x).val a ≤ r/4 := by
    apply (dist_pi_le_iff (by positivity : 0 ≤ r/4)).mpr
    intro j
    simp only [a,Real.dist_eq,sub_add_cancel_left,abs_neg,abs_of_pos (by positivity : 0 < r/4)]
    linarith
  have h := (Set.ext_iff.mp hi _).mp (c x).property
  change 0 ≤ (c x).val i at h
  refine ⟨⟨c,hc,i,hi,a,by dsimp [a]; linarith,r/2,by positivity,?_⟩,hs,?_⟩
  · intro v hv
    apply hb
    change dist v.val (c x).val < r
    linarith [dist_triangle v.val a (c x).val,dist_comm a (c x).val]
  · change dist (c x).val a < r/2
    linarith

private lemma inside (v : Euclidean M.dim) :
    v ∈ interior (modelSet M.dim M.kind) ↔ 0 < v p.i := by
  rw [p.model]
  change v ∈ interior (Function.eval p.i ⁻¹' Ici (0 : ℝ)) ↔ _
  rw [← (isOpenMap_eval p.i).preimage_interior_eq_interior_preimage (continuous_apply _) ,
    interior_Ici]
  rfl

private lemma boundary {z : M} (hz : z ∈ p.c.source) :
    z ∈ bd M ↔ ¬ 0 < (p.c z).val p.i := by
  rw [← p.inside]
  exact ⟨fun h hi => FlagComparison.interior_image M isOpen_univ Subtype.val
    continuous_subtype_val Subtype.val_injective ⟨z,mem_univ _⟩ p.c hz hi h,
    fun h => ⟨p.c,p.atlas,hz,h⟩⟩

private lemma sub : p.N ⊆ p.D := fun _ h => ⟨h.1,h.2.le⟩
private lemma openN : IsOpen p.N :=
  p.c.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
private lemma subU : p.D ⊆ U := by
  intro z hz
  have h := (p.fits (p.c z) hz.2).2
  rwa [p.c.left_inv hz.1] at h

private lemma closedD : IsClosed p.D := by
  let : T2Space M := M.data.hausdorff
  have hc : IsClosed (modelSet M.dim M.kind) := by
    rw [p.model]
    exact isClosed_le continuous_const (continuous_apply _)
  let b : ModelSpace M.dim M.kind := ⟨p.a,by rw [p.model]; exact p.pos.le⟩
  have compact : IsCompact (closedBall b p.R) := hc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall p.a p.R)
  have h : closedBall b p.R ⊆ p.c.target := fun v hv => (p.fits v hv).1
  have e : p.D = p.c.symm '' closedBall b p.R := by
    ext z
    constructor
    · intro hz
      exact ⟨p.c z,hz.2,p.c.left_inv hz.1⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨p.c.map_target (h hv),by rw [p.c.right_inv (h hv)]; exact hv⟩
  rw [e]
  exact (compact.image_of_continuousOn (p.c.continuousOn_symm.mono h)).isClosed

-- Glue over the closed ball and the closed complement of its open interior.
private lemma glue (f : unitInterval → Euclidean M.dim → Euclidean M.dim)
    (hc : Continuous (Function.uncurry f))
    (h0 : ∀ v, f 0 v = v)
    (hs : ∀ t v, 0 ≤ v p.i → dist v p.a = p.R → f t v = v)
    (hf : ∀ t v, 0 ≤ v p.i → dist v p.a ≤ p.R →
      0 ≤ f t v p.i ∧ dist (f t v) p.a ≤ p.R) :
    ∃ G : C(unitInterval × M,M), (∀ z, G (0,z) = z) ∧
      (∀ t z, z ∉ p.D → G (t,z) = z) ∧
      ∀ t z, z ∈ p.D → G (t,z) ∈ p.c.source ∧ (p.c (G (t,z))).val = f t (p.c z).val := by
  let A : Set (unitInterval × M) := Prod.snd ⁻¹' p.D
  let B : Set (unitInterval × M) := Prod.snd ⁻¹' p.Nᶜ
  have H (q : unitInterval × M) (hq : q ∈ A) :=
    hf q.1 (p.c q.2).val (by
      exact (Set.ext_iff.mp p.model _).mp (p.c q.2).property) (show q.2 ∈ p.D from hq).2
  let g (q : unitInterval × M) : ModelSpace M.dim M.kind :=
    if h : q ∈ A then ⟨f q.1 (p.c q.2).val,(Set.ext_iff.mp p.model _).mpr (H q h).1⟩ else p.c q.2
  have ge (q) (h : q ∈ A) : (g q).val = f q.1 (p.c q.2).val := by simp [g,h]
  have gt : MapsTo g A p.c.target := by
    intro q h
    exact (p.fits (g q) (by rw [ge q h]; exact (H q h).2)).1
  let G (q : unitInterval × M) := if q ∈ A then p.c.symm (g q) else q.2
  have fixed (q) (h : q ∈ A) (he : f q.1 (p.c q.2).val = (p.c q.2).val) : G q = q.2 := by
    have e : g q = p.c q.2 := Subtype.ext ((ge q h).trans he)
    simp only [G,ite_eq_left h,e,p.c.left_inv (show q.2 ∈ p.D from h).1]
  have ca : ContinuousOn G A := by
    have cg : ContinuousOn g A := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      have cc : ContinuousOn (fun q : unitInterval × M => p.c q.2) A :=
        p.c.continuousOn.comp continuous_snd.continuousOn (fun _ h => (show _ ∈ p.D from h).1)
      exact (hc.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (continuous_subtype_val.comp_continuousOn cc))).congr (fun q h => ge q h)
    exact (p.c.continuousOn_symm.comp cg gt).congr fun q h => ite_eq_left h
  have cb : ContinuousOn G B := by
    apply continuous_snd.continuousOn.congr
    intro q h
    by_cases ha : q ∈ A
    · have hd : q.2 ∈ p.D := ha
      exact fixed q ha (hs _ _ ((Set.ext_iff.mp p.model _).mp (p.c q.2).property) (le_antisymm hd.2 (le_of_not_gt fun hl =>
        (show q.2 ∉ p.N from h) ⟨hd.1,hl⟩)))
    · exact ite_eq_right ha
  have e : A ∪ B = univ := eq_univ_of_forall fun q =>
    or_iff_not_imp_left.mpr fun h hn => h (p.sub hn)
  have c := ca.union_of_isClosed cb (p.closedD.preimage continuous_snd)
    (p.openN.isClosed_compl.preimage continuous_snd)
  rw [e,continuousOn_univ] at c
  refine ⟨⟨G,c⟩,fun z => ?_,fun t z h => ite_eq_right (show (t,z) ∉ A from h),fun t z h => ?_⟩
  · by_cases h : (0,z) ∈ A
    · exact fixed _ h (h0 _)
    · exact ite_eq_right h
  · change G (t,z) ∈ p.c.source ∧ (p.c (G (t,z))).val = _
    have ha : (t,z) ∈ A := h
    rw [show G (t,z) = p.c.symm (g (t,z)) from ite_eq_left ha,p.c.right_inv (gt ha)]
    exact ⟨p.c.map_target (gt ha),ge _ ha⟩

private lemma scaleDist (v : Euclidean M.dim) {b : ℝ} (hb : 0 ≤ b) :
    dist (p.a + b • (v - p.a)) p.a = b * dist v p.a := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,dist_eq_norm]

-- Interpolate the radial multiplier from one to k, keeping the entire segment in the patch.
private lemma radial (k : Euclidean M.dim → ℝ) (hc : Continuous k)
    (hs : ∀ v, 0 ≤ v p.i → dist v p.a = p.R → k v = 1)
    (hk : ∀ v, 0 ≤ v p.i → dist v p.a ≤ p.R →
      0 ≤ k v ∧ k v * dist v p.a ≤ p.R ∧ 0 ≤ p.a p.i + k v * (v p.i - p.a p.i)) :
    ∃ G : C(unitInterval × M,M), (∀ z, G (0,z) = z) ∧
      (∀ t z, z ∉ p.D → G (t,z) = z) ∧
      (∀ t z, z ∈ p.D → k (p.c z).val = 1 → G (t,z) = z) ∧
      ∀ z ∈ p.D, G (1,z) ∈ p.c.source ∧
        (p.c (G (1,z))).val = p.a + k (p.c z).val • ((p.c z).val - p.a) := by
  let f (t : unitInterval) (v : Euclidean M.dim) :=
    p.a + (1 - t.val + t.val * k v) • (v - p.a)
  have cf : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hf (t : unitInterval) (v : Euclidean M.dim) (hv : 0 ≤ v p.i) (hd : dist v p.a ≤ p.R) :
      0 ≤ f t v p.i ∧ dist (f t v) p.a ≤ p.R := by
    obtain ⟨h1,h2,h3⟩ := hk v hv hd
    have ht := t.property.1
    have hu := sub_nonneg.mpr t.property.2
    constructor
    · change 0 ≤ p.a p.i + (1 - t.val + t.val * k v) * (v p.i - p.a p.i)
      nlinarith only [mul_nonneg ht h3,mul_nonneg hu hv]
    · unfold f
      rw [p.scaleDist v (add_nonneg hu (mul_nonneg ht h1))]
      nlinarith only [mul_le_mul_of_nonneg_left hd hu,mul_le_mul_of_nonneg_left h2 ht]
  obtain ⟨G,h0,ho,he⟩ := p.glue f cf (by simp [f]) (by
    intro t v hv hd
    simp [f,hs v hv hd]) hf
  refine ⟨G,h0,ho,?_,?_⟩
  · intro t z hz h
    obtain ⟨hg,e⟩ := he t z hz
    apply p.c.injOn hg hz.1
    exact Subtype.ext (by rw [e]; simp [f,h])
  · intro z hz
    simpa [f] using he 1 z hz

private lemma nonneg (z : M) : 0 ≤ (p.c z).val p.i := by
  exact (Set.ext_iff.mp p.model _).mp (p.c z).property

end Patch

theorem avoid : avoidStatement := by
  intro M _ x hx U hu hux
  obtain ⟨p,hxN⟩ := Patch.exists_patch hx hu hux
  have hr := p.hr
  let k (v : Euclidean M.dim) := dist v p.a / p.R
  have hk (v : Euclidean M.dim) (hv : 0 ≤ v p.i) (hd : dist v p.a ≤ p.R) :
      0 ≤ k v ∧ k v * dist v p.a ≤ p.R ∧ 0 ≤ p.a p.i + k v * (v p.i - p.a p.i) := by
    have h : 0 ≤ k v := div_nonneg dist_nonneg hr.le
    have l : k v ≤ 1 := (div_le_one hr).mpr hd
    exact ⟨h,(mul_le_of_le_one_left dist_nonneg l).trans hd,by
      nlinarith only [mul_nonneg h hv,mul_nonneg (sub_nonneg.mpr l) p.pos.le]⟩
  obtain ⟨G,h0,ho,_,he⟩ := p.radial k (by unfold k; fun_prop)
    (fun v _ hd => by unfold k; rw [hd,div_self hr.ne']) hk
  refine ⟨G,h0,fun t z hz => ho t z (fun h => hz (p.subU h)),?_⟩
  intro z h
  have hz : z ∈ p.D := by
    by_contra hn
    rw [ho 1 z hn] at h
    exact hn (h.symm ▸ p.sub hxN)
  obtain ⟨_,e⟩ := he z hz
  rw [h] at e
  have hl : k (p.c z).val < 1 := by
    apply (div_lt_one hr).mpr
    apply lt_of_le_of_ne hz.2
    intro hd
    have heq : k (p.c z).val = 1 := by unfold k; rw [hd,div_self hr.ne']
    rw [heq,one_smul,show p.a + ((p.c z).val - p.a) = (p.c z).val by abel] at e
    have := hxN.2
    rw [e,hd] at this
    exact lt_irrefl _ this
  apply (p.boundary hxN.1).mp hx
  rw [e]
  change 0 < p.a p.i + k (p.c z).val * ((p.c z).val p.i - p.a p.i)
  nlinarith only [mul_pos (sub_pos.mpr hl) p.pos,
    mul_nonneg (hk _ (p.nonneg z) hz.2).1 (p.nonneg z)]

namespace Patch
variable (p : Patch M U)
-- At the reciprocal scale the first active constraint is the sphere or the model face.
-- The cutoff prevents division by zero at the center.
private def gauge (ε : ℝ) (v : Euclidean M.dim) :=
  max (max ε (dist v p.a / p.R)) (1 - v p.i / p.a p.i)

private lemma gauge_one {ε : ℝ} (he : ε ≤ 1) {v : Euclidean M.dim}
    (hv : 0 ≤ v p.i) (hd : dist v p.a ≤ p.R)
    (h : dist v p.a = p.R ∨ v p.i = 0) : p.gauge ε v = 1 := by
  unfold gauge
  have hr := p.hr
  apply le_antisymm
  · exact max_le (max_le he ((div_le_one hr).mpr hd))
      (sub_le_self _ (div_nonneg hv p.pos.le))
  · rcases h with e|e
    · exact le_max_of_le_left (le_max_of_le_right (by rw [e,div_self hr.ne']))
    · exact le_max_of_le_right (by simp [e])

private lemma estimates {ε : ℝ} (he : 0 < ε) (v : Euclidean M.dim) :
    0 ≤ (p.gauge ε v)⁻¹ ∧ (p.gauge ε v)⁻¹ * dist v p.a ≤ p.R ∧
    0 ≤ p.a p.i + (p.gauge ε v)⁻¹ * (v p.i - p.a p.i) := by
  have hg : 0 < p.gauge ε v := lt_max_of_lt_left (lt_max_of_lt_left he)
  have hd : dist v p.a / p.R ≤ p.gauge ε v := le_max_of_le_left (le_max_right _ _)
  have hl : 1 - v p.i / p.a p.i ≤ p.gauge ε v := le_max_right _ _
  refine ⟨(inv_pos.mpr hg).le,(inv_mul_le_iff₀ hg).mpr ((div_le_iff₀ p.hr).mp hd),?_⟩
  have h := (le_div_iff₀ p.pos).mp (show 1 - p.gauge ε v ≤ v p.i / p.a p.i by linarith)
  have l : -(p.a p.i) ≤ (p.gauge ε v)⁻¹ * (v p.i - p.a p.i) := (le_inv_mul_iff₀ hg).mpr (by linarith)
  linarith

private lemma cutoff (b : ModelSpace M.dim M.kind) (hb : b.val = p.a)
    (T : Set M) (ht : IsCompact T) (hy : p.c.symm b ∉ T) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ z ∈ T ∩ p.D, ε ≤ dist (p.c z).val p.a / p.R := by
  by_cases hn : (T ∩ p.D).Nonempty
  · have cc : ContinuousOn (fun z => dist (p.c z).val p.a / p.R) (T ∩ p.D) :=
      (show Continuous (fun v : ModelSpace M.dim M.kind => dist v.val p.a / p.R) by fun_prop).comp_continuousOn
        (p.c.continuousOn.mono (show T ∩ p.D ⊆ p.c.source from fun _ h => h.2.1))
    obtain ⟨z,hz,hm⟩ := (ht.inter_right p.closedD).exists_isMinOn hn cc
    have hne : (p.c z).val ≠ p.a := by
      intro h
      have e : p.c z = b := Subtype.ext (h.trans hb.symm)
      apply hy
      rw [← e,p.c.left_inv hz.2.1]
      exact hz.1
    exact ⟨_,div_pos (dist_pos.mpr hne) p.hr,(div_le_one p.hr).mpr hz.2.2,fun _ h => hm h⟩
  · exact ⟨1,one_pos,le_rfl,fun z hz => (hn ⟨z,hz⟩).elim⟩
end Patch

theorem expand : expandStatement := by
  intro M _ x hx U hu hux
  obtain ⟨p,hxN⟩ := Patch.exists_patch hx hu hux
  let b : ModelSpace M.dim M.kind := ⟨p.a,(Set.ext_iff.mp p.model _).mpr p.pos.le⟩
  obtain ⟨hb,hy⟩ := p.fits b (by change dist p.a p.a ≤ _; rw [dist_self]; exact p.hr.le)
  refine ⟨p.c.symm b,hy,?_,p.N,p.openN,hxN,p.sub.trans p.subU,?_⟩
  · rw [p.boundary (p.c.map_target hb),p.c.right_inv hb]
    exact not_not.mpr p.pos
  intro T ht hT
  obtain ⟨ε,he,h1,hl⟩ := p.cutoff b rfl T ht hT
  have hg (v) : 0 < p.gauge ε v := lt_max_of_lt_left (lt_max_of_lt_left he)
  have cg : Continuous (p.gauge ε) := by unfold Patch.gauge; fun_prop
  obtain ⟨G,h0,ho,hf,hg1⟩ := p.radial (fun v => (p.gauge ε v)⁻¹)
    (cg.inv₀ fun v => (hg v).ne') (fun v hv hd => by
      rw [p.gauge_one h1 hv hd.le (.inl hd),inv_one]) (fun v _ _ => p.estimates he v)
  refine ⟨G,h0,fun t z hz => ho t z (fun h => hz (p.subU h)),?_,?_⟩
  · intro t z hz
    by_cases hd : z ∈ p.D
    · apply hf t z hd
      have h := le_of_not_gt ((p.boundary hd.1).mp hz)
      rw [p.gauge_one h1 (p.nonneg z) hd.2 (.inr (le_antisymm h (p.nonneg z))),inv_one]
    · exact ho t z hd
  intro z hz
  by_cases hd : z ∈ p.D
  · obtain ⟨hs,e⟩ := hg1 z hd
    let v := (p.c z).val
    have h : p.gauge ε v = dist v p.a / p.R ∨ p.gauge ε v = 1 - v p.i / p.a p.i := by
      unfold Patch.gauge
      rw [max_eq_right (hl z ⟨hz,hd⟩)]
      exact max_choice _ _
    have hp := hg v
    rcases h with h|h
    · left
      intro hn
      have l := hn.2
      rw [e,p.scaleDist v (inv_pos.mpr hp).le, inv_mul_lt_iff₀ hp,h,
        div_mul_cancel₀ _ p.hr.ne'] at l
      exact lt_irrefl _ l
    · right
      rw [p.boundary hs,e]
      change ¬ 0 < p.a p.i + (p.gauge ε v)⁻¹ * (v p.i - p.a p.i)
      have eq : p.gauge ε v * p.a p.i = p.a p.i - v p.i := by
        rw [h,sub_mul,one_mul,div_mul_cancel₀ _ p.pos.ne']
      have l : (p.gauge ε v)⁻¹ * (v p.i - p.a p.i) ≤ -(p.a p.i) := (inv_mul_le_iff₀ hp).mpr (by linarith)
      linarith
  · left
    rw [ho 1 z hd]
    exact fun hn => hd (p.sub hn)

end IndexGeometry.TOP08.BoundaryPush
