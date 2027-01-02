import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ExteriorUnpack
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleAttachment

noncomputable section
namespace IndexGeometry.TOP08.ExteriorUnpack
open JointTopology HandleData SurgeryData SmoothManifolds Set Topology Filter
open Surgery.Radial SmoothHandle.Gluing
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q} {b : ℝ}
    (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X)

private abbrev Packed (k q : ℕ) := ((ℝ × (V k × V q)) × ℝ)

private theorem continuousPacked {n : ℕ} (W : Body.{0} n) (a : W.X → Packed k q)
    (plots : ∀ m (s : Set (ModelData.Euclidean m)) (p : s → W.X) (t : s),
      charts W.smooth s p t → ambient a s p t) : Continuous a := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 x
  have hz := c.map_source hx
  have h : charts W.smooth (ModelData.modelSet n W.kind) c.symm (c x) := by
    refine (DGlue.testChart W.smooth hc _ _ _ (c.map_target hz)).mpr
      ⟨c.symm.continuousAt hz,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    exact (c.open_target.eventually_mem hz).mono fun _ ht => congrArg Subtype.val (c.right_inv ht).symm
  apply ((ambientContinuous (plots _ _ _ _ h)).comp (c.continuousAt hx)).congr
  exact (c.open_source.eventually_mem hx).mono fun _ ht => congrArg a (c.left_inv ht)

private def good (k q : ℕ) (w : ℝ) : Set (Packed k q) :=
  {z | (z.1.2.1 ≠ 0 ∧ z.1.2.2 ≠ 0) ∧ z.2 ∈ Ioo (-w) w}

private theorem openGood (w : ℝ) : IsOpen (good k q w) :=
  ((isOpen_ne_fun (by fun_prop : Continuous (fun z : Packed k q => z.1.2.1)) continuous_const).inter
    (isOpen_ne_fun (by fun_prop : Continuous (fun z : Packed k q => z.1.2.2)) continuous_const)).inter
    (isOpen_Ioo.preimage continuous_snd)

private def decode (z : Packed k q) :=
  ((normalizeV z.1.2.1,normalizeV z.1.2.2),2*z.1.1-1,z.2)

private theorem smoothDecode (w : ℝ) : ContDiffOn ℝ ∞ (@decode k q) (good k q w) := by
  have u : ContDiffOn ℝ ∞ (fun z : Packed k q => z.1.2.1) (good k q w) := by fun_prop
  have v : ContDiffOn ℝ ∞ (fun z : Packed k q => z.1.2.2) (good k q w) := by fun_prop
  have hu := ((u.norm ℝ (fun _ h => h.1.1)).inv (fun _ h => norm_ne_zero_iff.mpr h.1.1)).smul u
  have hv := ((v.norm ℝ (fun _ h => h.1.2)).inv (fun _ h => norm_ne_zero_iff.mpr h.1.2)).smul v
  exact (hu.prodMk hv).prodMk (by fun_prop)

private theorem timeBound (x : D.W.X) : G.height x ∈ QuadraticData.Time := by
  obtain ⟨z,rfl⟩ := G.quotient.surjective x
  cases z with
  | inl p => exact (G.onBlock p).symm ▸ p.property.1
  | inr p => exact (G.onCylinder p).symm ▸ p.2.property

private def incl {w : ℝ} (p : QuadraticData.Side k q w) :=
  (QuadraticData.dirs p.1,p.2.1.val,p.2.2.val)

private theorem inclEmb (w : ℝ) : IsEmbedding (@incl k q w) :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)

private theorem seamTime (p) : G.height (G.seam p) = p.2.1.val := by
  rcases le_total 0 p.2.2.val with h|h
  · rw [G.plus p h,G.onCylinder]
  obtain ⟨z,e,hz⟩ := G.minus p h
  rw [← e,G.onBlock,hz]
  exact congrArg (fun a => a.2.1) (Quadratic.coords_recover p.1 p.2.1.val _
    (show 0 < b+p.2.2.val by linarith [G.small.2,p.2.2.property.1]))

private theorem exteriorSign (p) (h : G.seam p ∈ range G.outside) : 0 ≤ p.2.2.val := by
  by_contra! hn
  obtain ⟨t,ht⟩ := h
  obtain ⟨z,e,hz⟩ := G.minus p hn.le
  obtain ⟨u,hu,_⟩ := (G.meet z t).mp (e.trans ht.symm)
  have er : QuadraticData.r z.val = b := by
    rw [hu]
    exact congrArg (fun x => x.2.2)
      (Quadratic.coords_recover u t.2.val b (G.small.1.trans G.small.2))
  have es : QuadraticData.r z.val = b+p.2.2.val := by
    rw [hz]
    exact congrArg (fun x => x.2.2) (Quadratic.coords_recover p.1 p.2.1.val _
      (show 0 < b+p.2.2.val by linarith [G.small.2,p.2.2.property.1]))
  linarith

private theorem center {x : D.W.X} (hx : x ∈ range G.inside ∩ range G.outside) :
    ∃ p, G.seam p = x ∧ p.2.2.val = 0 := by
  obtain ⟨⟨z,rfl⟩,⟨t,ht⟩⟩ := hx
  obtain ⟨u,hu,_⟩ := (G.meet z t).mp ht.symm
  let p : QuadraticData.Side k q G.width :=
    (u,t.2,⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩)
  obtain ⟨w,e,hw⟩ := G.minus p le_rfl
  have h : w = z := by
    apply Subtype.ext
    rw [hw,hu]
    simp [p]
  exact ⟨p,e.symm.trans (congrArg G.inside h),rfl⟩

private theorem localTest (a : E.W.X → Packed k q)
    (plots : ∀ m (s : Set (ModelData.Euclidean m)) (p : s → E.W.X) (t : s),
      charts E.W.smooth s p t → ambient a s p t)
    (g : E.W.X → D.W.X) {z : E.W.X} (hz : a z ∈ good k q G.width)
    (eq : ∀ᶠ v in 𝓝 z, ∃ p, g v = G.seam p ∧ incl p = decode (a v)) :
    ContinuousAt g z ∧ ∀ m (s : Set (ModelData.Euclidean m)) (p : s → E.W.X) (t : s),
      p t = z → charts E.W.smooth s p t → charts D.W.smooth s (g ∘ p) t := by
  classical
  obtain ⟨p₀,_⟩ := eq.self_of_nhds
  let H := fun v p => g v = G.seam p ∧ incl p = decode (a v)
  let u := fun v => if h : ∃ p, H v p then h.choose else p₀
  have he : ∀ᶠ v in 𝓝 z, H v (u v) := by
    filter_upwards [eq] with v hv
    dsimp only [u]
    rw [dite_eq_left (show ∃ p, H v p from hv)]
    exact hv.choose_spec
  have e : g =ᶠ[𝓝 z] G.seam ∘ u := he.mono fun _ h => h.1
  have j : decode ∘ a =ᶠ[𝓝 z] incl ∘ u := he.mono fun _ h => h.2.symm
  constructor
  · have c : ContinuousAt u z := (inclEmb G.width).isInducing.continuousAt_iff.mpr
      ((((smoothDecode G.width).continuousOn.continuousAt ((openGood _).mem_nhds hz)).comp
        (continuousPacked E.W a plots).continuousAt).congr j)
    exact (G.smooth.1.continuous.continuousAt.comp c).congr e.symm
  rintro m s p t rfl hp
  apply (DGlue.chartsCongr _ (e.comp_tendsto hp.1)).mpr
  apply (G.smooth.2 _ m s (u ∘ p) t rfl).mp
  exact transfer (plots _ _ _ _ hp) (openGood _) hz (smoothDecode _) (j.comp_tendsto hp.1)

/-- Decode on a short open strip, and retain the original inverse elsewhere. -/
theorem extend : Specs.IndexGeometry.TOP08.ExteriorUnpack.extendType := by
  intro d k q A B N D E y b G f r hr _lt a plots time agree
  let S : Set (QuadraticData.Side k q G.width) := {p | |p.2.2.val| < r}
  let U := (a ⁻¹' good k q G.width) ∩ f '' (G.seam '' S)
  have oS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have oU : IsOpen U := ((openGood _).preimage (continuousPacked E.W a plots)).inter
    (f.isOpenMap _ (G.smooth.1.isOpenMap _ oS))
  have dt (z) : 2 * (a (f z)).1.1 - 1 = G.height z := by rw [time]; ring
  have lift (v : E.W.X) : ∃ w : D.W.X,
      (v ∈ U → ∃ p, w = G.seam p ∧ incl p = decode (a v)) ∧
      G.height w = G.height (f.symm v) ∧
      (f.symm v ∈ range G.outside ∨ G.height (f.symm v) = -1 → w = f.symm v) := by
    by_cases hv : v ∈ U
    · obtain ⟨hg,_,⟨p,hp,rfl⟩,rfl⟩ := hv
      rw [f.symm_apply_apply]
      by_cases h : G.seam p ∈ range G.outside ∨ G.height (G.seam p) = -1
      · have ha := agree p (le_of_lt hp)
          (h.imp (exteriorSign G p) (fun e => (seamTime G p).symm.trans e))
        refine ⟨G.seam p,fun _ => ⟨p,rfl,?_⟩,rfl,fun _ => rfl⟩
        rw [ha]
        simp only [incl,decode,QuadraticData.dirs,normalizeV_unit p.1.1.property,
          normalizeV_unit p.1.2.property,Prod.mk.injEq,true_and,and_true]
        ring
      let z := a (f (G.seam p))
      let u : QuadraticData.Side k q G.width :=
        ((⟨normalizeV z.1.2.1,normalizeV_norm hg.1.1⟩,
          ⟨normalizeV z.1.2.2,normalizeV_norm hg.1.2⟩),
         ⟨G.height (G.seam p),timeBound G _⟩,⟨z.2,hg.2⟩)
      exact ⟨G.seam u,fun _ => ⟨u,rfl,Prod.ext rfl (Prod.ext (dt _).symm rfl)⟩,
        seamTime G u,fun hh => (h hh).elim⟩
    exact ⟨f.symm v,fun m => (hv m).elim,rfl,fun _ => rfl⟩
  choose g hg using lift
  have laws (z) : G.height (g (f z)) = G.height z ∧
      (z ∈ range G.outside ∨ G.height z = -1 → g (f z) = z) := by
    simpa only [f.symm_apply_apply] using (hg (f z)).2
  refine ⟨g,fun p => (laws _).2 (.inl ⟨p,rfl⟩),?_⟩
  intro x hx
  have mx : f x ∈ U := by
    obtain ⟨p,rfl,ep⟩ := center G hx
    have hp : |p.2.2.val| < r := by rwa [ep,abs_zero]
    refine ⟨?_,_,⟨p,hp,rfl⟩,rfl⟩
    change a (f (G.seam p)) ∈ good k q G.width
    rw [agree p hp.le (.inl (le_of_eq ep.symm))]
    exact ⟨⟨norm_ne_zero_iff.mp (ne_of_eq_of_ne p.1.1.property one_ne_zero),
      norm_ne_zero_iff.mp (ne_of_eq_of_ne p.1.2.property one_ne_zero)⟩,p.2.2.property⟩
  have test := fun v (hv : v ∈ U) =>
    localTest G (E := E) a plots g hv.1
      ((oU.eventually_mem hv).mono fun w hw => (hg w).1 hw)
  exact ⟨(oU.eventually_mem mx).mono fun v hv => (test v hv).1,(test _ mx).2,
    Eventually.of_forall fun z => ⟨(laws z).1,fun e => (laws z).2 (.inr e)⟩⟩

end IndexGeometry.TOP08.ExteriorUnpack
