import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Diagonal

noncomputable section
open Set Topology Filter
open scoped OnePoint unitInterval
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.Diagonal
open CollapseSpec Collapse DiagonalSpec
set_option maxHeartbeats 800000

theorem smashModel : DiagonalSpec.smashModel := by
  intro X Y _ _ _ _ _ _
  let e := Prod.map (OnePoint.some : X → OnePoint X) (OnePoint.some : Y → OnePoint Y)
  have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
  have eq : pair (X := X) (Y := Y) = inverse e := by
    funext p
    rcases p with ⟨_|x,_|y⟩
    · exact (outside (e := e) (y := (∞,∞)) (fun ⟨z,h⟩ =>
        OnePoint.coe_ne_infty _ (congrArg Prod.fst h))).symm
    · exact (outside (e := e) (y := (∞,↑y)) (fun ⟨z,h⟩ =>
        OnePoint.coe_ne_infty _ (congrArg Prod.fst h))).symm
    · exact (outside (e := e) (y := (↑x,∞)) (fun ⟨z,h⟩ =>
        OnePoint.coe_ne_infty _ (congrArg Prod.snd h))).symm
    · exact (inside he.injective (x,y)).symm
  have c : Continuous (pair (X := X) (Y := Y)) := eq.symm ▸ inverse_continuous he
  refine ⟨c.isClosedMap.isQuotientMap c ?_,?_,?_⟩
  · rintro (_|⟨x,y⟩)
    · exact ⟨(∞,∞),rfl⟩
    · exact ⟨(↑x,↑y),rfl⟩
  · rintro ⟨_|x,_|y⟩
    · exact iff_of_true rfl (.inl rfl)
    · exact iff_of_true rfl (.inl rfl)
    · exact iff_of_true rfl (.inr rfl)
    · exact iff_of_false (OnePoint.coe_ne_infty (x,y)) (not_or.mpr ⟨OnePoint.coe_ne_infty x,OnePoint.coe_ne_infty y⟩)
  · intro p q hp h
    rw [eq] at h hp
    by_cases hy : p ∈ range e
    · obtain ⟨z,rfl⟩ := hy
      rw [inside he.injective] at h
      exact (finite_iff he.injective q z).mp h.symm
    exact (hp (outside hy)).elim

variable {n q : ℕ} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {j : M → Euclidean q}

def translate {A V : Type} [TopologicalSpace A] [NormedAddCommGroup V]
    (g : A → V) (cg : Continuous g) : A × V ≃ₜ A × V where
  toFun p := (p.1,g p.1 + p.2)
  invFun p := (p.1,p.2 - g p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk ((cg.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (cg.comp continuous_fst))

lemma tubes [CompactSpace M] (cj : Continuous j) (a : ℝ) (ha : 0 < a)
    (h : IsOpenEmbedding (addTube S j a)) : Nonempty (Tubes S j) := by
  let U := (fun p : M × Euclidean q => j p.1 + p.2) ⁻¹' range (addTube S j a)
  have ho : IsOpen U := h.isOpen_range.preimage ((cj.comp continuous_fst).add continuous_snd)
  have hz (x : M) : addTube S j a (normalZero S j x) = j x := by
    simp [addTube,normalZero]
  obtain ⟨b,hb,op,sub⟩ := Relative.small_product U (by
    rw [ho.interior_eq]
    exact fun x => ⟨normalZero S j x,by simpa using hz x⟩)
  let f := Prod.map (id : M → M) (addTube S j a)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap h
  have ex (p : M × Euclidean q) : ∃ v, addTube S j a v = j p.1 + radial b p.2 := sub p
  choose v hv using ex
  let k := fun p : M × Euclidean q => (p.1,v p)
  have sq (p : M × Euclidean q) : f (k p) = (p.1,j p.1 + radial b p.2) :=
    Prod.ext rfl (hv p)
  have hk : IsOpenEmbedding k := by
    apply IsOpenEmbedding.of_comp k hf
    rw [show f ∘ k = (translate j cj) ∘ (fun p => (p.1,radial b p.2)) from funext sq]
    exact (translate j cj).isOpenEmbedding.comp op
  refine ⟨⟨a,b,ha,hb,h,k,hk,?_,fun x z => sq (x,z)⟩⟩
  intro x
  apply hf.injective
  rw [sq]
  exact Prod.ext rfl (by simp [f,radial,hz])

lemma mulAtZero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} {w : V} (hu : HasDerivAt u w 0) (hz : u 0 = 0)
    {r : ℝ → ℝ} (hr : ContinuousAt r 0) (hr0 : r 0 = 1) :
    HasDerivAt (fun t => r t • u t) w 0 := by
  have h := (hr.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).smul
    hu.tendsto_slope_zero
  rw [hr0,one_smul] at h
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  exact h.congr (fun t => by simp [hz, smul_comm (r t) t⁻¹])

lemma unradial {b : ℝ} {z : ℝ → Euclidean q} {u : Euclidean q}
    (hb : 0 ≤ b) (hz : z 0 = 0) (hd : HasDerivAt (fun t => radial b (z t)) u 0) :
    HasDerivAt z u 0 := by
  have hr : radial b (z 0) = 0 := by simp [hz,radial]
  have h' := mulAtZero hd hr (r := fun t => (1 - b * ‖radial b (z t)‖)⁻¹)
    (by exact (continuousAt_const.sub (continuousAt_const.mul hd.continuousAt.norm)).inv₀ (by simp [hr])) (by simp [hr])
  apply h'.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  have hp : 0 < 1 + b * ‖z t‖ := by positivity
  simp only [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  rw [show 1 - b * ((1 + b * ‖z t‖)⁻¹ * ‖z t‖) = (1 + b * ‖z t‖)⁻¹ by
    field_simp; ring, inv_inv, smul_inv_smul₀ hp.ne']

lemma sign (D : Tubes S j) : normalSign D := by
  intro x v z u₁ u₂ w hz hv hk hx hy hw
  have hw0 : (v 0).val.2 = 0 := by rw [hv]; rfl
  have h := mulAtZero hw hw0 (r := fun t => (1 + D.a * ‖(v t).val.2‖)⁻¹)
    (by exact (continuousAt_const.add (continuousAt_const.mul hw.continuousAt.norm)).inv₀ (by simp [hw0])) (by simp [hw0])
  have hd : HasDerivAt (fun t => radial D.b (z t)) (u₂ - u₁ + w) 0 := by
    rw [show u₂ - u₁ + w = u₂ + w - u₁ by abel]
    apply ((hy.add h).sub hx).congr_of_eventuallyEq
    filter_upwards [hk] with t ht
    have e := D.square (x t) (z t)
    rw [ht] at e
    have he : addTube S j D.a (v t) = j (x t) + radial D.b (z t) := congrArg Prod.snd e
    change _ = addTube S j D.a (v t) - j (x t)
    rw [he,add_sub_cancel_left]
  exact unradial D.hb.le hz hd

def graph (D : Tubes S j) (t : I) (p : M × Euclidean q) :=
  (p.1,t.val • j p.1 + radial (t.val * D.b) p.2)

/-- The normal derivative of the graph tube at time s, expressed
in terms of the ambient velocity u of the embedded base curve. -/
lemma graphSign (D : Tubes S j) (s : I) (x : ℝ → M)
    (y z : ℝ → Euclidean q) (u w : Euclidean q) (hz : z 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), graph D s (x t,z t) = (x t,y t))
    (hx : HasDerivAt (j ∘ x) u 0) (hy : HasDerivAt y w 0) :
    HasDerivAt z (w - s.val • u) 0 := by
  apply unradial (mul_nonneg s.property.1 D.hb.le) hz
  apply (hy.sub (hx.const_smul s.val)).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  have h : s.val • j (x t) + radial (s.val * D.b) (z t) = y t := congrArg Prod.snd ht
  change _ = y t - s.val • j (x t)
  rw [← h,add_sub_cancel_left]

lemma graphOpen (D : Tubes S j) (cj : Continuous j) :
    IsOpenEmbedding (fun p : I × M × Euclidean q => (p.1,graph D p.1 p.2)) := by
  let V := Euclidean q
  let R : Radius (Euclidean q) := ⟨norm,continuous_norm,norm_nonneg,fun a ha x => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]⟩
  let e : I × M × V ≃ₜ M × I × V :=
    (Homeomorph.prodAssoc I M V).symm.trans
      (((Homeomorph.prodComm I M).prodCongr (Homeomorph.refl V)).trans
        (Homeomorph.prodAssoc M I V))
  have hs := e.symm.isOpenEmbedding.comp
    ((IsOpenEmbedding.id (X := M) |>.prodMap (shrinking R D.hb.le)).comp e.isOpenEmbedding)
  let d := Homeomorph.prodAssoc I M V
  let g := fun p : I × M => p.1.val • j p.2
  have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).smul (cj.comp continuous_snd)
  exact d.isOpenEmbedding.comp ((translate g hg).isOpenEmbedding.comp
    (d.symm.isOpenEmbedding.comp hs))

def output (D : Tubes S j) (p : I × M × Euclidean q) :=
  (p.2.2,(D.k (p.2.1,p.1.val • p.2.2)).2.val.1)

def motion (D : Tubes S j) (p : I × OnePoint (M × Euclidean q)) :=
  OnePoint.map (output D) (pair (↑p.1,family (graph D) p))

lemma motionCont [CompactSpace M] [T2Space M] (D : Tubes S j) (cj : Continuous j) :
    Continuous (motion D) := by
  let e := Homeomorph.prodAssoc I M (Euclidean q)
  have co : Continuous (output D) := continuous_snd.snd.prodMk
    ((continuous_subtype_val.comp (D.diag.continuous.comp
      (continuous_snd.fst.prodMk ((continuous_subtype_val.comp continuous_fst).smul
        continuous_snd.snd))).snd).fst)
  have cp : Continuous (OnePoint.map (output D)) := by
    apply OnePoint.continuous_map co
    apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
    rintro s ⟨_,hc⟩
    apply hasBasis_coclosedCompact.mem_iff.mpr
    have h := (isCompact_univ (X := I × M)).prod (hc.image continuous_fst)
    have h' := h.image e.continuous
    exact ⟨_,⟨h'.isClosed,h'⟩,fun p hp h₀ =>
      hp ⟨e.symm p,⟨mem_univ _, output D p,h₀,rfl⟩,e.apply_symm_apply p⟩⟩
  exact cp.comp ((smashModel (X := I) (Y := M × Euclidean q)).1.continuous.comp
    ((OnePoint.continuous_coe.comp continuous_fst).prodMk
      (familyContinuous (graph D) (graphOpen D cj))))

lemma start (D : Tubes S j) (p : OnePoint (M × Euclidean q)) :
    motion D (0,p) = OnePoint.map Prod.swap p := by
  cases p with
  | infty => rfl
  | coe p =>
    change OnePoint.map (output D) (pair (OnePoint.some (0 : I),inverse (graph D 0) p)) = _
    have e : graph D 0 = id := by funext x; simp [graph,radial]
    rw [e,show inverse id p = ↑p from inside Function.injective_id p]
    change ↑(output D (0,p)) = (↑p.swap : OnePoint (Euclidean q × M))
    simp [output,D.zero,normalZero,Prod.swap]

lemma finish (D : Tubes S j) (p : OnePoint (M × Euclidean q)) :
    motion D (1,p) = triangle D p := by
  let f := Prod.map (id : M → M) (addTube S j D.a)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap D.emb
  have e : graph D 1 = f ∘ D.k := by
    funext x
    rw [Function.comp_apply,show f (D.k x) = _ from D.square x.1 x.2]
    simp [graph]
  unfold motion family
  simp only [e,nested hf.injective D.diag.injective,Function.comp_apply]
  cases p with
  | infty => rfl
  | coe p =>
    rcases p with ⟨x,y⟩
    change OnePoint.map (output D) (pair (OnePoint.some (1 : I),collapse D.k (inverse f (x,y)))) =
      (OnePoint.map (fun v : NormalTotal S j => (v,v.val.1))
        (inverse (addTube S j D.a) y)).elim ∞ _
    by_cases hy : y ∈ range (addTube S j D.a)
    · obtain ⟨v,rfl⟩ := hy
      rw [inside D.emb.injective,show inverse f (x,addTube S j D.a v) = ↑(x,v) from
        inside hf.injective (x,v)]
      change OnePoint.map (output D) (pair (OnePoint.some (1 : I),inverse D.k (x,v))) =
        pair (OnePoint.map Prod.snd (inverse D.k (x,v)),OnePoint.some v.val.1)
      by_cases hx : (x,v) ∈ range D.k
      · obtain ⟨u,hu⟩ := hx
        rw [(finite_iff D.diag.injective _ u).mpr hu]
        change ↑(output D (1,u)) = (↑(u.2,v.val.1) : OnePoint (Euclidean q × M))
        simp [output,hu]
      rw [outside hx]
      rfl
    · rw [outside hy,outside (e := f) (y := (x,y))
        (fun ⟨w,hw⟩ => hy ⟨w.2,congrArg Prod.snd hw⟩)]
      rfl

lemma coevCont [T2Space M] (D : Tubes S j) : Continuous (coev D) := by
  refine Continuous.comp ?_ (continuous_collapse D.emb)
  apply OnePoint.continuous_map (continuous_id.prodMk continuous_subtype_val.fst)
  apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
  rintro s ⟨_,hc⟩
  apply hasBasis_coclosedCompact.mem_iff.mpr
  have h := hc.image continuous_fst
  exact ⟨_,⟨h.isClosed,h⟩,fun p hp h' => hp ⟨(p,p.val.1),h',rfl⟩⟩

lemma evalCont [CompactSpace M] [T2Space M] (D : Tubes S j) : Continuous (evalMap D) := by
  let := D.emb.locallyCompactSpace
  exact continuous_projection.comp (continuous_collapse D.diag)

lemma result [CompactSpace M] [T2Space M] (D : Tubes S j) (cj : Continuous j) :
    ∃ F G : C(OnePoint (M × Euclidean q),OnePoint (Euclidean q × M)),
        ⇑F = triangle D ∧ ⇑G = OnePoint.map Prod.swap ∧ F.HomotopicRel G {∞} := by
  have h := motionCont D cj
  let f (t : I) : C(OnePoint (M × Euclidean q),OnePoint (Euclidean q × M)) :=
    ⟨fun p => motion D (t,p),h.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f 1,f 0,funext (finish D),funext (start D),ContinuousMap.HomotopicRel.symm ?_⟩
  refine ⟨{ toFun := motion D
            continuous_toFun := h
            map_zero_left := fun p => rfl
            map_one_left := fun p => rfl
            prop' := ?_ }⟩
  rintro t _ rfl
  rfl

theorem firstTriangle : DiagonalSpec.firstTriangle := by
  intro n q M _ _ S T ht j hj
  obtain ⟨e,_⟩ := hj.2.2.2
  let := e.symm.t2Space
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun x => (hj.1 x).1
  obtain ⟨a,_,ha,h,_⟩ := boundedEuclidean S T ht j hj univ isOpen_univ (subset_univ _)
  obtain ⟨D⟩ := tubes cj a ha h
  exact ⟨D,sign D,coevCont D,evalCont D,rfl,rfl,result D cj⟩


open JointGeometry.Spectra.Specs

def plusHomeo (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (X ⊕ (PUnit : Type)) ≃ₜ OnePoint X := by
  let e : (X ⊕ (PUnit : Type)) ≃ OnePoint X :=
    { toFun := Sum.elim OnePoint.some (fun _ => ∞)
      invFun := fun p => p.elim (.inr PUnit.unit) Sum.inl
      left_inv := by rintro (x|⟨⟩) <;> rfl
      right_inv := by intro p; cases p <;> rfl }
  exact e.toHomeomorphOfContinuousClosed (continuous_sum_dom.mpr
    ⟨OnePoint.continuous_coe,continuous_const⟩) (show Continuous e from
      continuous_sum_dom.mpr ⟨OnePoint.continuous_coe,continuous_const⟩).isClosedMap

abbrev compactified (X : Type) [TopologicalSpace X] := based (OnePoint X) ∞

theorem smashHomeo (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y] :
    ∃ e : smash (compactified X) (compactified Y) ≃ₜ OnePoint (X × Y),
      ∀ p : OnePoint X × OnePoint Y, e (Quot.mk _ p) = pair p := by
  obtain ⟨hq,hz,hi⟩ := smashModel (X := X) (Y := Y)
  let R := collapseRel (fun p : OnePoint X × OnePoint Y => p.1 = ∞ ∨ p.2 = ∞)
  let f : Quot R → OnePoint (X × Y) := Quot.lift pair
    (fun p q h => ((hz p).mpr h.1).trans ((hz q).mpr h.2).symm)
  have inj : Function.Injective f := by
    intro p q
    induction p using Quot.inductionOn with
    | h p =>
      induction q using Quot.inductionOn with
      | h q =>
        intro h
        change pair p = pair q at h
        by_cases hp : pair p = ∞
        · exact Quot.sound ⟨(hz p).mp hp,(hz q).mp (h.symm.trans hp)⟩
        exact congrArg (Quot.mk R) (hi p q hp h)
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨p,h⟩ := hq.surjective z
    exact ⟨Quot.mk R p,h⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  have c : Continuous e := continuous_quot_lift _ hq.continuous
  have d : Continuous e.symm := by
    apply hq.continuous_iff.mpr
    exact (continuous_quot_mk (r := R)).congr fun p => (e.symm_apply_apply (Quot.mk R p)).symm
  have ht : TopologicalSpace.compactlyGenerated.{0} (OnePoint X × OnePoint Y) =
      (inferInstance : TopologicalSpace (OnePoint X × OnePoint Y)) := (eq_compactlyGenerated (X := OnePoint X × OnePoint Y)).symm
  refine ⟨⟨e,?_,?_⟩,fun p => rfl⟩
  · change Continuous[TopologicalSpace.coinduced (Quot.mk R)
      (TopologicalSpace.compactlyGenerated.{0} (OnePoint X × OnePoint Y)),_] e
    rw [ht]
    exact c
  · change Continuous[_,TopologicalSpace.coinduced (Quot.mk R)
      (TopologicalSpace.compactlyGenerated.{0} (OnePoint X × OnePoint Y))] e.symm
    rw [ht]
    exact d

end IndexGeometry.TOP05.Diagonal
