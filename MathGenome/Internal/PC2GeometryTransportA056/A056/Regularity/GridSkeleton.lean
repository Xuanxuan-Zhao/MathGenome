import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridSkeleton
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralOperations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace A056.GridSkeleton
open PolyhedralOperations
variable {N k : ℕ} {m : ℤ} {δ η : ℝ}

private theorem avoidPiece (p : Piece N k) (s : Finset (Fin N)) (hk : k < s.card)
    (z : Fin N → ℤ) (δ : ℝ) :
    ∀ᵐ v ∂(volume : Measure (E N)), ∀ x ∈ p.cell,
      ¬ ∀ i ∈ s, x i = v i + (z i : ℝ) * δ := by
  let P : E N →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun x i => x i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hP : Function.Surjective P := by
    intro y
    refine ⟨WithLp.toLp 2 (fun i => if hi : i ∈ s then y ⟨i,hi⟩ else 0), ?_⟩
    funext i
    change (if hi : i.val ∈ s then y ⟨i.val,hi⟩ else 0) = y i
    simp [i.property]
  let L := P.comp p.chart.linearIsometry.toLinearMap
  let U := L.range.comap P
  have hu : U ≠ ⊤ := by
    intro h
    have hl : Function.Surjective L := by
      intro y
      obtain ⟨x,rfl⟩ := hP y
      have hx : x ∈ U := h.symm ▸ Submodule.mem_top
      exact hx
    have he := LinearMap.finrank_le_finrank_of_surjective hl
    simp [E] at he
    omega
  let b := gridVertex δ z - p.chart 0
  have hnull : volume ((fun x => x + b) ⁻¹' (U : Set (E N))) = 0 := by
    rw [measure_preimage_add_right, Measure.addHaar_submodule volume U hu]
  have ha : ∀ᵐ v ∂(volume : Measure (E N)), v + b ∉ U := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [ha] with v hv
  rintro _ ⟨t,_,rfl⟩ ht
  apply hv
  change P (v + b) ∈ L.range
  refine ⟨t,?_⟩
  have he : p.chart.linearIsometry t = p.chart t - p.chart 0 := by
    simpa using (p.chart.map_vsub t 0)
  change P (p.chart.linearIsometry t) = _
  rw [he]
  funext i
  change p.chart t i - p.chart 0 i = v i + ((z i : ℝ) * δ - p.chart 0 i)
  rw [ht i i.property]
  ring

private theorem avoid (A : PolyhedralChain N k) (δ : ℝ) :
    ∀ᵐ v ∂gridLaw N δ, ∀ x ∈ currentSupport A.val,
      ∃ s : Finset (Fin N), s.card ≤ k ∧
        ∀ i, i ∉ s → ∀ j : ℤ, x i ≠ v i + j * δ := by
  classical
  obtain ⟨ι,fi,p,n,_,hd,he⟩ := decompose (k := k) A.property
  unfold gridLaw
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  have H : ∀ᵐ v ∂(volume : Measure (E N)), ∀ a : ι, ∀ s : Finset (Fin N),
      ∀ z : Fin N → ℤ, k < s.card → ∀ x ∈ (p a).cell,
        ¬ ∀ i ∈ s, x i = v i + (z i : ℝ) * δ := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun s => ae_all_iff.mpr fun z => ?_
    by_cases h : k < s.card
    · filter_upwards [avoidPiece (p a) s h z δ] with v hv using fun _ => hv
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [H] with v hv
  rw [he,support_sum p n hd]
  intro x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨_,ha⟩ := mem_iUnion.mp ha
  let s := Finset.univ.filter fun i => ∃ j : ℤ, x i = v i + j * δ
  refine ⟨s,?_,fun i hi j hj => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj⟩)⟩
  by_contra! h
  have hz : ∀ i, ∃ j : ℤ, i ∈ s → x i = v i + j * δ := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun h' => (hi h').elim⟩
  choose z hz using hz
  exact hv a s z h x ha hz

private lemma period (hd : 0 < δ) (u : ℝ) :
    (⌊u / δ⌋ : ℝ) * δ ≤ u ∧ u < ((⌊u / δ⌋ : ℝ) + 1) * δ :=
  ⟨(le_div_iff₀ hd).mp (Int.floor_le _), (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩

private lemma localGap (hd : 0 < δ) (x v : E N) (i : Fin N)
    (h : ∀ j : ℤ, x i ≠ v i + j * δ) :
    ∀ᶠ p : ℝ × E N in 𝓝 (0,x), ∀ j : ℤ, p.1 * δ < |p.2 i - (v i + j * δ)| := by
  let a := ⌊(x i - v i) / δ⌋
  obtain ⟨hl,hr⟩ := period hd (x i - v i)
  have lo : v i + a * δ < x i := lt_of_le_of_ne (by unfold a; linarith) (h a).symm
  have hi : x i < v i + (a + 1 : ℝ) * δ := by unfold a; linarith
  have L : ∀ᶠ p : ℝ × E N in 𝓝 (0,x), v i + a * δ + p.1 * δ < p.2 i :=
    (isOpen_lt (f := fun p : ℝ × E N => v i + a * δ + p.1 * δ) (g := fun p => p.2 i)
      (by fun_prop) (by fun_prop)).eventually_mem (x := (0,x)) (by simpa using lo)
  have R : ∀ᶠ p : ℝ × E N in 𝓝 (0,x), p.2 i + p.1 * δ < v i + (a + 1 : ℝ) * δ :=
    (isOpen_lt (f := fun p : ℝ × E N => p.2 i + p.1 * δ) (g := fun _ => v i + (a + 1 : ℝ) * δ)
      (by fun_prop) (by fun_prop)).eventually_mem (x := (0,x)) (by simpa using hi)
  filter_upwards [L,R] with p l r
  intro j
  rcases le_or_gt j a with hj|hj
  · apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ a by exact_mod_cast hj) hd.le]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  have hj' : (a : ℝ) + 1 ≤ j := by exact_mod_cast (show a + 1 ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right hj' hd.le]

private lemma inSkeleton (hd : 0 < δ) (he : gridWidthOK η) (v : E N)
    {K : Set (E N)} (h : Spec.slabs δ η v m K) :
    gridCompression δ η v '' K ⊆ gridSkeleton N δ m := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hs,ha⟩ := h x hx
  let y := gridCompression δ η v x
  have hy (i : Fin N) : y i = gridCoordinate δ η (v i) (x i) := by
    simp [y,gridCompression,partialCompression]
  let z := fun i => ⌊y i / δ⌋
  let e : Fin s.card ↪ Fin N := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨s.card,hs,z,e,?_⟩
  intro i
  change (if i ∈ range e then y i ∈ Icc ((z i : ℝ) * δ) ((z i : ℝ) * δ + δ)
    else y i = (z i : ℝ) * δ)
  split
  · obtain ⟨l,r⟩ := period hd (y i)
    exact ⟨l,by unfold z; linarith⟩
  rename_i hi
  have his : i ∉ s := by
    intro his
    apply hi
    refine ⟨s.equivFin ⟨i,his⟩,?_⟩
    simp [e]
  let a := ⌊(x i - v i) / δ⌋
  obtain ⟨hl,hr⟩ := period hd (x i - v i)
  have l := ha i his a
  have r := ha i his (a+1)
  rw [Int.cast_add,Int.cast_one] at r
  rw [abs_of_nonneg (by unfold a; linarith)] at l
  rw [abs_of_nonpos (by unfold a; linarith)] at r
  have eq := gridCoordinate_gap hd he (v i) (x i) a ⟨by linarith,by linarith⟩
  unfold z
  rw [hy,eq,mul_div_cancel_right₀ _ hd.ne',← Int.cast_one (R := ℝ),← Int.cast_add,
    Int.floor_intCast]

private lemma uniform (A : PolyhedralChain N m) (hd : 0 < δ) :
    ∀ᵐ v ∂gridLaw N δ, ∀ᶠ η in 𝓝 (0 : ℝ), Spec.slabs δ η v m (currentSupport A.val) := by
  cases m with
  | negSucc k =>
    have : Subsingleton (AmbientCurrent N (Int.negSucc k)) :=
      current_outside (Or.inl (by omega))
    have h : currentSupport A.val = ∅ := by
      rw [Subsingleton.elim A.val 0]
      exact eq_empty_iff_forall_notMem.mpr fun _ hx => hx.2 ⊤ trivial (fun _ _ => rfl)
    simp [Spec.slabs,h]
  | ofNat k =>
    filter_upwards [avoid (k := k) A δ] with v hv
    unfold Spec.slabs
    apply (PolyhedralOperations.support A).1.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨s,hs,ha⟩ := hv x hx
    have h : ∀ᶠ p : ℝ × E N in 𝓝 (0,x), ∀ i, i ∉ s →
        ∀ j : ℤ, p.1 * δ < |p.2 i - (v i + j * δ)| := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : i ∈ s
      · exact Eventually.of_forall fun _ hn => (hn hi).elim
      exact (localGap hd x v i (ha i hi)).mono fun _ hp _ => hp
    exact h.mono fun _ hp => ⟨s,Int.ofNat_le.mpr hs,hp⟩

private lemma scaled (hd : 0 < δ) (he : gridWidthOK η) (v t : ℝ) :
    let u := t - v + η * δ
    let a := (⌊u / δ⌋ : ℝ) * δ
    let q := 2 * η
    q * gridCoordinate δ η v t = q * a + min (q * δ) (u - a) ∧
    a ≤ u ∧ u < a + δ := by
  have hq : 0 < 2 * η := by linarith [he.1]
  dsimp only
  constructor
  · unfold gridCoordinate
    dsimp only
    rw [mul_add, mul_min_of_nonneg _ _ hq.le, mul_div_cancel₀ _ hq.ne']
  obtain ⟨l,r⟩ := period hd (t - v + η * δ)
  exact ⟨l,by linarith⟩

private lemma slope (hd : 0 < δ) (he : gridWidthOK η) (v : ℝ) {x y : ℝ} (h : x ≤ y) :
    0 ≤ 2 * η * (gridCoordinate δ η v y - gridCoordinate δ η v x) ∧
    2 * η * (gridCoordinate δ η v y - gridCoordinate δ η v x) ≤ y - x := by
  let u := x - v + η * δ
  let w := y - v + η * δ
  let j := ⌊u / δ⌋
  let l := ⌊w / δ⌋
  let q := 2 * η
  have hq : 0 < q := by unfold q; linarith [he.1]
  have hq' : q ≤ 1 := by unfold q; linarith [he.2]
  obtain ⟨ex,lx,rx⟩ := scaled hd he v x
  obtain ⟨ey,ly,ry⟩ := scaled hd he v y
  rw [mul_sub,ex,ey]
  change 0 ≤ q * (l * δ) + min (q * δ) (w - l * δ) -
    (q * (j * δ) + min (q * δ) (u - j * δ)) ∧ _
  have hw : w - u = y - x := by unfold w u; ring
  have hj : j ≤ l := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  rcases hj.eq_or_lt with e|e
  · change _ ∧ q * (l * δ) + min (q * δ) (w - l * δ) -
      (q * (j * δ) + min (q * δ) (u - j * δ)) ≤ y - x
    rw [e]
    cases min_choice (q * δ) (w - l * δ) with
    | inl h1 =>
      rw [h1]
      have h2 := min_le_left (q * δ) (u - l * δ)
      have h3 := h1.ge.trans (min_le_right _ _)
      rcases min_choice (q * δ) (u - l * δ) with h4|h4 <;> constructor <;> linarith
    | inr h1 =>
      have h2 := h1.ge.trans (min_le_left _ _)
      rw [h1,min_eq_right (show u - l * δ ≤ q * δ by linarith)]
      constructor <;> linarith
  have hjl : (j : ℝ) * δ + δ ≤ l * δ := by
    have h' : (j : ℝ) + 1 ≤ l := by exact_mod_cast (show j+1 ≤ l by omega)
    linarith [mul_le_mul_of_nonneg_right h' hd.le]
  change u < (j : ℝ) * δ + δ at rx
  change (l : ℝ) * δ ≤ w at ly
  change _ ∧ q * (l * δ) + min (q * δ) (w - l * δ) -
    (q * (j * δ) + min (q * δ) (u - j * δ)) ≤ y - x
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hjl hq.le,
      min_le_left (q * δ) (u - j * δ),
      le_min (mul_nonneg hq.le hd.le) (sub_nonneg.mpr ly)]
  have h1 := mul_le_mul_of_nonneg_left hjl (sub_nonneg.mpr hq')
  have h2 := mul_le_mul_of_nonneg_left (show (j : ℝ) * δ ≤ l * δ by linarith)
    (sub_nonneg.mpr hq')
  have h3 := min_le_right (q * δ) (w - l * δ)
  rcases min_choice (q * δ) (u - j * δ) with h4|h4 <;> linarith only [h1,h2,h3,h4,rx,hw]

private lemma lip (hd : 0 < δ) (he : gridWidthOK η) (v : E N) :
    ∃ L, LipschitzWith L (gridCompression δ η v) := by
  have hq : 0 < 2 * η := by linarith [he.1]
  let L : ℝ≥0 := ⟨(2 * η)⁻¹,by positivity⟩
  have hc (b : ℝ) (x y : ℝ) : dist (gridCoordinate δ η b x) (gridCoordinate δ η b y)
      ≤ (L : ℝ) * dist x y := by
    wlog h : y ≤ x generalizing x y
    · rw [dist_comm,dist_comm x]
      exact this y x (le_of_not_ge h)
    obtain ⟨h1,h2⟩ := slope hd he b h
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (nonneg_of_mul_nonneg_right h1 hq),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (le_inv_mul_iff₀ hq).mpr h2
  let f := fun x : Fin N → ℝ => fun i => gridCoordinate δ η (v i) (x i)
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg L.2 dist_nonneg)).mpr
    intro i
    exact (hc _ _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_pi_le_iff dist_nonneg).mp le_rfl i) L.2)
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin N => ℝ)).comp
    (hf.comp (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin N => ℝ)))
  have e : gridCompression δ η v = (WithLp.toLp 2) ∘ (f ∘ WithLp.ofLp) := by
    funext x
    ext i
    simp [gridCompression,partialCompression,f]
  rw [e]
  exact ⟨_,h⟩

theorem support_conditional : Spec.support := by
  intro N m A δ hd
  let B : PolyhedralChain N (m-1) := ⟨currentBoundary A.val,PolyhedralOperations.boundary A.property⟩
  have hA := PolyhedralOperations.support A
  have hn : CompactNormal A.val := ⟨hA.1,hA.2.1,(PolyhedralOperations.support B).2.1⟩
  filter_upwards [uniform A hd,uniform B hd] with v ha hb
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp (ha.and hb)
  refine ⟨ε,hε,?_⟩
  intro η he hη
  obtain ⟨sa,sb⟩ := H (y := η) (by rwa [Real.dist_eq,sub_zero,abs_of_pos he.1])
  obtain ⟨L,hl⟩ := lip hd he v
  obtain ⟨S,⟨hs,_,hsub,hbdy⟩,_⟩ := NormalPush.push hn hl
  obtain ⟨R,⟨hr,_,hrsub,_⟩,_⟩ := NormalPush.push (SmoothPush.bdNormal hn) hl
  refine ⟨sa,sb,S,hs,hsub.trans (inSkeleton hd he v sa),?_⟩
  rw [NormalPush.unique hbdy hr]
  exact hrsub.trans (inSkeleton hd he v sb)

end A056.GridSkeleton

theorem _root_.«A056».«GridSkeleton».«support» : _root_.«A056».«GridSkeleton».«Spec».«support» :=
  @_root_.«A056».«GridSkeleton».«support_conditional»
