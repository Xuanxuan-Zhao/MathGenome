import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RegularNeighborhood
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Refine

noncomputable section
open Set SmoothManifolds.ModelData Metric Classical
namespace IndexGeometry.TOP08.CutCharts
open RegularNeighborhood Refinement

set_option maxHeartbeats 800000
private lemma clip {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V} (hp : Refinement.Poly P)
    (g : V →ᵃ[ℝ] ℝ) : Refinement.Poly {z ∈ P | 0 ≤ g z} := by
  obtain ⟨b,hb⟩ := hp.compact.bddAbove_image g.continuous_of_finiteDimensional.continuousOn
  have hi : Refinement.Poly (Icc (0:ℝ) (max 0 b)) := by
    rw [← segment_eq_Icc (le_max_left (0:ℝ) b), ← convexHull_pair]
    simpa [hull] using poly_hull ({0, max 0 b} : Finset ℝ)
  have hw : Piecewise P g := by
    obtain ⟨T,hT,e⟩ := hp
    exact ⟨T,hT,e,fun _ _ => ⟨g,fun _ _ => rfl⟩⟩
  convert inverseImage V ℝ P _ g hw hi using 1
  ext z
  exact ⟨fun h => ⟨h.1,h.2,(hb (mem_image_of_mem g h.1)).trans (le_max_right _ _)⟩,
    fun h => ⟨h.1,h.2.1⟩⟩

private lemma clips {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V} (hp : Refinement.Poly P)
    {G : Set (V →ᵃ[ℝ] ℝ)} (hg : G.Finite) :
    Refinement.Poly {z ∈ P | ∀ g ∈ G, 0 ≤ g z} := by
  induction G, hg using Set.Finite.induction_on with
  | empty => simpa using hp
  | @insert g G _ _ ih =>
    convert clip ih g using 1
    ext
    simp [and_assoc, and_left_comm, and_comm]

variable {m : ℕ}
private lemma box (x : E m) {r : ℝ} (hr : 0 < r) :
    ∃ G : Set ((E m × E m) →ᵃ[ℝ] ℝ), G.Finite ∧
      (∀ z : E m × E m, (∀ g ∈ G, 0 ≤ g z) ↔ z.1 ∈ closedBall x r) ∧
      (∀ z : E m × E m, (∀ g ∈ G, 0 < g z) ↔ z.1 ∈ ball x r) := by
  let p (i : Fin m) := ((LinearMap.proj i : E m →ₗ[ℝ] ℝ).comp
    (LinearMap.fst ℝ (E m) (E m))).toAffineMap
  let a (i : Fin m) := AffineMap.const ℝ (E m × E m) (r + x i) - p i
  let b (i : Fin m) := p i - AffineMap.const ℝ (E m × E m) (x i - r)
  refine ⟨range a ∪ range b, (finite_range a).union (finite_range b), ?_, ?_⟩
  · intro z
    rw [mem_closedBall, dist_pi_le_iff hr.le]
    simp only [forall_mem_union, forall_mem_range, Real.dist_eq, abs_le]
    change ((∀ i, 0 ≤ r + x i - z.1 i) ∧ (∀ i, 0 ≤ z.1 i - (x i - r))) ↔ _
    constructor
    · rintro ⟨h,k⟩ i
      constructor <;> linarith [h i,k i]
    · intro h
      constructor <;> intro i <;> linarith [(h i).1,(h i).2]
  · intro z
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [forall_mem_union, forall_mem_range, Real.dist_eq, abs_lt]
    change ((∀ i, 0 < r + x i - z.1 i) ∧ (∀ i, 0 < z.1 i - (x i - r))) ↔ _
    constructor
    · rintro ⟨h,k⟩ i
      constructor <;> linarith [h i,k i]
    · intro h
      constructor <;> intro i <;> linarith [(h i).1,(h i).2]


private lemma chart {A B : Set (E m)} (x : A)
    (f g : E m → E m) (hf : Continuous f) (hg : Continuous g)
    (S V : Set (E m)) (hs : IsOpen S) (hv : IsOpen V) (hx : x.val ∈ S)
    (hl : ∀ y ∈ S, g (f y) = y ∧ f y ∈ V ∧ (f y ∈ B ↔ y ∈ A))
    (hr : ∀ z ∈ V, g z ∈ S → f (g z) = z) :
    ∃ a : OpenPartialHomeomorph A B, a.source = Subtype.val ⁻¹' S ∧
      ∀ y ∈ a.source, (a y).val = f y.val := by
  let D : Set A := Subtype.val ⁻¹' S
  let T : Set B := Subtype.val ⁻¹' (V ∩ g ⁻¹' S)
  have fm (y : A) (hy : y ∈ D) := (hl y hy).2.2.mpr y.property
  have gm (z : B) (hz : z ∈ T) : g z ∈ A := by
    apply (hl _ hz.2).2.2.mp
    rw [hr z hz.1 hz.2]
    exact z.property
  let F : A → B := fun y => if h : y ∈ D then ⟨f y, fm y h⟩ else ⟨f x, fm x hx⟩
  let H : B → A := fun z => if h : z ∈ T then ⟨g z, gm z h⟩ else x
  have fe (y : A) (hy : y ∈ D) : (F y).val = f y := by simp [F,hy]
  have ge (z : B) (hz : z ∈ T) : (H z).val = g z := by simp [H,hz]
  have ft (y : A) (hy : y ∈ D) : F y ∈ T := by
    change (F y).val ∈ V ∧ g (F y).val ∈ S
    rw [fe y hy, (hl _ hy).1]
    exact ⟨(hl _ hy).2.1, hy⟩
  have hd (z : B) (hz : z ∈ T) : H z ∈ D := by
    change (H z).val ∈ S
    rw [ge z hz]
    exact hz.2
  refine ⟨{ toFun := F
            invFun := H
            source := D
            target := T
            map_source' := ft
            map_target' := hd
            left_inv' := ?_
            right_inv' := ?_
            open_source := hs.preimage continuous_subtype_val
            open_target := (hv.inter (hs.preimage hg)).preimage continuous_subtype_val
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, rfl, fe⟩
  · intro y hy
    exact Subtype.ext ((ge _ (ft y hy)).trans (by rw [fe y hy,(hl _ hy).1]))
  · intro z hz
    exact Subtype.ext ((fe _ (hd z hz)).trans (by rw [ge z hz,hr z hz.1 hz.2]))
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((hf.comp continuous_subtype_val).continuousOn.congr fun y hy => fe y hy)
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((hg.comp continuous_subtype_val).continuousOn.congr fun z hz => ge z hz)


variable {n : ℕ}
local notation "D" => E (n+1)
local notation "j" => Fin.last n

private lemma localChart (M : Model (n+1)) {c : ℝ} (x : ↥(cut M c))
    (f g : D → D) (hf : Continuous f) (hg : Continuous g)
    (hp : Piecewise M.K.space (fun y => (y,f y)))
    (W V : Set D) (hw : IsOpen W) (hv : IsOpen V) (hx : x.val ∈ W)
    (hl : ∀ y ∈ W, g (f y) = y ∧ f y ∈ V ∧ (0 ≤ f y j ↔ y ∈ cut M c) ∧
      (y ∈ cut M c → ((¬ 0 < f y j) ↔ y ∈ level M c)) )
    (hr : ∀ z ∈ V, g z ∈ W → f (g z) = z) :
    ∃ a : ModelChart (n+1) .halfSpace ↥(cut M c), x ∈ a.source ∧ Graph a ∧
      ∀ y ∈ a.source, (a y).val ∉ interior (modelSet (n+1) .halfSpace) ↔ y.val ∈ level M c := by
  obtain ⟨r,hrp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds hx)
  have sb : ball x.val r ⊆ W := ball_subset_closedBall.trans sub
  obtain ⟨a,ha,he⟩ := chart (B := modelSet (n+1) .halfSpace) x f g hf hg
    (ball x.val r) V isOpen_ball hv (mem_ball_self hrp)
    (fun y hy => ⟨(hl y (sb hy)).1,(hl y (sb hy)).2.1,(hl y (sb hy)).2.2.1⟩)
    (fun z hz h => hr z hz (sb h))
  refine ⟨a, ha.symm ▸ (show x ∈ Subtype.val ⁻¹' ball x.val r from mem_ball_self hrp), ?_, ?_⟩
  · obtain ⟨G,hG,cl,op⟩ := box x.val hrp
    let l := ((LinearMap.proj j : D →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ D D)).toAffineMap
    let P := (fun y => (y,f y)) '' M.K.space
    let Q := {z ∈ P | ∀ u ∈ G, 0 ≤ u z}
    let R := {z ∈ Q | 0 ≤ l z}
    have rep (z : D × D) : z ∈ R ↔ z.1 ∈ closedBall x.val r ∧ z.1 ∈ cut M c ∧ z.2 = f z.1 := by
      constructor
      · rintro ⟨⟨⟨y,_,rfl⟩,h⟩,k⟩
        have hy : y ∈ closedBall x.val r := (cl _).mp h
        exact ⟨hy,(hl y (sub hy)).2.2.1.mp k,rfl⟩
      · rintro ⟨h,k,e⟩
        exact ⟨⟨⟨z.1,k.1,Prod.ext rfl e.symm⟩,(cl z).mpr h⟩,
          show 0 ≤ z.2 j by rw [e]; exact (hl _ (sub h)).2.2.1.mpr k⟩
    refine ⟨R,G,clip (clips (Refinement.Poly.image hp) hG) l,hG,?_,?_,?_⟩
    · intro z hz w hw' e
      exact Prod.ext e (((rep z).mp hz).2.2.trans
        ((congrArg f e).trans ((rep w).mp hw').2.2.symm))
    · intro z hz w hw' e
      have inv (u : D × D) (h : u ∈ R) : g u.2 = u.1 := by
        rw [((rep u).mp h).2.2]
        exact (hl _ (sub ((rep u).mp h).1)).1
      exact Prod.ext ((inv z hz).symm.trans ((congrArg g e).trans (inv w hw'))) e
    · ext z
      constructor
      · rintro ⟨h,k⟩
        let y : ↥(cut M c) := ⟨z.1,((rep z).mp h).2.1⟩
        have hy : y ∈ a.source := by rw [ha]; exact (op z).mp k
        exact ⟨y,hy,Prod.ext rfl ((he y hy).trans ((rep z).mp h).2.2.symm)⟩
      · rintro ⟨y,hy,rfl⟩
        have h : y.val ∈ ball x.val r := by rw [ha] at hy; exact hy
        exact ⟨(rep _).mpr ⟨ball_subset_closedBall h,y.property,he y hy⟩,(op _).mpr h⟩
  · intro y hy
    rw [he y hy]
    change f y ∉ interior ((fun z : D => z j) ⁻¹' Ici 0) ↔ _
    rw [← (isOpenMap_eval j).preimage_interior_eq_interior_preimage
      (continuous_apply j), interior_Ici]
    rw [ha] at hy
    exact (hl y (sb hy)).2.2.2 y.property

private lemma straighten (d : D) (hd : d ≠ 0) :
    ∃ L : D ≃ₗ[ℝ] D, L d = 1 := by
  let a := LinearEquiv.toSpanNonzeroSingleton ℝ D d hd
  let b := LinearEquiv.toSpanNonzeroSingleton ℝ D 1 one_ne_zero
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have h := hL (a 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  exact ⟨L, by simpa [a,b] using h.symm⟩

private lemma boundaryChart (M : Model (n+1)) {c : ℝ} (x : ↥(cut M c))
    (ho : OrientedDomain M c) (hx : x.val ∈ level M c) :
    ∃ a : ModelChart (n+1) .halfSpace ↥(cut M c), x ∈ a.source ∧ Graph a ∧
      ∀ y ∈ a.source, (a y).val ∉ interior (modelSet (n+1) .halfSpace) ↔ y.val ∈ level M c := by
  obtain ⟨d,hd,U,hu,xu,su,shift⟩ := ho.2.2.2 x hx
  obtain ⟨L,hL⟩ := straighten d hd
  let B := L.toLinearMap.toAffineMap.comp (AffineMap.id ℝ D - AffineMap.const ℝ D x.val)
  let T (z : D) := x.val + L.symm z
  have be (y : D) : B y = L (y - x.val) := rfl
  have ht : Continuous T := continuous_const.add L.symm.toLinearMap.continuous_of_finiteDimensional
  let t (y : D) := c - M.height y - B y j
  let f (y : D) := B y + t y • (1 : D)
  let g (z : D) := T z + (c - M.height (T z) - z j) • d
  have hb := B.continuous_of_finiteDimensional
  have hf : Continuous f := hb.add (((continuous_const.sub M.height.continuous).sub
    ((continuous_apply j).comp hb)).smul continuous_const)
  have hg : Continuous g := ht.add (((continuous_const.sub (M.height.continuous.comp ht)).sub
    (continuous_apply j)).smul continuous_const)
  have fj (y : D) : f y j = c - M.height y := by
    simp [f,t]
  have tf (y : D) : T (f y) = y + t y • d := by
    have he : L.symm 1 = d := L.symm_apply_eq.mpr hL.symm
    simp only [T,f,be,map_add,map_smul,L.symm_apply_apply,he]
    abel
  have fx : T (f x) = x.val := by
    rw [tf]
    simp [t,be,hx.2]
  let V := T ⁻¹' U
  let W := U ∩ f ⁻¹' V
  have hv : IsOpen V := hu.preimage ht
  refine localChart M x f g hf hg ?_ W V (hu.inter (hv.preimage hf)) hv
    ⟨xu,show T (f x) ∈ U from fx.symm ▸ xu⟩ ?_ ?_
  · refine ⟨M.K.faces,M.finite,rfl,?_⟩
    intro s hs
    obtain ⟨a,ha⟩ := M.affine s hs
    let A := AffineMap.const ℝ D c - a - (LinearMap.proj j : D →ₗ[ℝ] ℝ).toAffineMap.comp B
    let R := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (1 : D)
    refine ⟨(AffineMap.id ℝ D).prod (B + R.toAffineMap.comp A),?_⟩
    intro y hy
    change (y,B y + (c - M.height y - B y j) • (1 : D)) =
      (y,B y + (c - a y - B y j) • (1 : D))
    rw [ha hy]
  · intro y hy
    have hky : y ∈ M.K.space := interior_subset (su hy.1)
    refine ⟨?_,hy.2,?_,?_⟩
    · have hty : T (f y) ∈ U := hy.2
      rw [tf] at hty
      unfold g
      rw [tf,shift y hy.1 _ hty,fj]
      rw [show c - (M.height y + t y) - (c - M.height y) = -t y by ring,neg_smul]
      abel
    · simp [fj,cut,hky]
    · intro h
      rw [fj]
      change (¬ 0 < c - M.height y) ↔ y ∈ M.K.space ∧ M.height y = c
      simp only [hky,true_and]
      constructor <;> intro e <;> linarith [h.2]
  · intro z hz hgz
    let u := c - M.height (T z) - z j
    have he : M.height (g z) = M.height (T z) + u := shift _ hz u hgz.1
    have bg : B (g z) = z + u • (1 : D) := by
      rw [be]
      change L (x.val + L.symm z + u • d - x.val) = _
      rw [show x.val + L.symm z + u • d - x.val = L.symm z + u • d by abel,
        map_add,L.apply_symm_apply,map_smul,hL]
    have tg : t (g z) = -u := by
      unfold t
      rw [he,bg]
      simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      unfold u
      ring
    unfold f
    rw [bg,tg,neg_smul]
    abel

private lemma interiorChart (M : Model (n+1)) {c : ℝ} (x : ↥(cut M c))
    (ho : OrientedDomain M c) (hx : x.val ∉ level M c) :
    ∃ a : ModelChart (n+1) .halfSpace ↥(cut M c), x ∈ a.source ∧ Graph a ∧
      ∀ y ∈ a.source, (a y).val ∉ interior (modelSet (n+1) .halfSpace) ↔ y.val ∈ level M c := by
  let v : D := 1 - x.val
  let W := interior M.K.space ∩ M.height ⁻¹' Iio c ∩ {y : D | 0 < (y + v) j}
  have hw : IsOpen W := (isOpen_interior.inter (isOpen_Iio.preimage M.height.continuous)).inter
    (isOpen_lt continuous_const ((continuous_apply j).comp (continuous_id.add continuous_const)))
  have hxc : M.height x < c :=
    lt_of_le_of_ne x.property.2 (fun h => hx ⟨x.property.1,h⟩)
  have xw : x.val ∈ W := ⟨⟨ho.2.1 x.property,hxc⟩,by
    change 0 < (x.val + (1 - x.val)) j
    rw [show x.val + (1 - x.val) = (1 : D) by abel]
    exact zero_lt_one⟩
  refine localChart M x (fun y => y + v) (fun z => z - v)
    (continuous_id.add continuous_const) (continuous_id.sub continuous_const)
    ?_ W univ hw isOpen_univ xw ?_ (fun z _ _ => sub_add_cancel z v)
  · exact ⟨M.K.faces,M.finite,rfl,fun _ _ => ⟨(AffineMap.id ℝ D).prod
      (AffineMap.id ℝ D + AffineMap.const ℝ D v), fun _ _ => rfl⟩⟩
  · intro y hy
    have lt : M.height y < c := hy.1.2
    have pos : 0 < (y + v) j := hy.2
    exact ⟨add_sub_cancel_right y v,mem_univ _,iff_of_true pos.le
      ⟨interior_subset hy.1.1,lt.le⟩, fun _ => iff_of_false (not_not.mpr pos)
        (fun h => lt.ne h.2)⟩

theorem exists_atlas {m : ℕ} (hm : 3 ≤ m) (M : Model m) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∃ A : TopologicalManifold m .halfSpace ↥(cut M c), ∀ a ∈ A.atlas,
      Graph a ∧ ∀ x ∈ a.source,
        (a x).val ∉ interior (modelSet m .halfSpace) ↔ x.val ∈ level M c := by
  cases m with
  | zero => omega
  | succ k =>
    let A : Set (ModelChart (k+1) .halfSpace ↥(cut M c)) :=
      {a | Graph a ∧ ∀ x ∈ a.source,
        (a x).val ∉ interior (modelSet (k+1) .halfSpace) ↔ x.val ∈ level M c}
    refine ⟨⟨inferInstance,inferInstance,A,?_⟩,fun _ h => h⟩
    intro x
    have ho := orientedDomain M h0 h1
    by_cases h : x.val ∈ level M c
    · obtain ⟨a,ha,hg⟩ := boundaryChart M x ho h
      exact ⟨a,hg,ha⟩
    · obtain ⟨a,ha,hg⟩ := interiorChart M x ho h
      exact ⟨a,hg,ha⟩

end IndexGeometry.TOP08.CutCharts
