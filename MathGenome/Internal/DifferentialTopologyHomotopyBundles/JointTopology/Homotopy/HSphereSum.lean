import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere

noncomputable section
namespace JointTopology.Homotopy.HSphereSum
open P202Specs.Topology Topology C1_1.Spec
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : X} {r : ℕ}

theorem word_replicate (q : CubeMap (r+1) p) (b : Bool) (n : ℕ) :
    cubeClass (Spec.word q (List.replicate n b)) =
      (if b then cubeClass q else (cubeClass q)⁻¹) ^ n := by
  obtain ⟨mul, one, inv⟩ := C1_1.operations.1 r X p
  induction n with
  | zero => simpa [Spec.word] using one
  | succ n ih =>
    rw [List.replicate_succ, pow_succ']
    change cubeClass (GenLoop.transAt 0 _ (Spec.word q (List.replicate n b))) = _
    rw [mul, ih]
    cases b <;> simp [inv]

theorem word_exists (q : CubeMap (r+1) p) (n : ℤ) :
    ∃ s, cubeClass (Spec.word q s) = cubeClass q ^ n := by
  cases n with
  | ofNat n => exact ⟨_, by simpa using word_replicate q true n⟩
  | negSucc n => exact ⟨_, by simpa [zpow_negSucc, inv_pow] using word_replicate q false (n+1)⟩

/-- Every endomorphism of a cyclic group acts by a single integer on all elements. -/
theorem scalar_action {G : Type} [Group G] (a : G) (ha : ∀ b, ∃ n : ℤ, b = a ^ n)
    (F : G →* G) : ∃ n : ℤ, ∀ b, F b = b ^ n := by
  obtain ⟨n,hn⟩ := ha (F a)
  refine ⟨n, fun b => ?_⟩
  obtain ⟨k,rfl⟩ := ha b
  rw [map_zpow, hn, ← zpow_mul, ← zpow_mul, mul_comm n]

theorem generation_of_cyclic
    (hc : ∀ (d : ℕ) (x : Sphere (d+2)), ∃ a : HigherPi (d+2) _ x,
      ∀ b, ∃ n : ℤ, b = a ^ n) : Spec.generation := by
  intro d x q hq hb hf f
  obtain ⟨a,ha⟩ := hc d x
  obtain ⟨n,hn⟩ := scalar_action a ha (higherInduced (d+1) f)
  have e := hn (cubeClass q)
  rw [C1_1.maps.{0,0,0}.1] at e
  obtain ⟨s,hs⟩ := word_exists q n
  obtain ⟨F,hF,hSur,_,hEq⟩ := HCubeSphere.descent (d+1) x q.val hq hb hf _ x
  have he (g) : F g = cubeMap g q := Subtype.ext (hF g)
  obtain ⟨g,hg⟩ := hSur (Spec.word q s)
  refine ⟨⟨n,e⟩, s, g, (he g).symm.trans hg, (hEq f g).1.mp ?_⟩
  rw [he f, hg, e, hs]

open Set Filter

/-- Collapse outside a prescribed open neighborhood by contracting the
complementary stereographic chart. The germ at the selected value is unchanged. -/
theorem collapse_target {m : ℕ} {x y : Sphere m} (hne : x ≠ y)
    {U : Set (Sphere m)} (ho : IsOpen U) (hy : y ∈ U) :
    ∃ H : C(I × Sphere m, Sphere m),
      (∀ z, H (0,z) = z) ∧ (∀ t, H (t,x) = x) ∧
      (∀ z ∉ U, H (1,z) = x) ∧
      (∀ᶠ z in 𝓝 y, ∀ t, H (t,z) = z) ∧
      (∀ t z, H (t,z) = y ↔ z = y) := by
  classical
  obtain ⟨V,vo,yV,hV⟩ := (isCompact_singleton (x := y)).exists_isOpen_closure_subset
    (ho.mem_nhdsSet.mpr (singleton_subset_iff.mpr hy))
  obtain ⟨φ,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    ho.isClosed_compl (disjoint_compl_right.mono_left hV)
  let e := stereographic (norm_eq_of_mem_sphere y)
  have src (z : Sphere m) : z ∈ e.source ↔ z ≠ y := Iff.rfl
  let L := fun (a : I × Sphere m) =>
    e a.2 + (a.1.val * φ a.2) • (e x - e a.2)
  let F := fun (a : I × Sphere m) => if a.2 = y then y else e.symm (L a)
  have fix (z : Sphere m) (hz : φ z = 0) (t : I) : F (t,z) = z := by
    by_cases h : z = y
    · simp [F,h]
    simp [F,h,L,hz,e.left_inv ((src z).mpr h)]
  have localfix : ∀ᶠ z in 𝓝 y, ∀ t, F (t,z) = z :=
    (vo.eventually_mem (yV (mem_singleton y))).mono fun z hz => fix z (h0 (subset_closure hz))
  have cf : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t,z⟩
    by_cases h : z = y
    · subst z
      exact continuous_snd.continuousAt.congr
        ((continuous_snd.continuousAt.eventually localfix).mono fun a ha => (ha a.1).symm)
    have ce : ContinuousAt (fun a : I × Sphere m => e a.2) (t,z) :=
      (e.continuousAt ((src z).mpr h)).comp continuous_snd.continuousAt
    have cl : ContinuousAt L (t,z) := ce.add
      (((continuous_subtype_val.comp continuous_fst).continuousAt.mul
        (φ.continuous.comp continuous_snd).continuousAt).smul (continuousAt_const.sub ce))
    refine ((e.symm.continuousAt (show L (t,z) ∈ e.target from mem_univ _)).comp cl).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ne_fun
      continuous_id continuous_const |>.eventually_mem (show z ≠ y from h))] with a ha
    exact (ite_eq_right (show a.2 ≠ y from ha)).symm
  refine ⟨⟨F,cf⟩, ?_, ?_, ?_, localfix, ?_⟩
  · intro z
    change F (0,z) = z
    by_cases h : z = y
    · simp [F,h]
    simp [F,h,L,e.left_inv ((src z).mpr h)]
  · intro t
    change F (t,x) = x
    simp [F,hne,L,e.left_inv ((src x).mpr hne)]
  · intro z hz
    have hn : z ≠ y := fun h => hz (h.symm ▸ hy)
    have hφ : φ z = 1 := h1 hz
    change F (1,z) = x
    simp [F,hn,L,hφ,add_sub_cancel,e.left_inv ((src x).mpr hne)]
  · intro t z
    change F (t,z) = y ↔ _
    by_cases h : z = y
    · simp [F,h]
    have hn := (src _).mp (e.map_target (show L (t,z) ∈ e.target from mem_univ _))
    simp [F,h,hn]

open Function
variable {n : ℕ}

/-- A cut on which the map is constant yields two cubes by clamping. -/
theorem cut_cube (f : CubeMap (r+1) p) (i : Fin (r+1)) (c : I)
    (hc : ∀ z, z i = c → f.val z = p) :
    ∃ a b : CubeMap (r+1) p,
      cubeClass f = cubeClass a * cubeClass b ∧
      (∀ z, a.val z = if z i < c then f.val z else p) ∧
      (∀ z, b.val z = if c < z i then f.val z else p) := by
  let A := fun z : UnitCube (r+1) => f.val (update z i (min (z i) c))
  let B := fun z : UnitCube (r+1) => f.val (update z i (max (z i) c))
  have ha (z) : A z = if z i < c then f.val z else p := by
    unfold A
    split
    · next h => rw [min_eq_left h.le, update_eq_self]
    · next h => rw [min_eq_right (le_of_not_gt h)]; exact hc _ (update_self ..)
  have hb (z) : B z = if c < z i then f.val z else p := by
    unfold B
    split
    · next h => rw [max_eq_left h.le, update_eq_self]
    · next h => rw [max_eq_right (le_of_not_gt h)]; exact hc _ (update_self ..)
  let a : CubeMap (r+1) p := ⟨⟨A,f.val.continuous.comp
    (continuous_id.update i ((continuous_apply i).min continuous_const))⟩,
    fun z hz => (ha z).trans (by simp [show f.val z = p from GenLoop.boundary f z hz])⟩
  let b : CubeMap (r+1) p := ⟨⟨B,f.val.continuous.comp
    (continuous_id.update i ((continuous_apply i).max continuous_const))⟩,
    fun z hz => (hb z).trans (by simp [show f.val z = p from GenLoop.boundary f z hz])⟩
  refine ⟨a,b,?_,ha,hb⟩
  rw [← (C1_1.operations.1 r X p).1 i]
  apply (C1_1.representatives.2 _ X p _ _).mpr
  let l : Path (0 : I) c := ⟨⟨fun s => min s c,continuous_id.min continuous_const⟩,
    min_eq_left bot_le,min_eq_right le_top⟩
  let u : Path c (1 : I) := ⟨⟨fun s => max s c,continuous_id.max continuous_const⟩,
    max_eq_right bot_le,max_eq_left le_top⟩
  let w := l.trans u
  let P := fun (t s : I) => projIcc (0 : ℝ) 1 zero_le_one
    ((1-t.val)*s.val + t.val*(w s).val)
  have hP (t s : I) (hs : w s = s) : P t s = s := by
    unfold P
    rw [hs, show (1-t.val)*s.val+t.val*s.val = s.val by ring, projIcc_of_mem _ s.property]
  let T := fun z : I × UnitCube (r+1) => update z.2 i (P z.1 (z.2 i))
  have hT : Continuous T := by
    apply continuous_snd.update
    unfold P
    fun_prop
  refine ⟨⟨⟨⟨f.val ∘ T, f.val.continuous.comp hT⟩, ?_, ?_⟩, ?_⟩⟩
  · intro z
    change f.val (update z i (P 0 (z i))) = _
    have H (s : I) : P 0 s = s := by simp [P,projIcc_of_mem _ s.property]
    rw [H,update_eq_self]
  · intro z
    have H (s : I) : P 1 s = w s := by simp [P,projIcc_of_mem _ (w s).property]
    change f.val (update z i (P 1 (z i))) = if (z i).val ≤ 1/2 then
      A (update z i (projIcc 0 1 zero_le_one (2*(z i).val))) else
      B (update z i (projIcc 0 1 zero_le_one (2*(z i).val-1)))
    rw [H, Path.trans_apply]
    split
    · next h =>
        have hm : 2*(z i).val ∈ Icc (0:ℝ) 1 := by
          constructor <;> linarith [(z i).property.1]
        rw [projIcc_of_mem _ hm]
        simp [A,l]
    · next h =>
        have hm : 2*(z i).val-1 ∈ Icc (0:ℝ) 1 := by
          constructor <;> linarith [(z i).property.2]
        rw [projIcc_of_mem _ hm]
        simp [B,u]
  · intro t z hz
    change f.val (update z i (P t (z i))) = f.val z
    refine Eq.trans (GenLoop.boundary f _ ?_) (GenLoop.boundary f z hz).symm
    obtain ⟨j,hj⟩ := hz
    refine ⟨j,?_⟩
    by_cases h : j = i
    · subst j
      rw [update_self]
      rcases hj with h|h
      · exact .inl (by rw [h,hP _ _ w.source])
      · exact .inr (by rw [h,hP _ _ w.target])
    · rwa [update_of_ne h]

variable {m : ℕ} {x y : Sphere m}

/-- Concentrate a cube on the complement of any closed set missing the fiber. -/
theorem concentrate (hne : x ≠ y) (f : CubeMap n x) {S : Set (UnitCube n)}
    (hs : IsClosed S) (hy : ∀ z ∈ S, f.val z ≠ y) :
    ∃ g : CubeMap n x, cubeClass f = cubeClass g ∧
      (∀ z ∈ S, g.val z = x) ∧ (∀ z, g.val z = y ↔ f.val z = y) ∧
      ∀ z, f.val z = y → g.val =ᶠ[𝓝 z] f.val := by
  obtain ⟨H,h0,hx,h1,hl,he⟩ := collapse_target hne
    (hs.isCompact.image f.val.continuous).isClosed.isOpen_compl
    (show y ∉ f.val '' S by rintro ⟨z,hz,e⟩; exact hy z hz e)
  let T : C(I × UnitCube n, Sphere m) :=
    ⟨fun a => H (a.1,f.val a.2),by fun_prop⟩
  have bd (t : I) (z) (hz : z ∈ CubeBoundary n) : T (t,z) = x := by
    change H (t,f.val z) = x
    rw [show f.val z = x from GenLoop.boundary f z hz,hx]
  let g : CubeMap n x := ⟨⟨fun z => T (1,z),by fun_prop⟩,bd 1⟩
  refine ⟨g,(C1_1.representatives.2 _ _ _ _ _).mpr
    ⟨⟨⟨T,fun z => h0 _,fun _ => rfl⟩,fun t z hz =>
      (bd t z hz).trans (GenLoop.boundary f z hz).symm⟩⟩,
    fun z hz => h1 _ (not_not.mpr (mem_image_of_mem _ hz)),fun z => he _ _,?_⟩
  intro z hz
  have h : Tendsto f.val (𝓝 z) (𝓝 y) := hz ▸ f.val.continuous.continuousAt
  exact (h.eventually hl).mono fun a ha => ha 1

private theorem separating_cut {s : Set (UnitCube n)} (hs : s.Finite)
    (hn : s.Nontrivial) :
    ∃ (i : Fin n) (c : I), (∀ z ∈ s, z i ≠ c) ∧
      (∃ z ∈ s, z i < c) ∧ ∃ z ∈ s, c < z i := by
  obtain ⟨a,ha,b,hb,ne⟩ := hn
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext ne)
  have H (u v : UnitCube n) (hu : u ∈ s) (hv : v ∈ s) (h : u i < v i) :
      ∃ c : I, (∀ z ∈ s, z i ≠ c) ∧
        (∃ z ∈ s, z i < c) ∧ ∃ z ∈ s, c < z i := by
    obtain ⟨c,hc,hc'⟩ := (Ioo_infinite h).exists_notMem_finite (hs.image fun z => z i)
    exact ⟨c,fun z hz e => hc' ⟨z,hz,e⟩,⟨u,hu,hc.1⟩,⟨v,hv,hc.2⟩⟩
  exact ⟨i,(lt_or_gt_of_ne hi).elim (H a b ha hb) (H b a hb ha)⟩

/-- Cut successively without moving any point of the selected fiber.
The class lies in any subgroup containing all the single-fiber contributions. -/
theorem finite_fiber (hne : x ≠ y) (G : Subgroup (HigherPi (r+1) _ x))
    (f : CubeMap (r+1) x) (hf : {z | f.val z = y}.Finite)
    (local_class : ∀ z, f.val z = y → ∀ a : CubeMap (r+1) x,
      (∀ w, a.val w = y ↔ w = z) → a.val =ᶠ[𝓝 z] f.val → cubeClass a ∈ G) :
    cubeClass f ∈ G := by
  classical
  generalize hk : {z | f.val z = y}.ncard = k
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    let s := {z | f.val z = y}
    by_cases hn : s.Subsingleton
    · rcases s.eq_empty_or_nonempty with he|⟨z,hz⟩
      · obtain ⟨g,e,b,_⟩ := concentrate hne f isClosed_univ
          (fun z _ h => (he ▸ (show z ∈ s from h) : z ∈ (∅ : Set (UnitCube (r+1)))))
        have eg : g = GenLoop.const := Subtype.ext (ContinuousMap.ext fun z => b z trivial)
        rw [e,eg,(C1_1.operations.1 r _ x).2.1]
        exact G.one_mem
      exact local_class z hz f (fun w => show w ∈ s ↔ w = z by
        rw [hn.eq_singleton_of_mem hz,mem_singleton_iff]) .rfl
    obtain ⟨i,c,avoid,⟨u,hu,lu⟩,⟨v,hv,lv⟩⟩ :=
      separating_cut hf (not_subsingleton_iff.mp hn)
    obtain ⟨g,e,cut,ge,gl⟩ := concentrate hne f
      (isClosed_eq (continuous_apply i) (continuous_const (y := c)))
      (fun z hz h => avoid z h hz)
    obtain ⟨a,b,mul,ha,hb⟩ := cut_cube g i c cut
    have part (d : CubeMap (r+1) x) (U : Set (UnitCube (r+1))) (ho : IsOpen U)
        (w : UnitCube (r+1)) (hw : w ∈ s) (out : w ∉ U)
        (hd : ∀ z, d.val z = if z ∈ U then g.val z else x) : cubeClass d ∈ G := by
      have eq (z) : d.val z = y ↔ z ∈ U ∧ f.val z = y := by
        rw [hd]
        split <;> simp_all only [true_and, false_and]
      have sub : {z | d.val z = y} ⊂ s := by
        refine ⟨fun z hz => ((eq z).mp hz).2,fun h => out ((eq w).mp (h hw)).1⟩
      apply ih _ ((ncard_lt_ncard sub hf).trans_eq hk) d (hf.subset sub.1) _ rfl
      intro z hz a he he'
      obtain ⟨hzU,hzy⟩ := (eq z).mp hz
      apply local_class z hzy a he
      refine he'.trans (EventuallyEq.trans ?_ (gl z hzy))
      filter_upwards [ho.mem_nhds hzU] with t ht
      rw [hd,ite_eq_left ht]
    rw [e,mul]
    exact G.mul_mem (part a _ (isOpen_lt (continuous_apply i) continuous_const) v hv
      (not_lt.mpr lv.le) ha) (part b _ (isOpen_lt continuous_const (continuous_apply i))
      u hu (not_lt.mpr lu.le) hb)

theorem post_collapse (H : C(I × Sphere m, Sphere m))
    (h0 : ∀ z, H (0,z) = z) (hx : ∀ t, H (t,x) = x) (f g : CubeMap n x)
    (hg : ∀ z, g.val z = H (1,f.val z)) : cubeClass f = cubeClass g := by
  let T : C(I × UnitCube n, Sphere m) :=
    ⟨fun a => H (a.1,f.val a.2),by fun_prop⟩
  apply (C1_1.representatives.2 _ _ _ _ _).mpr
  refine ⟨⟨⟨T,fun z => h0 _,fun z => (hg z).symm⟩,?_⟩⟩
  intro t z hz
  change H (t,f.val z) = f.val z
  rw [show f.val z = x from GenLoop.boundary f z hz,hx]

theorem same_germ (hne : x ≠ y) (f g : CubeMap n x)
    (h : ∀ z, f.val z = y ∨ g.val z = y → f.val =ᶠ[𝓝 z] g.val) :
    cubeClass f = cubeClass g := by
  let S := (interior {z | f.val z = g.val z})ᶜ
  have hs : IsCompact S := isOpen_interior.isClosed_compl.isCompact
  let U := (f.val '' S ∪ g.val '' S)ᶜ
  have hu : IsOpen U := ((hs.image f.val.continuous).union
    (hs.image g.val.continuous)).isClosed.isOpen_compl
  have hy : y ∈ U := by
    rintro (⟨z,hz,e⟩|⟨z,hz,e⟩)
    · exact hz (mem_interior_iff_mem_nhds.mpr (h z (.inl e)))
    · exact hz (mem_interior_iff_mem_nhds.mpr (h z (.inr e)))
  obtain ⟨H,h0,hx,h1,_⟩ := collapse_target hne hu hy
  let a : CubeMap n x := ⟨⟨fun z => H (1,f.val z),by fun_prop⟩,by
    intro z hz
    change H (1,f.val z) = x
    rw [show f.val z = x from GenLoop.boundary f z hz,hx]⟩
  refine (post_collapse H h0 hx f a (fun _ => rfl)).trans
    (post_collapse H h0 hx g a ?_).symm
  intro z
  change H (1,f.val z) = H (1,g.val z)
  by_cases hz : z ∈ S
  · exact (h1 _ (not_not.mpr (.inl (mem_image_of_mem _ hz)))).trans
      (h1 _ (not_not.mpr (.inr (mem_image_of_mem _ hz)))).symm
  rw [show f.val z = g.val z from interior_subset (s := {w | f.val w = g.val w}) (a := z) (not_not.mp hz)]


private theorem boundary_closed (n : ℕ) : IsClosed (CubeBoundary n) := by
  change IsClosed {z : UnitCube n | ∃ i, z i = 0 ∨ z i = 1}
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

/-- Realize a family defined on a compact region, keeping only its germs
at the selected value. The same target collapse works at every time. -/
theorem realize_family (hne : x ≠ y) {K : Set (UnitCube n)} (hk : IsClosed K)
    (F : I × UnitCube n → Sphere m) (cf : ContinuousOn F (univ ×ˢ K))
    (avoid : ∀ t z, z ∈ K → F (t,z) = y → z ∈ interior K ∧ z ∉ CubeBoundary n) :
    ∃ a : I → CubeMap n x, cubeClass (a 0) = cubeClass (a 1) ∧
      (∀ t z, (a t).val z = y ↔ z ∈ K ∧ F (t,z) = y) ∧
      ∀ t z, z ∈ K → F (t,z) = y → (a t).val =ᶠ[𝓝 z] (fun w => F (t,w)) := by
  classical
  let D := K ∩ ((interior K)ᶜ ∪ CubeBoundary n)
  have hd : IsClosed D := hk.inter (isOpen_interior.isClosed_compl.union (boundary_closed n))
  have sub : univ ×ˢ D ⊆ (univ : Set I) ×ˢ K := prod_mono Subset.rfl inter_subset_left
  have hu := ((isCompact_univ.prod hd.isCompact).image_of_continuousOn
    (cf.mono sub)).isClosed.isOpen_compl
  have hy : y ∉ F '' (univ ×ˢ D) := by
    rintro ⟨⟨t,z⟩,⟨_,hz,h⟩,e⟩
    obtain ⟨hi,hb⟩ := avoid t z hz e
    exact h.elim (fun hn => hn hi) hb
  obtain ⟨H,_,_,h1,hl,he⟩ := collapse_target hne hu hy
  let T := (univ ×ˢ K).piecewise (fun p => H (1,F p)) (fun _ => x)
  have out (t : I) (z) (hz : z ∈ D) : H (1,F (t,z)) = x :=
    h1 _ (not_not.mpr ⟨(t,z),⟨trivial,hz⟩,rfl⟩)
  have ct : Continuous T := by
    apply continuous_piecewise
    · rintro ⟨t,z⟩ hz
      rw [frontier, (isClosed_univ.prod hk).closure_eq, interior_prod_eq, interior_univ] at hz
      exact out t z ⟨hz.1.2,.inl fun h => hz.2 ⟨trivial,h⟩⟩
    · rw [(isClosed_univ.prod hk).closure_eq]
      exact H.continuous.comp_continuousOn (continuousOn_const.prodMk cf)
    · exact continuousOn_const
  have bd (t : I) (z) (hz : z ∈ CubeBoundary n) : T (t,z) = x := by
    by_cases k : z ∈ K
    · exact (piecewise_eq_of_mem _ _ _ (show (t,z) ∈ univ ×ˢ K from ⟨trivial,k⟩)).trans
        (out t z ⟨k,.inr hz⟩)
    simp [T,k]
  let a (t : I) : CubeMap n x :=
    ⟨⟨fun z => T (t,z),ct.comp (continuous_const.prodMk continuous_id)⟩,bd t⟩
  refine ⟨a,(C1_1.representatives.2 _ _ _ _ _).mpr
    ⟨⟨⟨⟨T,ct⟩,fun _ => rfl,fun _ => rfl⟩,fun t z hz => (bd t z hz).trans (bd 0 z hz).symm⟩⟩,?_,?_⟩
  · intro t z
    change T (t,z) = y ↔ _
    by_cases k : z ∈ K <;> simp [T,k,he,hne]
  · intro t z k e
    have hK := mem_interior_iff_mem_nhds.mp (avoid t z k e).1
    have c : ContinuousAt F (t,z) := cf.continuousAt (prod_mem_nhds univ_mem hK)
    have ht : Tendsto (fun w => F (t,w)) (𝓝 z) (𝓝 y) := by
      rw [← e]
      exact c.comp (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hK,ht.eventually hl] with w hw hw'
    change T (t,w) = F (t,w)
    simp [T,hw,hw']
open MeasureTheory Metric
abbrev V (n : ℕ) := Fin n → ℝ
def coords (z : UnitCube n) : V n := fun i => (z i).val
theorem coords_cont : Continuous (coords (n := n)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
theorem coords_inj : Injective (coords (n := n)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

/-- Extend chart coordinates to the ambient vector space and approximate
smoothly. Equal-dimensional Sard allows an arbitrarily small translation
so that the origin is a regular value. -/
theorem regular_approx {K : Set (UnitCube n)} (hk : IsClosed K)
    (f : UnitCube n → V n) (cf : ContinuousOn f K) :
    ∃ g : V n → V n, Continuous g ∧ (∀ z ∈ K, ‖g (coords z) - f z‖ < 1) ∧
      ∀ z, g z = 0 → ∃ A : V n ≃L[ℝ] V n, HasFDerivAt g (A : V n →L[ℝ] V n) z := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  have emb : IsClosedEmbedding (fun z : K => coords z.val) :=
    (coords_cont.comp continuous_subtype_val).isClosedEmbedding (coords_inj.comp Subtype.val_injective)
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension' emb
    (⟨_,continuousOn_iff_continuous_domRestrict.mp cf⟩ : C(K,V n))
  obtain ⟨G,cG,close,_⟩ := F.continuous.exists_contDiff_approx 1
    (continuous_const (y := (1/2 : ℝ))) (fun _ => by norm_num)
  have diff := cG.differentiable (by simp)
  let S := {z | (fderiv ℝ G z).det = 0}
  have null : Measure.addHaar (G '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ G) _
      (fun z _ => (diff z).hasFDerivAt.hasFDerivWithinAt) (fun z hz => hz)
  have hn : ¬ball (0 : V n) (1/2) ⊆ G '' S := by
    intro h
    exact (measure_ball_pos Measure.addHaar _ (by norm_num : (0:ℝ) < 1/2)).not_ge
      ((measure_mono h).trans_eq null)
  obtain ⟨a,ha,hout⟩ := not_subset.mp hn
  refine ⟨fun z => G z - a,cG.continuous.sub continuous_const,?_,?_⟩
  · intro z hz
    have e : F (coords z) = f z := congrFun hF ⟨z,hz⟩
    have h := close (coords z)
    rw [dist_eq_norm,e] at h
    rw [mem_ball,dist_zero_right] at ha
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro z hz
    have hdet : (fderiv ℝ G z).det ≠ 0 := fun h => hout ⟨z,h,sub_eq_zero.mp hz⟩
    exact ⟨(LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv,
      (diff z).hasFDerivAt.sub_const a⟩

/-- Straightening at a regular zero has no other zero in a uniform neighborhood. -/
theorem regular_straighten {g : V n → V n} {z : V n} (hz : g z = 0)
    {A : V n ≃L[ℝ] V n} (ha : HasFDerivAt g (A : V n →L[ℝ] V n) z) :
    ∀ᶠ w in 𝓝 z, ∀ t : I,
      A (w-z) + t.val • (g w - A (w-z)) = 0 ↔ w = z := by
  let C : ℝ := ‖(A.symm : V n →L[ℝ] V n)‖₊
  have cp : 0 < C + 1 := by unfold C; positivity
  filter_upwards [ha.isLittleO.bound (by positivity : 0 < (C+1)⁻¹)] with w hw
  change ‖g w - g z - A (w-z)‖ ≤ _ at hw
  rw [hz,sub_zero] at hw
  intro t
  constructor
  · intro h
    have e : ‖A (w-z)‖ = ‖t.val • (g w - A (w-z))‖ := by
      exact (congrArg norm (eq_neg_of_add_eq_zero_left h)).trans (norm_neg _)
    have le := A.antilipschitzWith.le_mul_dist w z
    rw [dist_eq_norm,dist_eq_norm,← map_sub] at le
    change ‖w-z‖ ≤ C * ‖A (w-z)‖ at le
    rw [norm_smul,Real.norm_of_nonneg t.property.1] at e
    have hh := (le_of_eq e).trans ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hw)
    rw [le_inv_mul_iff₀ cp] at hh
    have h0 : ‖A (w-z)‖ = 0 := by nlinarith [norm_nonneg (A (w-z))]
    exact sub_eq_zero.mp (A.map_eq_zero_iff.mp (norm_eq_zero.mp h0))
  · rintro rfl
    simp [hz]

variable (e : V n → Sphere m) (he : IsOpenEmbedding e) (hx : x ∉ range e)
include he hx

theorem regular_representative (f : CubeMap n x) :
    ∃ (b : CubeMap n x) (g : V n → V n), cubeClass f = cubeClass b ∧
      Continuous g ∧ {z | b.val z = e 0}.Finite ∧
      ∀ z, b.val z = e 0 → g (coords z) = 0 ∧
        (∃ A : V n ≃L[ℝ] V n, HasFDerivAt g (A : V n →L[ℝ] V n) (coords z)) ∧
        b.val =ᶠ[𝓝 z] fun w => e (g (coords w)) := by
  have ne : x ≠ e 0 := fun h => hx ⟨0,h.symm⟩
  let K := f.val ⁻¹' (e '' closedBall 0 1)
  have hk : IsClosed K := ((isCompact_closedBall _ _).image he.continuous).isClosed.preimage
    f.val.continuous
  let u := invFun e ∘ f.val
  have hu (z) (hz : z ∈ K) : e (u z) = f.val z ∧ ‖u z‖ ≤ 1 := by
    obtain ⟨v,hv,eq⟩ := hz
    have h : u z = v := by change invFun e (f.val z) = v; rw [← eq]; exact leftInverse_invFun he.injective v
    rw [h]
    exact ⟨eq,mem_closedBall_zero_iff.mp hv⟩
  have cu : ContinuousOn u K :=
    he.isEmbedding.isInducing.continuousOn_iff.mpr (f.val.continuous.continuousOn.congr
      fun z hz => (hu z hz).1)
  have inside (z) (hz : z ∈ K) (h : ‖u z‖ < 1) :
      z ∈ interior K ∧ z ∉ CubeBoundary n := by
    constructor
    · have o := (he.isOpenMap _ (isOpen_ball (x := (0 : V n)) (ε := 1))).preimage f.val.continuous
      exact interior_maximal (preimage_mono (image_mono ball_subset_closedBall)) o
        (show z ∈ f.val ⁻¹' (e '' ball 0 1) from ⟨u z,mem_ball_zero_iff.mpr h,(hu z hz).1⟩)
    · exact fun hb => hx ⟨u z,(hu z hz).1.trans (GenLoop.boundary f z hb)⟩
  obtain ⟨g,cg,close,reg⟩ := regular_approx hk u cu
  let L := fun p : I × UnitCube n => u p.2 + p.1.val • (g (coords p.2) - u p.2)
  have cU : ContinuousOn (fun p : I × UnitCube n => u p.2) (univ ×ˢ K) :=
    cu.comp continuous_snd.continuousOn fun _ h => h.2
  have cL : ContinuousOn (e ∘ L) (univ ×ˢ K) :=
    he.continuous.comp_continuousOn (cU.add ((continuous_subtype_val.comp
      continuous_fst).continuousOn.smul
        ((cg.comp (coords_cont.comp continuous_snd)).continuousOn.sub cU)))
  have avoid (t : I) z (hz : z ∈ K) (h : e (L (t,z)) = e 0) :
      z ∈ interior K ∧ z ∉ CubeBoundary n := by
    apply inside z hz
    have hh : u z + t.val • (g (coords z) - u z) = 0 := he.injective h
    have hh' := (congrArg norm (eq_neg_of_add_eq_zero_left hh)).trans (norm_neg _)
    rw [norm_smul,Real.norm_of_nonneg t.property.1] at hh'
    exact hh'.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (close z hz))
  obtain ⟨a,ae,af,al⟩ := realize_family ne hk _ cL avoid
  have init : cubeClass f = cubeClass (a 0) := by
    apply same_germ ne
    intro z h
    have hh : z ∈ K ∧ (e ∘ L) (0,z) = e 0 := by
      rcases h with h|h
      · have k : z ∈ K := ⟨0,mem_closedBall_self (by norm_num),h.symm⟩
        exact ⟨k,by simp [L,(hu z k).1,h]⟩
      exact (af _ _).mp h
    refine EventuallyEq.trans ?_ (al _ _ hh.1 hh.2).symm
    filter_upwards [mem_interior_iff_mem_nhds.mp (avoid _ _ hh.1 hh.2).1] with w hw
    simp [L,(hu w hw).1]
  have final (z) (hz : (a 1).val z = e 0) :
      g (coords z) = 0 ∧
        (∃ A : V n ≃L[ℝ] V n, HasFDerivAt g (A : V n →L[ℝ] V n) (coords z)) ∧
        (a 1).val =ᶠ[𝓝 z] fun w => e (g (coords w)) := by
    obtain ⟨k,h⟩ := (af _ _).mp hz
    have zero : g (coords z) = 0 := he.injective (by simpa [L] using h)
    exact ⟨zero,reg _ zero,by simpa [L] using al 1 z k h⟩
  refine ⟨a 1,g,init.trans ae,cg,?_,final⟩
  apply (isClosed_eq (a 1).val.continuous continuous_const).isCompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro z hz
  obtain ⟨zero,⟨A,ha⟩,_⟩ := final z hz
  obtain ⟨U,hU,ho,hzU⟩ := _root_.mem_nhds_iff.mp
    (coords_cont.continuousAt.eventually (regular_straighten zero ha))
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hzU,hz⟩)⟩
  rintro w ⟨hw,hw'⟩
  exact coords_inj ((hU hw 1).mp (by simp [(final w hw').1]))

omit he hx in
def Model (a : CubeMap n x) (z : UnitCube n) (L : V n → V n) : Prop :=
  (∀ w, a.val w = e 0 ↔ w = z) ∧
  a.val =ᶠ[𝓝 z] fun w => e (L (coords w - coords z))

omit he in
theorem model_unique {a b : CubeMap n x} {z : UnitCube n} {L : V n → V n}
    (ha : Model e a z L) (hb : Model e b z L) : cubeClass a = cubeClass b := by
  apply same_germ (show x ≠ e 0 from fun h => hx ⟨_,h.symm⟩)
  intro w hw
  have : w = z := hw.elim (ha.1 w).mp (hb.1 w).mp
  subst w
  exact ha.2.trans hb.2.symm

theorem linearize (a : CubeMap n x) (z : UnitCube n) (g : V n → V n)
    (cg : Continuous g) (hz : g (coords z) = 0) (A : V n ≃L[ℝ] V n)
    (ha : HasFDerivAt g (A : V n →L[ℝ] V n) (coords z))
    (fiber : ∀ w, a.val w = e 0 ↔ w = z)
    (germ : a.val =ᶠ[𝓝 z] fun w => e (g (coords w))) :
    ∃ b : CubeMap n x, Model e b z A ∧ cubeClass b = cubeClass a := by
  have ne : x ≠ e 0 := fun h => hx ⟨_,h.symm⟩
  have nz : z ∉ CubeBoundary n := fun h =>
    ne ((GenLoop.boundary a z h).symm.trans ((fiber z).mpr rfl))
  let L := fun w => A (coords w - coords z)
  let F := fun p : I × UnitCube n => e (L p.2 + p.1.val • (g (coords p.2) - L p.2))
  have cl : Continuous L := A.continuous.comp (coords_cont.sub continuous_const)
  have cf : Continuous F := by
    unfold F
    have := he.continuous
    have := coords_cont (n := n)
    fun_prop
  obtain ⟨K,hK,ck,ki⟩ := exists_mem_nhds_isClosed_subset
    (coords_cont.continuousAt.eventually (regular_straighten hz ha))
  have zero (t : I) w (hw : w ∈ K) : F (t,w) = e 0 ↔ w = z :=
    he.injective.eq_iff.trans ((ki hw t).trans coords_inj.eq_iff)
  obtain ⟨b,be,bf,bl⟩ := realize_family ne ck F cf.continuousOn
    (fun t w hw h => by
      rw [(zero t w hw).mp h]
      exact ⟨mem_interior_iff_mem_nhds.mpr hK,nz⟩)
  have k := mem_of_mem_nhds hK
  have fib (t w) : (b t).val w = e 0 ↔ w = z :=
    (bf t w).trans ⟨fun h => (zero t w h.1).mp h.2,
      by rintro rfl; exact ⟨k,(zero _ _ k).mpr rfl⟩⟩
  have loc (t) := bl t z k ((zero _ _ k).mpr rfl)
  refine ⟨b 0,⟨fib 0,by simpa [F,L] using loc 0⟩,be.trans (same_germ ne _ _ ?_)⟩
  intro w h
  rw [h.elim (fib 1 w).mp (fiber w).mp]
  exact EventuallyEq.trans (by simpa [F] using loc 1) germ.symm

theorem move_model (c : I → UnitCube n) (cc : Continuous c)
    (hc : ∀ t, c t ∉ CubeBoundary n)
    (L : I → V n → V n) (cl : Continuous (uncurry L))
    (hl : ∀ t v, L t v = 0 ↔ v = 0) :
    ∃ a b : CubeMap n x, Model e a (c 0) (L 0) ∧ Model e b (c 1) (L 1) ∧
      cubeClass a = cubeClass b := by
  have ne : x ≠ e 0 := fun h => hx ⟨_,h.symm⟩
  let F := fun p : I × UnitCube n => e (L p.1 (coords p.2 - coords (c p.1)))
  have cf : Continuous F := he.continuous.comp (cl.comp (continuous_fst.prodMk
    ((coords_cont.comp continuous_snd).sub (coords_cont.comp (cc.comp continuous_fst)))))
  have zero (t w) : F (t,w) = e 0 ↔ w = c t :=
    he.injective.eq_iff.trans ((hl _ _).trans (sub_eq_zero.trans coords_inj.eq_iff))
  obtain ⟨a,ae,af,al⟩ := realize_family ne isClosed_univ F cf.continuousOn
    (fun t w _ h => by rw [(zero t w).mp h]; exact ⟨by simp,hc t⟩)
  have model (t) : Model e (a t) (c t) (L t) :=
    ⟨fun w => (af t w).trans ((and_iff_right trivial).trans (zero t w)),
      al t _ trivial ((zero _ _).mpr rfl)⟩
  exact ⟨_,_,model 0,model 1,ae⟩

omit he hx
def mid (n : ℕ) : UnitCube n := fun _ => ⟨1/2,by constructor <;> norm_num⟩
theorem mid_inside : mid n ∉ CubeBoundary n := by
  rintro ⟨i,h|h⟩ <;> have hh := congrArg Subtype.val h <;> norm_num [mid] at hh

variable [NeZero n]
def Good (G : Subgroup (HigherPi n _ x)) (L : V n → V n) : Prop :=
  ∃ a : CubeMap n x, Model e a (mid n) L ∧ cubeClass a ∈ G

variable (G : Subgroup (HigherPi n _ x))

include he hx in
theorem deform (L : I → V n → V n) (cl : Continuous (uncurry L))
    (hl : ∀ t v, L t v = 0 ↔ v = 0) (h : Good e G (L 0)) : Good e G (L 1) := by
  obtain ⟨a,b,ha,hb,eq⟩ := move_model e he hx (fun _ => mid n) continuous_const
    (fun _ => mid_inside) L cl hl
  obtain ⟨d,hd,mem⟩ := h
  exact ⟨b,hb,by rw [← eq,model_unique e hx ha hd]; exact mem⟩

include he hx in
theorem shift (z : UnitCube n) (hz : z ∉ CubeBoundary n)
    (A : V n ≃L[ℝ] V n) (h : Good e G A) (a : CubeMap n x) (ha : Model e a z A) :
    cubeClass a ∈ G := by
  let c : I → UnitCube n := fun t i => ⟨(1-t.val)/2 + t.val*(z i).val, by
    constructor <;> nlinarith [t.property.1,t.property.2,(z i).property.1,(z i).property.2]⟩
  have cc : Continuous c := by unfold c; fun_prop
  have hc (t) : c t ∉ CubeBoundary n := by
    rintro ⟨i,h⟩
    have lo : 0 < (z i).val := lt_of_le_of_ne (z i).property.1
      (fun h => hz ⟨i,.inl (Subtype.ext h.symm)⟩)
    have hi : (z i).val < 1 := lt_of_le_of_ne (z i).property.2
      (fun h => hz ⟨i,.inr (Subtype.ext h)⟩)
    rcases h with h|h <;> have hh := congrArg Subtype.val h <;>
      simp [c] at hh <;> nlinarith [t.property.1,t.property.2]
  obtain ⟨b,d,hb,hd,eq⟩ := move_model e he hx c cc hc (fun _ => A)
    (A.continuous.comp continuous_snd) (fun _ _ => A.map_eq_zero_iff)
  have h0 : c 0 = mid n := by ext i; simp [c,mid]
  have h1 : c 1 = z := by ext i; simp [c]
  rw [h0] at hb
  rw [h1] at hd
  obtain ⟨u,hu,mem⟩ := h
  rw [model_unique e hx ha hd,← eq,model_unique e hx hb hu]
  exact mem

def flipCoord (i : Fin n) (v : V n) : V n := fun j => if j = i then -v j else v j

theorem reverse_good {d : ℕ} (E : V (d+1) → Sphere m)
    (H : Subgroup (HigherPi (d+1) _ x)) (L : V (d+1) → V (d+1))
    (i : Fin (d+1)) (h : Good E H L) : Good E H (L ∘ flipCoord i) := by
  obtain ⟨a,⟨af,al⟩,ha⟩ := h
  refine ⟨GenLoop.symmAt i a,⟨?_,?_⟩,?_⟩
  · intro z
    let R : UnitCube (d+1) → UnitCube (d+1) :=
      fun w j => if j = i then unitInterval.symm (w i) else w j
    have inv (w) : R (R w) = w := by
      funext j
      by_cases hj : j = i <;> simp [R,hj]
    have hm : R (mid _) = mid _ := by
      ext j
      by_cases hj : j = i <;> norm_num [R,hj,mid]
    exact (af (R z)).trans (by constructor; intro h; exact (show LeftInverse R R from inv).injective (h.trans hm.symm); rintro rfl; exact hm)
  · let R : UnitCube (d+1) → UnitCube (d+1) :=
      fun w j => if j = i then unitInterval.symm (w i) else w j
    have cr : Continuous R := by
      apply continuous_pi
      intro j
      unfold R
      by_cases hj : j = i <;> simp [hj] <;> fun_prop
    have hm : R (mid _) = mid _ := by
      ext j
      by_cases hj : j = i <;> norm_num [R,hj,mid]
    have ht : Tendsto R (𝓝 (mid _)) (𝓝 (mid _)) := by
      have h : Tendsto R (𝓝 (mid _)) (𝓝 (R (mid _))) := cr.continuousAt
      rwa [hm] at h
    filter_upwards [ht.eventually al] with w hw
    change a.val (R w) = E (L (flipCoord i (coords w - coords (mid _))))
    rw [hw]
    congr 2
    funext j
    by_cases hj : j = i <;> simp [R,hj,coords,mid,flipCoord]; ring
  · rw [(C1_1.operations.1 d _ x).2.2]
    exact H.inv_mem ha
open Matrix

omit [NeZero n] in
private theorem mat_zero (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) (v : V n) :
    M *ᵥ v = 0 ↔ v = 0 := by
  have hi : Injective M.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
  simpa using (show M *ᵥ v = M *ᵥ 0 ↔ v = 0 from hi.eq_iff)

include he hx in
theorem diagonal_good (B : V n → V n) (cb : Continuous B)
    (hb : ∀ v, B v = 0 ↔ v = 0) (good : Good e G B) (D : V n)
    (hd : (Matrix.diagonal D).det ≠ 0) : Good e G (B ∘ (Matrix.diagonal D).mulVec) := by
  have dn (i) : D i ≠ 0 := by
    intro h
    exact hd (by rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h)
  let d := fun (t : I) i => 1 - t.val + t.val * |D i|
  have pos (t i) : 0 < d t i := by
    unfold d
    rcases t.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos h (abs_pos.mpr (dn i)))
  let L := fun (t : I) (v : V n) => B (fun i => d t i * v i)
  have cl : Continuous (uncurry L) := by
    apply cb.comp (f := fun p : I × V n => fun i => d p.1 i * p.2 i)
    unfold d
    fun_prop
  have hl (t v) : L t v = 0 ↔ v = 0 := by
    unfold L
    rw [hb,funext_iff,funext_iff (f := v)]
    simp [mul_eq_zero,(pos t _).ne']
  have h0 : L 0 = B := by ext v i; simp [L,d]
  have h1 := deform e he hx G L cl hl (h0.symm ▸ good)
  let F := fun (s : Finset (Fin n)) (v : V n) =>
    B (fun i => if i ∈ s then -(|D i| * v i) else |D i| * v i)
  have hs (s) : Good e G (F s) := by
    induction s using Finset.induction_on with
    | empty => simpa [F,L,d] using h1
    | @insert i s hi ih =>
      have eq : F (insert i s) = F s ∘ flipCoord i := by
        funext v
        simp only [F,Function.comp_apply]
        congr 1
        funext j
        by_cases hj : j = i <;> simp [hj,hi,flipCoord]
      rw [eq]
      have rev : ∀ (k : ℕ) [NeZero k] (E : V k → Sphere m)
          (H : Subgroup (HigherPi k _ x)) (T : V k → V k) (j : Fin k),
          Good E H T → Good E H (T ∘ flipCoord j) := by
        rintro (_|k) _ E H T j
        · exact Fin.elim0 j
        exact reverse_good E H T j
      exact rev n e G _ i ih
  let s := Finset.univ.filter fun i => D i < 0
  have eq : B ∘ (Matrix.diagonal D).mulVec = F s := by
    funext v
    simp only [F,Function.comp_apply]
    congr 1
    funext j
    rw [mulVec_diagonal]
    by_cases h : D j < 0
    · simp [s,h,abs_of_neg h]
    simp [s,h,abs_of_nonneg (le_of_not_gt h)]
  rw [eq]
  exact hs _

include he hx in
/-- Reduce frames by elementary matrices. Precomposition by a shear
is homotopic to doing nothing. The diagonal case uses cube reversals. -/
theorem matrix_good (M : Matrix (Fin n) (Fin n) ℝ) (hm : M.det ≠ 0) :
    ∀ B : V n → V n, Continuous B → (∀ v, B v = 0 ↔ v = 0) →
      Good e G B → Good e G (B ∘ M.mulVec) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun N => ∀ B : V n → V n,
    Continuous B → (∀ v, B v = 0 ↔ v = 0) → Good e G B → Good e G (B ∘ N.mulVec)) M hm ?_ ?_ ?_
  · intro D hd B cb hb h
    exact diagonal_good e he hx G B cb hb h D hd
  · intro u B cb hb h
    let T := fun t : I => (⟨u.i,u.j,u.hij,t.val*u.c⟩ : TransvectionStruct (Fin n) ℝ).toMatrix
    have ct : Continuous T := by
      apply continuous_matrix
      intro i j
      simp only [T,TransvectionStruct.toMatrix,transvection,Matrix.add_apply,Matrix.single_apply]
      split <;> fun_prop
    let L := fun t => B ∘ (T t).mulVec
    have cl : Continuous (uncurry L) := cb.comp ((ct.comp continuous_fst).matrix_mulVec continuous_snd)
    have hl (t v) : L t v = 0 ↔ v = 0 := (hb _).trans (mat_zero _ (by unfold T; rw [TransvectionStruct.det]; exact one_ne_zero) v)
    have h0 : L 0 = B := by funext v; simp [L,T]
    have h1 : L 1 = B ∘ u.toMatrix.mulVec := by simp [L,T,TransvectionStruct.toMatrix]
    rw [← h1]
    exact deform e he hx G L cl hl (h0.symm ▸ h)
  · intro A D ha hd ia id' B cb hb h
    have ca : Continuous (B ∘ A.mulVec) :=
      cb.comp (continuous_const.matrix_mulVec continuous_id)
    have hz (v) : (B ∘ A.mulVec) v = 0 ↔ v = 0 := (hb _).trans (mat_zero A ha v)
    have H := id' _ ca hz (ia B cb hb h)
    have eq : (B ∘ A.mulVec) ∘ D.mulVec = B ∘ (A * D).mulVec := by
      funext v
      simp [mulVec_mulVec]
    exact eq ▸ H

include he hx in
theorem frame_good (A : V n ≃L[ℝ] V n) (h : Good e G id) : Good e G A := by
  let M := LinearMap.toMatrix' A.toLinearEquiv.toLinearMap
  have det : M.det ≠ 0 := by
    unfold M
    rw [LinearMap.det_toMatrix']
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp
      ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr A.injective))).ne_zero
  have eq : id ∘ M.mulVec = ⇑A := funext (fun v => LinearMap.toMatrix'_mulVec _ v)
  rw [← eq]
  exact matrix_good e he hx G M det id continuous_id (fun _ => Iff.rfl) h

/-- The centered identity germ generates the whole group. -/
theorem cyclic_from_chart (E : V (r+1) → Sphere m)
    (hE : IsOpenEmbedding E) (out : x ∉ range E) :
    ∃ a : HigherPi (r+1) _ x, ∀ b, ∃ k : ℤ, b = a ^ k := by
  obtain ⟨a,_,ha,_,_⟩ := move_model E hE out (fun _ => mid (r+1)) continuous_const
    (fun _ => mid_inside) (fun _ => id) continuous_snd (fun _ _ => Iff.rfl)
  let H := Subgroup.zpowers (cubeClass a)
  have base : Good E H id := ⟨a,ha,Subgroup.mem_zpowers _⟩
  have ne : x ≠ E 0 := fun h => out ⟨_,h.symm⟩
  refine ⟨cubeClass a,fun b => ?_⟩
  obtain ⟨f,rfl⟩ := C1_1.representatives.1 r _ x b
  suffices cubeClass f ∈ H by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp this
    exact ⟨k,hk.symm⟩
  obtain ⟨d,g,eq,cg,fin,reg⟩ := regular_representative E hE out f
  rw [eq]
  apply finite_fiber ne H d fin
  intro z hz u hu loc
  obtain ⟨zero,⟨A,der⟩,germ⟩ := reg z hz
  obtain ⟨v,hv,ev⟩ := linearize E hE out u z g cg zero A der hu (loc.trans germ)
  have inside : z ∉ CubeBoundary (r+1) :=
    fun h => ne ((GenLoop.boundary d z h).symm.trans hz)
  rw [← ev]
  exact shift E hE out H z inside A (frame_good E hE out H A base) v hv

theorem generation : Spec.generation := by
  apply generation_of_cyclic
  intro d p
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d+2+1))) = d+2+1) := ⟨by simp⟩
  let s := stereographic' (d+2) p
  let j := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+2) => ℝ)).symm.toHomeomorph
  refine cyclic_from_chart (s.symm ∘ j) ((s.symm.isOpenEmbedding
    (stereographic'_target p)).comp j.isOpenEmbedding) ?_
  rintro ⟨v,hv⟩
  have h := s.map_target (show j v ∈ s.target by simp [s])
  rw [show s.symm (j v) = p from hv] at h
  simp [s] at h

end JointTopology.Homotopy.HSphereSum
