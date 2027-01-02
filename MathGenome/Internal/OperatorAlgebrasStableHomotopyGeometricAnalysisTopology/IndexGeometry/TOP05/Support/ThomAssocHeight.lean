import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocHeight

noncomputable section
open CategoryTheory JointTopology.Homotopy Topology P202Specs.Topology P202.Topology
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height
open BottSpaceSpec ThomFunctorSpec Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {B : BU} (E : Exhaustion B) (P : Base B)

theorem down_slice (i : Index) :
    (slice E P i).thenMap (down E P i) = Over.id _ := rfl

theorem down_step {i j : Index} (h : i ≤ j) :
    ((cuts E P).step h).thenMap (down E P j) = (down E P i).thenMap (grow E P h) := rfl

theorem slice_down (i : Index) :
    ∃ H : ContinuousMap.Homotopy ((down E P i).thenMap (slice E P i)).g (ContinuousMap.id _),
      ∀ (t : I) x, ((cuts E P).stage i).f (H (t,x)) = ((cuts E P).stage i).f x := by
  let r : C(I × (cut E P i).X, ℝ) :=
    ⟨fun z => (1 - z.1.val) * i.down + z.1.val * height E P z.2.val, by fun_prop⟩
  have bounds (z : I × (cut E P i).X) :
      height E P z.2.val ≤ r z ∧ r z ≤ i.down := by
    change _ ≤ (1 - z.1.val) * (i.down : ℝ) + z.1.val * height E P z.2.val ∧
      (1 - z.1.val) * (i.down : ℝ) + z.1.val * height E P z.2.val ≤ _
    have h : height E P z.2.val ≤ (i.down : ℝ) := z.2.property
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr z.1.property.2) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg z.1.property.1 (sub_nonneg.mpr h)]
  have mem (z : I × (cut E P i).X) :
      ∃ n : ℕ, (n : ℝ) ≤ r z ∧ P.f z.2.val.val.1 ∈ E.sets ⟨n⟩ := by
    obtain ⟨n,h,a⟩ := z.2.val.property
    exact ⟨n,h.trans (bounds z).1,a⟩
  refine ⟨⟨⟨fun z => ⟨⟨(z.2.val.val.1,r z),mem z⟩,(bounds z).2⟩,
    (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).fst.prodMk
      r.continuous).subtype_mk _).subtype_mk _⟩,?_,?_⟩,fun _ _ => rfl⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change r (0,x) = (i.down : ℝ)
    simp [r]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change r (1,x) = height E P x.val
    simp [r]

theorem down_weak (i : Index) : HPi.Spec.weakEquivalence (down E P i).g :=
  weakHomotopyEquivalence_of_deformation _ (slice E P i).g (fun _ => rfl)
    (slice_down E P i).choose.symm

theorem down_iso (i : Index) (M : Realization B) (w : M.Invariance) :
    IsIso (M.arrow (down E P i)) := w _ (down_weak E P i)

private theorem bound (K : Set (space E P).X) (L : Set P.X)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ i : Index, (∀ x ∈ K, height E P x ≤ (i.down : ℝ)) ∧
      ∀ y ∈ L, P.f y ∈ E.sets i := by
  obtain ⟨i,hi⟩ := (cuts E P).cofinal K hK
  obtain ⟨j,hj⟩ := E.captures _ (hL.image P.f.continuous)
  refine ⟨max i j,?_,fun y hy => E.mono (le_max_right i j) (hj (Set.mem_image_of_mem _ hy))⟩
  intro x hx
  obtain ⟨z,rfl⟩ := hi hx
  exact le_trans z.property (Nat.cast_le.mpr (show i.down ≤ (max i j).down from le_max_left i j))

private def restrictCube {X : Type} [TopologicalSpace X] {x : X} {m : ℕ}
    (a : CubeMap m x) {s : Set X} (hx : x ∈ s) (h : ∀ t, a.val t ∈ s) :
    CubeMap m (⟨x,hx⟩ : ↥s) :=
  ⟨⟨fun t => ⟨a.val t,h t⟩,a.val.continuous.subtype_mk _⟩,
    fun t ht => Subtype.ext (a.property t ht)⟩

private theorem components : Function.Bijective (componentMap (project E P).g) := by
  constructor
  · intro a b e
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨p⟩ := (higherComponents.{0,0}.1 P.X ((project E P).g x) ((project E P).g y)).mp e
    obtain ⟨i,h,k⟩ := bound E P {x,y} (Set.range p) (Set.finite_singleton y |>.insert x).isCompact
      (isCompact_range p.continuous)
    let u : (cut E P i).X := ⟨x,h x (by simp)⟩
    let v : (cut E P i).X := ⟨y,h y (by simp)⟩
    let q : Path ((down E P i).g u) ((down E P i).g v) :=
      { toFun := fun t => ⟨p t,k _ (Set.mem_range_self t)⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    have e' : ZerothHomotopy.mk u = ZerothHomotopy.mk v :=
      (down_weak E P i).1.1 ((higherComponents.{0,0}.1 _ _ _).mpr ⟨q⟩)
    exact congrArg (componentMap ((cuts E P).incl i).g) e'
  · intro a
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨i,h⟩ := E.captures {P.f y} isCompact_singleton
    exact ⟨ZerothHomotopy.mk (show (space E P).X from
      ⟨(y,i.down),i.down,le_rfl,h rfl⟩),rfl⟩

private theorem positive_surj (n : ℕ) (x : (space E P).X) :
    Function.Surjective (higherInduced n
      (⟨(project E P).g,rfl⟩ : PointedMap _ _ x ((project E P).g x))) := by
  intro b
  obtain ⟨a,rfl⟩ := cubeClass_surjective b
  obtain ⟨i,h,k⟩ := bound E P {x} (Set.range a.val) isCompact_singleton
    (isCompact_range a.val.continuous)
  let u : (cut E P i).X := ⟨x,h x rfl⟩
  let v : CubeMap (n+1) ((down E P i).g u) :=
    restrictCube a (s := P.f ⁻¹' E.sets i) ((down E P i).g u).property
      (fun t => k _ (Set.mem_range_self t))
  obtain ⟨c,hc⟩ := ((down_weak E P i).2 n u).2 (cubeClass v)
  obtain ⟨d,rfl⟩ := cubeClass_surjective c
  let j : PointedMap _ _ u x := ⟨((cuts E P).incl i).g,rfl⟩
  let l : PointedMap _ _ ((down E P i).g u) ((project E P).g x) := ⟨(inc E P i).g,rfl⟩
  exact ⟨cubeClass (cubeMap j d),congrArg (higherInduced n l) hc⟩

private theorem positive_inj (n : ℕ) (x : (space E P).X) :
    Function.Injective (higherInduced n
      (⟨(project E P).g,rfl⟩ : PointedMap _ _ x ((project E P).g x))) := by
  intro a b e
  obtain ⟨A,rfl⟩ := cubeClass_surjective a
  obtain ⟨C,rfl⟩ := cubeClass_surjective b
  let f : PointedMap _ _ x ((project E P).g x) := ⟨(project E P).g,rfl⟩
  obtain ⟨H⟩ := (higherClassEquality _ _ _ (cubeMap f A) (cubeMap f C)).mp e
  obtain ⟨i,h,k⟩ := bound E P (insert x (Set.range A.val ∪ Set.range C.val)) (Set.range H)
    (((isCompact_range A.val.continuous).union (isCompact_range C.val.continuous)).insert x)
    (isCompact_range H.continuous)
  let u : (cut E P i).X := ⟨x,h x (Set.mem_insert _ _)⟩
  let A' : CubeMap (n+1) u :=
    restrictCube A (s := {z | height E P z ≤ (i.down : ℝ)}) u.property
      (fun t => h _ (Set.mem_insert_of_mem _ (Or.inl (Set.mem_range_self t))))
  let C' : CubeMap (n+1) u :=
    restrictCube C (s := {z | height E P z ≤ (i.down : ℝ)}) u.property
      (fun t => h _ (Set.mem_insert_of_mem _ (Or.inr (Set.mem_range_self t))))
  let g : PointedMap _ _ u ((down E P i).g u) := ⟨(down E P i).g,rfl⟩
  have e' : cubeClass A' = cubeClass C' := by
    apply ((down_weak E P i).2 n u).1
    apply (higherClassEquality _ _ _ (cubeMap g A') (cubeMap g C')).mpr
    exact ⟨{
      toFun := fun z => ⟨H z,k _ (Set.mem_range_self z)⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (H.apply_zero t)
      map_one_left := fun t => Subtype.ext (H.apply_one t)
      prop' := fun t _ hz => Subtype.ext (H.eq_fst t hz) }⟩
  let j : PointedMap _ _ u x := ⟨((cuts E P).incl i).g,rfl⟩
  exact congrArg (higherInduced n j) e'

theorem project_weak : HPi.Spec.weakEquivalence (project E P).g :=
  ⟨components E P,fun n x => ⟨positive_inj E P n x,positive_surj E P n x⟩⟩

theorem project_iso (M : Realization B) (w : M.Invariance) :
    IsIso (M.arrow (project E P)) := w _ (project_weak E P)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height
