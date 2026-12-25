import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_OmegaAdjoints
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

noncomputable section

open Set Topology TopologicalSpace
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs
open P202Specs.Topology P202.Topology

universe u v

namespace JointGeometry.CWReplacement.OmegaAdjoints

open LoopTelescopeModel
open private continuous_from_kification_id from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private loopSpaces_t1 continuous_small_compact_to_kification
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope

private abbrev clamp : ℝ → I := projIcc 0 1 zero_le_one

@[simp] private theorem clamp_coe (t : I) : clamp t = t := projIcc_val _ t

@[simp] private theorem clamp_zero : clamp 0 = 0 := clamp_coe 0
@[simp] private theorem clamp_one : clamp 1 = 1 := clamp_coe 1

section Forward

variable {Z : ℕ → BasedSpace.{u}} (a : ∀ k, BasedMap (Z k) (Z (k + 1)))

private def slideStrip (k : ℕ) : C(I × (I × Z k), rawTelescope Z a) := by
  let c : I × (I × Z k) → ℝ := fun p => (p.1 : ℝ) + (p.2.1 : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_fst |>.add
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  let f := (rawTelescopeStrip a k).comp
    (⟨fun p => (clamp (c p), p.2.2),
      (continuous_projIcc.comp hc).prodMk (continuous_snd.comp continuous_snd)⟩ :
      C(I × (I × Z k), I × Z k))
  let g := (rawTelescopeStrip a (k + 1)).comp
    (⟨fun p => (clamp (c p - 1), a k p.2.2), (continuous_projIcc.comp (hc.sub continuous_const)).prodMk
      ((a k).hom.continuous.comp (continuous_snd.comp continuous_snd))⟩ :
      C(I × (I × Z k), I × Z (k + 1)))
  exact ⟨fun p => if c p ≤ 1 then f p else g p,
    f.continuous.if_le g.continuous hc continuous_const fun p hp => by
      change rawTelescopeStrip a k (clamp (c p), p.2.2) =
        rawTelescopeStrip a (k + 1) (clamp (c p - 1), a k p.2.2)
      rw [hp, sub_self, clamp_one, clamp_zero, rawTelescopeStrip_seam]⟩

private theorem slideStrip_apply (k : ℕ) (t s : I) (x : Z k) :
    slideStrip a k (t, s, x) =
      if (t : ℝ) + (s : ℝ) ≤ 1 then rawTelescopeStrip a k (clamp ((t : ℝ) + s), x)
      else rawTelescopeStrip a (k + 1) (clamp ((t : ℝ) + s - 1), a k x) := rfl

private def slide : C(I × rawTelescope Z a, rawTelescope Z a) :=
  rawTelescopeInterval (slideStrip a)
    (by
      intro t k x
      simp only [slideStrip_apply, (show ((1 : I) : ℝ) = 1 from rfl), (show ((0 : I) : ℝ) = 0 from rfl), add_zero,
        ite_eq_left t.2.2, clamp_coe]
      split_ifs with h
      · have ht : (t : ℝ) = 0 := by linarith [t.2.1]
        rw [ht, zero_add, clamp_one, rawTelescopeStrip_seam]
        exact congrArg (fun s : I => rawTelescopeStrip a (k + 1) (s, a k x))
          (Subtype.ext ht.symm)
      · rw [add_sub_cancel_right, clamp_coe])
    (by
      intro t k s
      simp only [slideStrip_apply]
      split_ifs <;> simp only [BasedMap.point_eq, rawTelescopeStrip_basepoint])

/-- The forward map into the tail is homotopic to the tail retraction. -/
private theorem advance_weakEquivalence :
    IsWeakHomotopyEquivalence
      (rawTelescopeMap (b := tailStep a) a (fun _ _ => rfl)).hom := by
  let r := rawTelescopeTailRetraction a
  let j := rawTelescopeTailInclusion a
  have hr : IsWeakHomotopyEquivalence r.hom :=
    weakHomotopyEquivalence_of_deformation r.hom j.hom
      (fun x => DFunLike.congr_fun (congrArg BasedMap.hom
        (rawTelescopeTailRetraction_inclusion a)) x)
      (rawTelescopeTailDeformation a).toHomotopy
  apply weakHomotopyEquivalence_of_homotopic _ hr
  refine ⟨⟨r.hom.comp (slide a), ?_, ?_⟩⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨k, s, y⟩
    change r (slideStrip a k (0, s, y)) = r (rawTelescopeStrip a k (s, y))
    simp only [slideStrip_apply, (show ((0 : I) : ℝ) = 0 from rfl), zero_add, ite_eq_left s.2.2, clamp_coe]
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨k, s, y⟩
    change r (slideStrip a k (1, s, y)) = rawTelescopeStrip (tailStep a) k (s, a k y)
    simp only [slideStrip_apply, (show ((1 : I) : ℝ) = 1 from rfl)]
    split_ifs with h
    · have hs : (s : ℝ) = 0 := by linarith [s.2.1]
      have hs' : s = 0 := Subtype.ext hs
      subst s
      simp only [(show ((0 : I) : ℝ) = 0 from rfl), add_zero, clamp_one, rawTelescopeStrip_seam]
      rfl
    · rw [add_comm (1 : ℝ), add_sub_cancel_right, clamp_coe]
      rfl

end Forward

/-- The lift preserves coincident values of the two probes after the change of spaces. -/
private def ProbeLift {X Y : BasedSpace.{u}} {A D : Type}
    [TopologicalSpace A] [TopologicalSpace D]
    (f : C(X, Y)) (p : C(A, X)) (g : C(D, Y)) : Prop :=
  ∃ (X' Y' : BasedSpace.{u}) (r : C(X, X')) (s : C(Y, Y')) (f' : C(X', Y'))
    (q : C(D, X')),
    IsWeakHomotopyEquivalence r ∧ IsWeakHomotopyEquivalence s ∧
    f'.comp r = s.comp f ∧ f'.comp q = s.comp g ∧
    ∀ b d, f (p b) = g d → r (p b) = q d

private def CompactTests {X Y : BasedSpace.{u}} (f : C(X, Y)) : Prop :=
  ∀ {A D : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace D] [CompactSpace D] [T2Space D] (p : C(A, X)) (g : C(D, Y)),
    ProbeLift f p g

private def atPoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : PointedMap X Y x (f x) := ⟨f, rfl⟩

private theorem higher_square {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {r : C(X, X')} {s : C(Y, Y')} {f' : C(X', Y')}
    (eq : f'.comp r = s.comp f) (n : ℕ) (x : X) :
    let sf : PointedMap X' Y' (r x) (s (f x)) :=
      ⟨f', DFunLike.congr_fun eq x⟩
    (higherInduced n sf).comp (higherInduced n (atPoint r x)) =
      (higherInduced n (atPoint s (f x))).comp (higherInduced n (atPoint f x)) := by
  intro sf
  rw [← higherInduced_comp, ← higherInduced_comp]
  have hp : sf.comp (atPoint r x) = (atPoint s (f x)).comp (atPoint f x) := by
    change PointedMap.mk (f'.comp r) _ = PointedMap.mk (s.comp f) _
    congr 1
  rw [hp]

private theorem weakEquivalence_of_compactTests {X Y : BasedSpace.{u}}
    {f : C(X, Y)} (test : CompactTests f) : IsWeakHomotopyEquivalence f := by
  constructor
  · constructor
    · intro a b
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
      intro hab
      obtain ⟨P⟩ := (higherComponents.{u,u}.1 Y (f x) (f y)).mp hab
      let p : C(Bool, X) := ⟨fun b => if b then y else x, continuous_of_discreteTopology⟩
      obtain ⟨_, _, r, _, _, q, hr, _, _, _, hq⟩ := test p P.toContinuousMap
      apply hr.1.injective
      apply (higherComponents.{u,u}.1 _ (r x) (r y)).mpr
      exact ⟨⟨q, (hq false 0 P.source.symm).symm, (hq true 1 P.target.symm).symm⟩⟩
    · intro b
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
      let p : C(Unit, X) := ContinuousMap.const _ X.point
      let g : C(Unit, Y) := ContinuousMap.const _ y
      obtain ⟨_, _, r, s, f', q, hr, hs, he, hg, _⟩ := test p g
      obtain ⟨a, ha⟩ := hr.1.surjective (ZerothHomotopy.mk (q ()))
      refine ⟨a, hs.1.injective ?_⟩
      have e := congrArg (fun k => componentMap k a) he
      simp only [componentMap_comp, Function.comp_apply, ha] at e
      exact e.symm.trans (congrArg ZerothHomotopy.mk (DFunLike.congr_fun hg ()))
  · intro n x
    change Function.Bijective (higherInduced n (atPoint f x))
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro a ha
      obtain ⟨p, hp⟩ := Quotient.mk_surjective (MulOpposite.unop a)
      have hp' : cubeClass p = a := MulOpposite.unop_injective hp
      subst a
      have h : GenLoop.Homotopic (cubeMap (atPoint f x) p) GenLoop.const := by
        exact @Quotient.exact _ (GenLoop.Homotopic.setoid (Fin (n + 1)) (f x)) _ _
          (congrArg MulOpposite.unop ha)
      obtain ⟨H⟩ := h
      obtain ⟨_, _, r, _, _, q, hr, _, _, _, hq⟩ := test p.val H.toHomotopy.toContinuousMap
      have hb : (fun _ : Fin (n + 1) => (0 : I)) ∈ CubeBoundary (n + 1) :=
        ⟨0, Or.inl rfl⟩
      let H' : CubeHomotopy (cubeMap (atPoint r x) p) GenLoop.const :=
        { toFun := q
          continuous_toFun := q.continuous
          map_zero_left := fun t => (hq t (0, t) (H.map_zero_left t).symm).symm
          map_one_left := fun t => by
            exact (hq _ (1, t) ((congrArg f (GenLoop.boundary p _ hb)).trans
              (H.map_one_left t).symm)).symm.trans (congrArg r (GenLoop.boundary p _ hb))
          prop' := fun t v hv => (hq v (t, v) (H.eq_fst t hv).symm).symm }
      apply (hr.2 n x).injective
      rw [map_one]
      exact congrArg MulOpposite.op (Quotient.sound ⟨H'⟩)
    · intro b
      obtain ⟨g, hg⟩ := Quotient.mk_surjective (MulOpposite.unop b)
      have hb : cubeClass g = b := MulOpposite.unop_injective hg
      subst b
      let p : C(Unit, X) := ContinuousMap.const _ x
      obtain ⟨_, _, r, s, f', q, hr, hs, he, hq, hx⟩ := test p g.val
      let q' : CubeMap (n + 1) (r x) :=
        ⟨q, fun d hd => (hx () d (GenLoop.boundary g d hd).symm).symm⟩
      obtain ⟨a, ha⟩ := (hr.2 n x).surjective (cubeClass q')
      refine ⟨a, (hs.2 n (f x)).injective ?_⟩
      let sf : PointedMap _ _ (r x) (s (f x)) := ⟨f', DFunLike.congr_fun he x⟩
      have hsq := DFunLike.congr_fun (higher_square he n x) a
      change higherInduced n sf (higherInduced n (atPoint r x) a) =
        higherInduced n (atPoint s (f x)) (higherInduced n (atPoint f x) a) at hsq
      change higherInduced n (atPoint r x) a = cubeClass q' at ha
      rw [ha] at hsq
      have e : cubeMap sf q' = cubeMap (atPoint s (f x)) g := by
        apply GenLoop.ext
        intro t
        exact DFunLike.congr_fun hq t
      exact hsq.symm.trans (congrArg cubeClass e)


section Loops

variable {D : Type v} [TopologicalSpace D] {X Y : BasedSpace.{u}}

private theorem continuous_loopEval : Continuous (fun p : loops X × I => asPath p.1 p.2) :=
  show Continuous (fun p : Path X.point X.point × I => p.1 p.2) from continuous_eval

private def loopEval (g : C(D, loops X)) : C(D × I, X) :=
  ⟨fun p => asPath (g p.1) p.2, continuous_loopEval.comp (g.continuous.prodMap continuous_id)⟩

private def loopCurry (g : C(D × I, X))
    (h₀ : ∀ d, g (d, 0) = X.point) (h₁ : ∀ d, g (d, 1) = X.point) :
    C(D, loops X) :=
  ⟨fun d => ⟨g.curry d, h₀ d, h₁ d⟩, continuous_induced_rng.mpr g.curry.continuous⟩

private def loopHomotopy {f g : BasedMap X Y}
    (H : f.hom.HomotopyRel g.hom {X.point}) :
    (loopMap f).hom.Homotopy (loopMap g).hom := by
  let F : C((I × loops X) × I, Y) := H.toHomotopy.toContinuousMap.comp
    (⟨fun p => (p.1.1, asPath p.1.2 p.2), (continuous_fst.comp continuous_fst).prodMk
      (continuous_loopEval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩)
  have h (t : I) : H (t, X.point) = Y.point := (H.eq_fst t rfl).trans f.point_eq
  refine ⟨loopCurry F (fun p => ?_) (fun p => ?_), ?_, ?_⟩
  · change H (p.1, asPath p.2 0) = Y.point
    rw [Path.source]
    exact h p.1
  · change H (p.1, asPath p.2 1) = Y.point
    rw [Path.target]
    exact h p.1
  · exact fun z => loop_ext fun t => H.map_zero_left (asPath z t)
  · exact fun z => loop_ext fun t => H.map_one_left (asPath z t)

end Loops

section Assembly

variable {Z : ℕ → BasedSpace.{u}} (a : ∀ k, BasedMap (Z k) (Z (k + 1)))

private abbrev loopSteps (k : ℕ) := loopMap (a k)

private def stripPrefix (N : ℕ) : Set (rawTelescope Z a) :=
  ⋃ k ≤ N, range (rawTelescopeStrip a k)

private theorem retract_prefix {N : ℕ} {x : rawTelescope Z a}
    (h : x ∈ stripPrefix a (N + 1)) :
    rawTelescopeTailRetraction a x ∈ stripPrefix (tailStep a) N := by
  obtain ⟨k, hk, ⟨⟨s, y⟩, rfl⟩⟩ := mem_iUnion₂.mp h
  cases k with
  | zero => exact mem_iUnion₂.mpr ⟨0, Nat.zero_le _, ⟨(0, a 0 y), rfl⟩⟩
  | succ k => exact mem_iUnion₂.mpr ⟨k, Nat.le_of_succ_le_succ hk, ⟨(s, y), rfl⟩⟩

private theorem retract_first {x : rawTelescope Z a} (h : x ∈ stripPrefix a 0) :
    rawTelescopeTailRetraction a x ∈ range (rawTelescopeStage (tailStep a) 0) := by
  obtain ⟨k, hk, ⟨⟨s, y⟩, rfl⟩⟩ := mem_iUnion₂.mp h
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  exact ⟨a 0 y, rfl⟩

private theorem retract_weakEquivalence :
    IsWeakHomotopyEquivalence (rawTelescopeTailRetraction a).hom :=
  weakHomotopyEquivalence_of_deformation _ _ (fun x => DFunLike.congr_fun
    (congrArg BasedMap.hom (rawTelescopeTailRetraction_inclusion a)) x)
    (rawTelescopeTailDeformation a).toHomotopy

private theorem loopRetract_weakEquivalence :
    IsWeakHomotopyEquivalence (loopMap (rawTelescopeTailRetraction a)).hom := by
  let r := rawTelescopeTailRetraction a
  let j := rawTelescopeTailInclusion a
  apply weakHomotopyEquivalence_of_deformation _ (loopMap j).hom
  · intro l
    exact loop_ext fun t => DFunLike.congr_fun
      (congrArg BasedMap.hom (rawTelescopeTailRetraction_inclusion a)) (asPath l t)
  · let H := loopHomotopy (rawTelescopeTailDeformation a)
    exact H.cast (ContinuousMap.ext fun _ => loop_ext fun _ => rfl)
      (ContinuousMap.ext fun _ => loop_ext fun _ => rfl)

private theorem assembly_retract :
    (loopTelescopeAssembly (tailStep a)).hom.comp
       (rawTelescopeTailRetraction (loopSteps a)).hom =
    (loopMap (rawTelescopeTailRetraction a)).hom.comp (loopTelescopeAssembly a).hom := by
  apply ContinuousMap.ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨_ | k, s, l⟩ <;> exact loop_ext fun _ => rfl

/-- Retract both probes through the same sequence of tails. At the last tail,
the target probe lifts by adjunction through its embedded first stage. -/
private theorem assembly_test_bounded {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    (N : ℕ) {Z : ℕ → BasedSpace.{u}} [∀ k, T1Space (Z k)]
    (a : ∀ k, BasedMap (Z k) (Z (k + 1)))
    (p : C(A, rawTelescope (fun k => loops (Z k)) (loopSteps a)))
    (g : C(D, loops (rawTelescope Z a)))
    (hp : ∀ b, p b ∈ stripPrefix (loopSteps a) N)
    (hg : ∀ d t, loopEval g (d, t) ∈ stripPrefix a N) :
    ProbeLift (loopTelescopeAssembly a).hom p g := by
  induction N generalizing Z
  case zero =>
    let r := rawTelescopeTailRetraction (loopSteps a)
    let s := loopMap (rawTelescopeTailRetraction a)
    have hr := retract_weakEquivalence (loopSteps a)
    have hs := loopRetract_weakEquivalence a
    have he := assembly_retract a
    let i := rawTelescopeStage (tailStep a) 0
    have hi := (rawTelescopeFirstStage_closedEmbedding (a := tailStep a)).isEmbedding
    let h := (rawTelescopeTailRetraction a).hom.comp (loopEval g)
    have hv (dt : D × I) : h dt ∈ range i := retract_first a (hg dt.1 dt.2)
    let e : C(D × I, Z 1) := ⟨fun dt => (hv dt).choose,
      hi.continuous_iff.mpr (h.continuous.congr fun dt => (hv dt).choose_spec.symm)⟩
    have hpoint (dt : D × I) (ht : loopEval g dt = (rawTelescope Z a).point) :
        e dt = (Z 1).point := hi.injective <| (hv dt).choose_spec.trans <|
      (congrArg (rawTelescopeTailRetraction a) ht).trans <|
        (rawTelescopeTailRetraction a).point_eq.trans (rawTelescopeStrip_basepoint 0 0).symm
    let l := loopCurry e
      (fun d => hpoint (d, 0) (asPath (g d)).source)
      (fun d => hpoint (d, 1) (asPath (g d)).target)
    let j := rawTelescopeStage (tailStep (loopSteps a)) 0
    refine ⟨_, _, r.hom, s.hom, (loopTelescopeAssembly (tailStep a)).hom, j.comp l,
      hr, hs, he, ContinuousMap.ext fun d => loop_ext fun t => (hv (d, t)).choose_spec, ?_⟩
    intro b d hbd
    obtain ⟨w, hw⟩ := retract_first (loopSteps a) (hp b)
    change j w = r (p b) at hw
    have hw' : w = l d := by
      apply loop_ext
      intro t
      apply hi.injective
      change i (asPath w t) = i (e (d, t))
      have eq := (DFunLike.congr_fun he (p b)).trans (congrArg s hbd)
      have eq' := (congrArg (loopTelescopeAssembly (tailStep a)) hw).trans eq
      exact (congrArg (fun z => asPath z t) eq').trans ((hv (d, t)).choose_spec.symm)
    exact hw.symm.trans (congrArg j hw')
  case succ ih _ =>
    let r := rawTelescopeTailRetraction (loopSteps a)
    let s := loopMap (rawTelescopeTailRetraction a)
    have hr := retract_weakEquivalence (loopSteps a)
    have hs := loopRetract_weakEquivalence a
    have he := assembly_retract a
    obtain ⟨X', Y', r', s', f', q, hr', hs', he', hq, hl⟩ :=
      ih (tailStep a) (r.hom.comp p) (s.hom.comp g)
        (fun b => retract_prefix (loopSteps a) (hp b)) (fun d t => retract_prefix a (hg d t))
    refine ⟨X', Y', r'.comp r.hom, s'.comp s.hom, f', q,
      weakHomotopyEquivalence_comp _ _ hr hr', weakHomotopyEquivalence_comp _ _ hs hs',
      ContinuousMap.ext ?_, hq, fun b d hbd => hl b d ?_⟩
    · intro x
      exact (DFunLike.congr_fun he' (r x)).trans (congrArg s' (DFunLike.congr_fun he x))
    · exact (DFunLike.congr_fun he (p b)).trans (congrArg s hbd)

/-- The loop assembly comparison at every source point, including path components. -/
theorem assembly_weakEquivalence [∀ k, T1Space (Z k)] :
    IsWeakHomotopyEquivalence (loopTelescopeAssembly a).hom := by
  apply weakEquivalence_of_compactTests
  intro A D _ _ _ _ _ _ p g
  let (k : ℕ) : T1Space (loops (Z k)) := loopSpaces_t1
  obtain ⟨M, hM⟩ := rawTelescope_compact_bounded (a := loopSteps a) (isCompact_range p.continuous)
  obtain ⟨N, hN⟩ := rawTelescope_compact_bounded (a := a) (isCompact_range (loopEval g).continuous)
  exact assembly_test_bounded (max M N) a p g
    (fun b => let ⟨k, hk, hy⟩ := mem_iUnion₂.mp (hM (mem_range_self b))
      mem_iUnion₂.mpr ⟨k, hk.trans (le_max_left M N), hy⟩)
    (fun d t => let ⟨k, hk, hy⟩ := mem_iUnion₂.mp (hN (mem_range_self (d, t)))
      mem_iUnion₂.mpr ⟨k, hk.trans (le_max_right M N), hy⟩)

end Assembly

/-- An injective comparison which lifts compact Hausdorff probes induces a weak equivalence. -/
private theorem weakEquivalence_of_compactLift {X Y : BasedSpace.{u}}
    (f : C(X, Y)) (hf : Function.Injective f)
    (lift : ∀ {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
      (g : C(D, Y)), ∃ q : C(D, X), f.comp q = g) :
    IsWeakHomotopyEquivalence f := by
  apply weakEquivalence_of_compactTests
  intro A D _ _ _ _ _ _ p g
  obtain ⟨q, hq⟩ := lift g
  have hId (Z : BasedSpace.{u}) : IsWeakHomotopyEquivalence (ContinuousMap.id Z) :=
    homeomorph_weakHomotopyEquivalence (Homeomorph.refl Z)
  exact ⟨X, Y, ContinuousMap.id X, ContinuousMap.id Y, f, q, hId X, hId Y, rfl, hq,
    fun a d h => hf (h.trans (DFunLike.congr_fun hq d).symm)⟩

private abbrev kified (X : BasedSpace.{u}) : BasedSpace.{u} :=
  @based X (compactlyGenerated.{u} X) X.point

private def forgetKification (X : BasedSpace.{u}) : BasedMap (kified X) X :=
  ⟨⟨id, @continuous_from_kification_id X _⟩, rfl⟩

private theorem forgetKification_weakEquivalence (X : BasedSpace.{u}) :
    IsWeakHomotopyEquivalence (forgetKification X).hom := by
  apply weakEquivalence_of_compactLift _ (fun _ _ h => h)
  intro D _ _ _ g
  exact ⟨⟨g, continuous_small_compact_to_kification g⟩, rfl⟩

private theorem loopForgetKification_weakEquivalence (X : BasedSpace.{u}) :
    IsWeakHomotopyEquivalence (loopMap (forgetKification X)).hom := by
  apply weakEquivalence_of_compactLift _
  · intro p q h
    exact loop_ext fun t => congrArg (fun l : loops X => asPath l t) h
  · intro D _ _ _ g
    let e : C(D × I, kified X) :=
      ⟨loopEval g, continuous_small_compact_to_kification (loopEval g)⟩
    refine ⟨loopCurry e (fun d => (asPath (g d)).source) (fun d => (asPath (g d)).target), ?_⟩
    exact ContinuousMap.ext fun d => loop_ext fun t => rfl

/-- Each adjoint of the frozen iterated-loop telescope spectrum is a weak homotopy equivalence. -/
theorem telescopeSpectrum_isOmega (E : ConvenientSpectrum.{u}) :
    IsOmegaSpectrum (telescopeSpectrum E.obj) := by
  intro n
  let a := towerStep E.obj n
  let b := towerStep E.obj (n + 1)
  let (k : ℕ) : T1Space (towerStages E.obj (n + 1) k) := towerStages_t1 E (n + 1) k
  have h₁ : IsWeakHomotopyEquivalence (telescopeToRaw E.obj n).hom :=
    forgetKification_weakEquivalence (omegaRawStage E.obj n)
  have h₂ : IsWeakHomotopyEquivalence (towerAdvance E.obj n).hom := advance_weakEquivalence a
  have h₃ : IsWeakHomotopyEquivalence (loopTelescopeAssembly b).hom := assembly_weakEquivalence b
  have h₄ : IsWeakHomotopyEquivalence (loopMap (telescopeToRaw E.obj (n + 1))).hom :=
    loopForgetKification_weakEquivalence (omegaRawStage E.obj (n + 1))
  apply weakHomotopyEquivalence_of_comp _ _ h₄
  have eq := congrArg BasedMap.hom (telescopeSpectrum_adjoint_assembly E.obj n)
  change IsWeakHomotopyEquivalence
    ((loopMap (telescopeToRaw E.obj (n + 1))).comp
      (adjoint ((telescopeSpectrum E.obj).structureMap n))).hom
  rw [eq]
  exact weakHomotopyEquivalence_comp _ _ h₁ (weakHomotopyEquivalence_comp _ _ h₂ h₃)

end JointGeometry.CWReplacement.OmegaAdjoints
