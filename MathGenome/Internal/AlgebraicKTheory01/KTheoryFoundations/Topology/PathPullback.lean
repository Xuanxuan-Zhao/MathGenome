import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory
open scoped unitInterval Topology
open P202Specs.Topology (UnitCube CubeBoundary)

universe u

namespace KTheoryFoundations.Topology.PathPullback

abbrev space := @PathPullbackSpec.space
abbrev map := @PathPullbackSpec.map
abbrev fst := PathPullbackSpec.fst
abbrev projectedProduct := PathPullbackSpec.projectedProduct

@[simp] theorem map_apply : PathPullbackSpec.mapCoordinates.{u} :=
  fun _ _ _ _ _ _ ↦ rfl

@[simp] theorem map_id : PathPullbackSpec.mapIdentity.{u} := by
  intro A B Z f g
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext fun _ ↦ rfl))

theorem map_comp : PathPullbackSpec.mapComposition.{u} := by
  intro A B Z A' B' Z' A'' B'' Z'' f g f' g' f'' g'' a b z a' b' z' hf hg hf' hg'
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro p
  rfl

@[simp] theorem projectedProduct_apply : PathPullbackSpec.projectedProductCoordinates.{u} :=
  fun _ _ _ _ ↦ rfl

open private coarsen compactTest from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback

private abbrev raw {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z) :=
  PathPullbackSpec.subspace f g

private def first {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z) : C(space f g, A) :=
  @ContinuousMap.mk _ _ (space f g).str A.str (fun p ↦ p.val.1)
    ((continuous_fst.comp continuous_subtype_val).comp (coarsen (raw f g)))

private def second {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z) : C(space f g, B) :=
  @ContinuousMap.mk _ _ (space f g).str B.str (fun p ↦ p.val.2.1)
    (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).comp (coarsen (raw f g)))

private def paths {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z) :
    C(space f g, C(I, Z)) :=
  @ContinuousMap.mk _ _ (space f g).str _ (fun p ↦ p.val.2.2)
    (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).comp (coarsen (raw f g)))

private theorem continuous_kification_of_small_compact {D : Type} [TopologicalSpace D]
    [CompactSpace D] [T2Space D] {Y : TopCat.{u}} (h : C(D, Y)) :
    Continuous[_, (kification Y).str] h := by
  let S := CompHaus.of (ULift.{u} D)
  let g : C(S, Y) := ⟨h ∘ ULift.down, h.continuous.comp continuous_uliftDown⟩
  exact (compactTest Y S g).comp continuous_uliftUp

private def family {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {A B Z : TopCat.{u}} {f : A ⟶ Z} {g : B ⟶ Z}
    (r : C(D, A)) (l : C(D, B)) (p : C(D, C(I, Z)))
    (h₀ : ∀ x, p x 0 = f (r x)) (h₁ : ∀ x, p x 1 = g (l x)) :
    C(D, space f g) :=
  @ContinuousMap.mk _ _ _ (space f g).str (fun x ↦ ⟨(r x, l x, p x), h₀ x, h₁ x⟩)
    (continuous_kification_of_small_compact (Y := raw f g)
      ⟨_, (r.continuous.prodMk (l.continuous.prodMk p.continuous)).subtype_mk _⟩)

/-- The interval needed for ordinary homotopies can be carried along each compact test. -/
private theorem continuous_kification_of_interval {X Y : TopCat.{u}} [CompactlyGeneratedSpace X]
    (f : C(X × I, Y)) : Continuous[_, (kification Y).str] f := by
  let F : X → C(I, kification Y) := fun x ↦
    ⟨fun t ↦ f (x, t), continuous_kification_of_small_compact (Y := Y) (f.curry x)⟩
  have hF : Continuous F := by
    apply continuous_from_uCompactlyGeneratedSpace F
    intro K k
    apply ContinuousMap.continuous_of_continuous_uncurry
    let S := CompHaus.of (K × I)
    let fk : C(S, Y) := ⟨fun p ↦ f (k p.1, p.2),
      f.continuous.comp (k.continuous.prodMap continuous_id)⟩
    exact compactTest Y S fk
  exact ContinuousMap.continuous_uncurry_of_continuous
    (@ContinuousMap.mk _ _ X.str _ F hF)

private theorem cubeBoundary_closed (n : ℕ) : IsClosed (CubeBoundary n) := by
  change IsClosed {x : UnitCube n | ∃ i, x i = 0 ∨ x i = 1}
  rw [show {x : UnitCube n | ∃ i, x i = 0 ∨ x i = 1} =
      ⋃ i : Fin n, (fun x : UnitCube n ↦ x i) ⁻¹' ({0} ∪ {1}) by
    ext x
    simp [or_comm]]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

private instance cubeBoundary_compact (n : ℕ) : CompactSpace ↥(CubeBoundary n) :=
  isCompact_iff_compactSpace.mp (cubeBoundary_closed n).isCompact

open P202.Topology.DiskCylinder (cube cube_boundary cubeSucc cubeSucc_boundary)

private def prismPoint {n : ℕ} (x : UnitCube n) (t : I) : UnitCube (n + 1) :=
  (cubeSucc n).symm (x, t)

@[simp] private theorem cubeSucc_prismPoint {n : ℕ} (x : UnitCube n) (t : I) :
    cubeSucc n (prismPoint x t) = (x, t) := (cubeSucc n).apply_symm_apply _

private theorem prismPoint_boundary {n : ℕ} {x : UnitCube n} {t : I}
    (h : x ∈ CubeBoundary n ∨ t = 0 ∨ t = 1) :
    prismPoint x t ∈ CubeBoundary (n + 1) := by
  simpa only [cubeSucc_boundary, cubeSucc_prismPoint] using h

/-- Glue the ends and the side of a cube prism, with an arbitrary parameter space. -/
private theorem paste_prism {n : ℕ} {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (bot top : C(UnitCube n × T, Z)) (side : C((↥(CubeBoundary n) × I) × T, Z))
    (hb : ∀ x t, side ((x, 0), t) = bot (x, t))
    (ht : ∀ x t, side ((x, 1), t) = top (x, t)) :
    ∃ h : C(↥(CubeBoundary (n + 1)) × T, Z),
      (∀ x t, h (⟨prismPoint x 0, prismPoint_boundary (Or.inr (Or.inl rfl))⟩, t) = bot (x, t)) ∧
      (∀ x t, h (⟨prismPoint x 1, prismPoint_boundary (Or.inr (Or.inr rfl))⟩, t) = top (x, t)) ∧
      (∀ (x : CubeBoundary n) s t,
        h (⟨prismPoint x s, prismPoint_boundary (Or.inl x.property)⟩, t) = side ((x, s), t)) := by
  classical
  let D := ↥(CubeBoundary (n + 1)) × T
  let base : C(D, UnitCube n) :=
    ⟨fun p ↦ (cubeSucc n p.1).1,
      continuous_fst.comp ((cubeSucc n).continuous.comp
        (continuous_subtype_val.comp continuous_fst))⟩
  let time : C(D, I) :=
    ⟨fun p ↦ (cubeSucc n p.1).2,
      continuous_snd.comp ((cubeSucc n).continuous.comp
        (continuous_subtype_val.comp continuous_fst))⟩
  let S : Set D := {p | time p = 0}
  let U : Set D := {p | time p = 1}
  let V : Set D := {p | base p ∈ CubeBoundary n}
  let F : D → Z := fun p ↦ if h₀ : time p = 0 then bot (base p, p.2)
    else if h₁ : time p = 1 then top (base p, p.2)
    else side ((⟨base p, ((cubeSucc_boundary n p.1).mp p.1.property).resolve_right
      (fun h ↦ h.elim h₀ h₁)⟩, time p), p.2)
  have hS : ∀ p ∈ S, F p = bot (base p, p.2) := by
    intro p hp
    have hp' : time p = 0 := hp
    simp [F, hp']
  have hU : ∀ p ∈ U, F p = top (base p, p.2) := by
    intro p hp
    have hp' : time p = 1 := hp
    simp [F, hp', one_ne_zero]
  have hV : ∀ p (hp : p ∈ V), F p = side ((⟨base p, hp⟩, time p), p.2) := by
    intro p hp
    dsimp only [F]
    split_ifs with h₀ h₁
    · rw [h₀, hb]
    · rw [h₁, ht]
    · rfl
  have cS : ContinuousOn F S :=
    (bot.continuous.comp (base.continuous.prodMk continuous_snd)).continuousOn.congr hS
  have cU : ContinuousOn F U :=
    (top.continuous.comp (base.continuous.prodMk continuous_snd)).continuousOn.congr hU
  have cV : ContinuousOn F V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : V.domRestrict F = fun p : V ↦ side ((⟨base p, p.property⟩, time p), p.val.2) :=
      funext fun p ↦ hV p p.property
    rw [e]
    exact side.continuous.comp (((base.continuous.comp continuous_subtype_val).subtype_mk _ |>.prodMk
      (time.continuous.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have cover : S ∪ U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    rcases (cubeSucc_boundary n p.1).mp p.1.property with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  have cS' : IsClosed S := isClosed_eq time.continuous continuous_const
  have cU' : IsClosed U := isClosed_eq time.continuous continuous_const
  have cV' : IsClosed V := (cubeBoundary_closed n).preimage base.continuous
  have cF := (cS.union_of_isClosed cU cS' cU').union_of_isClosed cV (cS'.union cU') cV'
  rw [cover, continuousOn_univ] at cF
  refine ⟨⟨F, cF⟩, ?_, ?_, ?_⟩
  · intro x t
    simpa [base, time] using hS (⟨prismPoint x 0, _⟩, t) (by simp [S, time])
  · intro x t
    simpa [base, time] using hU (⟨prismPoint x 1, _⟩, t) (by simp [U, time])
  · intro x s t
    simpa [base, time] using hV (⟨prismPoint x s, _⟩, t) (by simp [V, base])

open P202.Cellular (Disk Sphere boundaryInclusion)

private theorem cube_homotopy_extension {Z : Type*} [TopologicalSpace Z]
    (n : ℕ) (v : C(UnitCube n, Z)) (b : C(↥(CubeBoundary n) × I, Z))
    (h : ∀ x : CubeBoundary n, b (x, 0) = v x) :
    ∃ H : C(UnitCube n × I, Z), (∀ x, H (x, 0) = v x) ∧
      (∀ (x : CubeBoundary n) t, H (x, t) = b (x, t)) := by
  let e : C(Sphere n, ↥(CubeBoundary n)) := ⟨fun x ↦ ⟨cube n (boundaryInclusion n x),
    (cube_boundary n _).mpr (by
      change ‖x.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property)⟩,
    ((cube n).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let w := v.comp ⟨cube n, (cube n).continuous⟩
  let b' := b.comp (e.prodMap (ContinuousMap.id I))
  obtain ⟨H, h₀, hs⟩ := P202.Topology.diskCylinderExtension n w b'
    (fun x ↦ h (e x))
  refine ⟨H.comp ((⟨(cube n).symm, (cube n).symm.continuous⟩ : C(UnitCube n, Disk n)).prodMap
    (ContinuousMap.id I)), ?_, ?_⟩
  · intro x
    change H ((cube n).symm x, 0) = v x
    rw [h₀]
    simp [w]
  · intro x t
    let d := (cube n).symm x.val
    have hd : ‖d.val‖ = 1 := (cube_boundary n d).mp (by simp [d])
    let s : Sphere n := ⟨d.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hd⟩
    change H (boundaryInclusion n s, t) = b (x, t)
    rw [hs]
    change b (e s, t) = b (x, t)
    congr 2
    exact Subtype.ext ((cube n).apply_symm_apply x.val)

private theorem prism_boundary_cases {n : ℕ} (p : CubeBoundary (n + 1)) :
    (∃ x, p = ⟨prismPoint x 0, prismPoint_boundary (Or.inr (Or.inl rfl))⟩) ∨
    (∃ x, p = ⟨prismPoint x 1, prismPoint_boundary (Or.inr (Or.inr rfl))⟩) ∨
    (∃ (x : CubeBoundary n) (t : I),
      p = ⟨prismPoint x t, prismPoint_boundary (Or.inl x.property)⟩) := by
  have hp : ∀ x t, cubeSucc n p.val = (x, t) → p.val = prismPoint x t := by
    intro x t h
    exact (cubeSucc n).injective (h.trans (cubeSucc_prismPoint x t).symm)
  rcases (cubeSucc_boundary n p.val).mp p.property with h | h | h
  · exact Or.inr (Or.inr ⟨⟨(cubeSucc n p.val).1, h⟩, (cubeSucc n p.val).2,
      Subtype.ext (hp _ _ rfl)⟩)
  · exact Or.inl ⟨(cubeSucc n p.val).1, Subtype.ext (hp _ _ (Prod.ext rfl h))⟩
  · exact Or.inr (Or.inl ⟨(cubeSucc n p.val).1, Subtype.ext (hp _ _ (Prod.ext rfl h))⟩)

private theorem point_ext {A B Z : TopCat.{u}} {f : A ⟶ Z} {g : B ⟶ Z}
    {p q : space f g} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2.1 = q.val.2.1)
    (h₃ : ∀ t : I, p.val.2.2 t = q.val.2.2 t) : p = q :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ (ContinuousMap.ext h₃)))

set_option maxHeartbeats 400000 in
/-- Relative lifting for the three cospan maps gives relative lifting on mapping paths. -/
theorem map_hasRelativeCubeLifting :
  ∀ {A B Z A' B' Z' : TopCat.{u}}
    {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (hf : f ≫ z = a ≫ f') (hg : g ≫ z = b ≫ g'),
    (∀ (n : ℕ) (u : C(↥(CubeBoundary n), A)) (v : C(UnitCube n, A')),
      (∀ x : CubeBoundary n, a (u x) = v x) →
      ∃ w : C(UnitCube n, A), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel (a.hom.comp w) (CubeBoundary n))) →
    (∀ (n : ℕ) (u : C(↥(CubeBoundary n), B)) (v : C(UnitCube n, B')),
      (∀ x : CubeBoundary n, b (u x) = v x) →
      ∃ w : C(UnitCube n, B), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel (b.hom.comp w) (CubeBoundary n))) →
    (∀ (n : ℕ) (u : C(↥(CubeBoundary n), Z)) (v : C(UnitCube n, Z')),
      (∀ x : CubeBoundary n, z (u x) = v x) →
      ∃ w : C(UnitCube n, Z), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel (z.hom.comp w) (CubeBoundary n))) →
    ∀ (n : ℕ) (u : C(↥(CubeBoundary n), space f g))
        (v : C(UnitCube n, space f' g')),
      (∀ x : CubeBoundary n, map a b z hf hg (u x) = v x) →
      ∃ w : C(UnitCube n, space f g), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel ((map a b z hf hg).hom.comp w) (CubeBoundary n)) := by
  intro A B Z A' B' Z' f g f' g' a b z hf hg ha hb hz n boundary v hv
  let F := map a b z hf hg
  have hf' (x : A) : z (f x) = f' (a x) := congrArg (fun h : A ⟶ Z' ↦ h x) hf
  have hg' (x : B) : z (g x) = g' (b x) := congrArg (fun h : B ⟶ Z' ↦ h x) hg
  obtain ⟨r, hr, ⟨Hr⟩⟩ := ha n ((first f g).comp boundary) ((first f' g').comp v)
    (fun x ↦ congrArg (fun p : space f' g' ↦ p.val.1) (hv x))
  obtain ⟨l, hl, ⟨Hl⟩⟩ := hb n ((second f g).comp boundary) ((second f' g').comp v)
    (fun x ↦ congrArg (fun p : space f' g' ↦ p.val.2.1) (hv x))
  have hr' (x : CubeBoundary n) (s : I) : Hr (s, x) = a (boundary x).val.1 :=
    (Hr.eq_fst s x.property).trans
      (congrArg (fun p : space f' g' ↦ p.val.1) (hv x)).symm
  have hl' (x : CubeBoundary n) (s : I) : Hl (s, x) = b (boundary x).val.2.1 :=
    (Hl.eq_fst s x.property).trans
      (congrArg (fun p : space f' g' ↦ p.val.2.1) (hv x)).symm
  let pathsOnSide := ((paths f g).comp boundary).uncurry
  let initialPaths := ((paths f' g').comp v).uncurry
  have hvpath (x : CubeBoundary n) (t : I) :
      z (pathsOnSide (x, t)) = initialPaths (x, t) :=
    congrArg (fun p : space f' g' ↦ p.val.2.2 t) (hv x)
  let side : C((↥(CubeBoundary n) × I) × I, Z') :=
    z.hom.comp (pathsOnSide.comp ⟨Prod.fst, continuous_fst⟩)
  let bot : C(UnitCube n × I, Z') := f'.hom.comp
    (Hr.toHomotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩)
  let top : C(UnitCube n × I, Z') := g'.hom.comp
    (Hl.toHomotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩)
  -- Move the two ends by the lifted coordinate homotopies and hold the side fixed.
  obtain ⟨bd, bd_bot, bd_top, bd_side⟩ := paste_prism bot top side (by
    intro x s
    change z ((boundary x).val.2.2 0) = f' (Hr (s, x))
    rw [(boundary x).property.1, hr' x s, hf']) (by
    intro x s
    change z ((boundary x).val.2.2 1) = g' (Hl (s, x))
    rw [(boundary x).property.2, hl' x s, hg'])
  let vPrism := initialPaths.comp (⟨cubeSucc n, (cubeSucc n).continuous⟩ :
    C(UnitCube (n + 1), UnitCube n × I))
  obtain ⟨H, Hzero, Hside⟩ := cube_homotopy_extension (n + 1) vPrism bd (by
    intro p
    rcases prism_boundary_cases p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, t, rfl⟩
    · rw [bd_bot]
      change f' (Hr (0, x)) = initialPaths (cubeSucc n (prismPoint x 0))
      rw [cubeSucc_prismPoint, Hr.apply_zero]
      exact (v x).property.1.symm
    · rw [bd_top]
      change g' (Hl (0, x)) = initialPaths (cubeSucc n (prismPoint x 1))
      rw [cubeSucc_prismPoint, Hl.apply_zero]
      exact (v x).property.2.symm
    · rw [bd_side]
      change z (pathsOnSide (x, t)) = initialPaths (cubeSucc n (prismPoint x.val t))
      rw [cubeSucc_prismPoint]
      exact hvpath x t)
  have Hbot (s : I) (x : UnitCube n) : H (prismPoint x 0, s) = f' (Hr (s, x)) :=
    (Hside ⟨_, prismPoint_boundary (Or.inr (Or.inl rfl))⟩ s).trans (bd_bot x s)
  have Htop (s : I) (x : UnitCube n) : H (prismPoint x 1, s) = g' (Hl (s, x)) :=
    (Hside ⟨_, prismPoint_boundary (Or.inr (Or.inr rfl))⟩ s).trans (bd_top x s)
  have Hwall (x : CubeBoundary n) (t s : I) :
      H (prismPoint x t, s) = z (pathsOnSide (x, t)) :=
    (Hside ⟨_, prismPoint_boundary (Or.inl x.property)⟩ s).trans (bd_side x t s)
  -- Prescribe the source on the entire boundary of the terminal path prism.
  obtain ⟨bd', bd'_bot, bd'_top, bd'_side⟩ := paste_prism (T := Unit)
    ((f.hom.comp r).comp ⟨Prod.fst, continuous_fst⟩)
    ((g.hom.comp l).comp ⟨Prod.fst, continuous_fst⟩)
    (pathsOnSide.comp ⟨Prod.fst, continuous_fst⟩)
    (by intro x t; exact (boundary x).property.1.trans (congrArg f (hr x)).symm)
    (by intro x t; exact (boundary x).property.2.trans (congrArg g (hl x)).symm)
  let boundaryPrism : C(↥(CubeBoundary (n + 1)), Z) :=
    bd'.comp ⟨fun p ↦ (p, ()), continuous_id.prodMk continuous_const⟩
  let terminalPrism : C(UnitCube (n + 1), Z') :=
    H.comp ⟨fun p ↦ (p, 1), continuous_id.prodMk continuous_const⟩
  obtain ⟨wPrism, hwPrism, ⟨K⟩⟩ := hz (n + 1) boundaryPrism terminalPrism (by
    intro p
    rcases prism_boundary_cases p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, t, rfl⟩
    · change z (bd' (_, ())) = H (prismPoint x 0, 1)
      rw [bd'_bot, Hbot, Hr.apply_one]
      exact hf' (r x)
    · change z (bd' (_, ())) = H (prismPoint x 1, 1)
      rw [bd'_top, Htop, Hl.apply_one]
      exact hg' (l x)
    · change z (bd' (_, ())) = H (prismPoint x t, 1)
      rw [bd'_side, Hwall]
      rfl)
  have wbot (x : UnitCube n) : wPrism (prismPoint x 0) = f (r x) :=
    (hwPrism ⟨_, prismPoint_boundary (Or.inr (Or.inl rfl))⟩).trans (bd'_bot x ())
  have wtop (x : UnitCube n) : wPrism (prismPoint x 1) = g (l x) :=
    (hwPrism ⟨_, prismPoint_boundary (Or.inr (Or.inr rfl))⟩).trans (bd'_top x ())
  have wside (x : CubeBoundary n) (t : I) :
      wPrism (prismPoint x t) = pathsOnSide (x, t) :=
    (hwPrism ⟨_, prismPoint_boundary (Or.inl x.property)⟩).trans (bd'_side x t ())
  let wu := wPrism.comp (⟨(cubeSucc n).symm, (cubeSucc n).symm.continuous⟩ :
    C(UnitCube n × I, UnitCube (n + 1)))
  let w := family r l wu.curry wbot wtop
  refine ⟨w, fun x ↦ point_ext (hr x) (hl x) (wside x), ?_⟩
  let Q : C((I × UnitCube n) × I, Z') :=
    ⟨fun p ↦ H (prismPoint p.1.2 p.2, p.1.1),
      H.continuous.comp (((cubeSucc n).symm.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_fst.comp continuous_fst))⟩
  let V₀ := family Hr.toHomotopy.toContinuousMap Hl.toHomotopy.toContinuousMap Q.curry
    (fun p ↦ Hbot p.1 p.2) (fun p ↦ Htop p.1 p.2)
  let r₁ := (a.hom.comp r).comp (⟨Prod.snd, continuous_snd⟩ : C(I × UnitCube n, UnitCube n))
  let l₁ := (b.hom.comp l).comp (⟨Prod.snd, continuous_snd⟩ : C(I × UnitCube n, UnitCube n))
  let Vmid := V₀.comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩
  have Kbot (p : I × UnitCube n) : K (p.1, prismPoint p.2 0) = f' (r₁ p) := by
    rw [K.eq_snd p.1 (prismPoint_boundary (Or.inr (Or.inl rfl)))]
    change z (wPrism (prismPoint p.2 0)) = f' (a (r p.2))
    rw [wbot, hf']
  have Ktop (p : I × UnitCube n) : K (p.1, prismPoint p.2 1) = g' (l₁ p) := by
    rw [K.eq_snd p.1 (prismPoint_boundary (Or.inr (Or.inr rfl)))]
    change z (wPrism (prismPoint p.2 1)) = g' (b (l p.2))
    rw [wtop, hg']
  let Q₁ : C((I × UnitCube n) × I, Z') :=
    ⟨fun p ↦ K (p.1.1, prismPoint p.1.2 p.2),
      K.toHomotopy.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((cubeSucc n).symm.continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  let V₁ := family r₁ l₁ Q₁.curry Kbot Ktop
  -- Curry the target deformation and the full-boundary lift to homotopies of triples.
  let h₀ : v.HomotopyRel Vmid (CubeBoundary n) := {
    toHomotopy := {
      toContinuousMap := V₀
      map_zero_left := by
        intro x
        refine point_ext (Hr.apply_zero x) (Hl.apply_zero x) (fun t ↦ ?_)
        change H (prismPoint x t, 0) = initialPaths (x, t)
        rw [Hzero]
        change initialPaths (cubeSucc n (prismPoint x t)) = initialPaths (x, t)
        rw [cubeSucc_prismPoint]
      map_one_left := fun _ ↦ rfl }
    prop' := by
      intro s x hx
      refine point_ext (Hr.eq_fst s hx) (Hl.eq_fst s hx) (fun t ↦ ?_)
      exact (Hwall ⟨x, hx⟩ t s).trans (hvpath ⟨x, hx⟩ t) }
  let h₁ : Vmid.HomotopyRel (F.hom.comp w) (CubeBoundary n) := {
    toHomotopy := {
      toContinuousMap := V₁
      map_zero_left := fun x ↦ point_ext (Hr.apply_one x).symm (Hl.apply_one x).symm
        (fun t ↦ K.apply_zero (prismPoint x t))
      map_one_left := fun x ↦ point_ext rfl rfl (fun t ↦ K.apply_one (prismPoint x t)) }
    prop' := by
      intro s x hx
      refine point_ext (Hr.apply_one x).symm (Hl.apply_one x).symm (fun t ↦ ?_)
      exact K.eq_fst s (prismPoint_boundary (Or.inl hx)) }
  exact ⟨h₀.trans h₁⟩

private def intoKification {X Y : TopCat.{u}} [CompactlyGeneratedSpace X]
    (f : C(X, Y)) : C(X, kification Y) :=
  @ContinuousMap.mk _ _ X.str (kification Y).str f
    ((kificationContinuity X Y f).mpr f.continuous)

private def projectedProductSection (Z R L : TopCat.{u}) :
    C(compactlyGeneratedProduct R (compactlyGeneratedProduct Z L), space (fst Z R) (fst Z L)) := by
  let A := compactlyGeneratedProduct Z R
  let B := compactlyGeneratedProduct Z L
  let Y := compactlyGeneratedProduct R B
  letI : CompactlyGeneratedSpace Y := kificationCompactlyGenerated _
  let r : C(Y, R) := @ContinuousMap.mk _ _ Y.str R.str Prod.fst
    (continuous_fst.comp (coarsen (TopCat.of (R × B))))
  let b : C(Y, B) := @ContinuousMap.mk _ _ Y.str B.str Prod.snd
    (continuous_snd.comp (coarsen (TopCat.of (R × B))))
  let q := (fst Z L).hom.comp b
  let a : C(Y, A) := intoKification (Y := TopCat.of (Z × R)) (q.prodMk r)
  let c : C(Y, C(I, Z)) := ⟨fun x ↦ ContinuousMap.const I (q x),
    ContinuousMap.continuous_const'.comp q.continuous⟩
  exact intoKification (Y := raw (fst Z R) (fst Z L))
    ⟨fun x ↦ ⟨(a x, b x, c x), rfl, rfl⟩,
      (a.continuous.prodMk (b.continuous.prodMk c.continuous)).subtype_mk _⟩

private def shorten (Z R L : TopCat.{u}) :
    C(space (fst Z R) (fst Z L) × I, C(I, Z)) := by
  let X := space (fst Z R) (fst Z L)
  let p := paths (fst Z R) (fst Z L)
  exact (⟨fun q : (X × I) × I ↦ p q.1.1 (σ q.1.2 * q.2),
    ContinuousEval.continuous_eval.comp
      ((p.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).mul
          continuous_snd))⟩ : C((X × I) × I, Z)).curry

theorem projectedProduct_weakEquivalence : PathPullbackSpec.projectedProductWeakEquivalence.{u} := by
  intro Z R L
  let f := fst Z R
  let g := fst Z L
  let X := space f g
  let Y := compactlyGeneratedProduct R (compactlyGeneratedProduct Z L)
  let : CompactlyGeneratedSpace X := kificationCompactlyGenerated _
  let r : C(X, Y) := (projectedProduct Z R L).hom
  let j := projectedProductSection Z R L
  let a := (first f g).comp (⟨Prod.fst, continuous_fst⟩ : C(X × I, X))
  let p := shorten Z R L
  let bRaw : C(X × I, (Z × L)) :=
    ⟨fun q ↦ (p q 1, (second f g q.1).2),
      (((continuous_eval_const (1 : I)).comp p.continuous).prodMk
        (continuous_snd.comp ((coarsen (TopCat.of (Z × L))).comp
          ((second f g).continuous.comp continuous_fst))))⟩
  let b : C(X × I, compactlyGeneratedProduct Z L) :=
    @ContinuousMap.mk _ _ _ (compactlyGeneratedProduct Z L).str bRaw
      (continuous_kification_of_interval (Y := TopCat.of (Z × L)) bRaw)
  let D : C(X × I, raw f g) :=
    ⟨fun q ↦ ⟨(a q, b q, p q), by
        change q.1.val.2.2 (σ q.2 * 0) = f q.1.val.1
        rw [mul_zero, q.1.property.1], rfl⟩,
      (a.continuous.prodMk (b.continuous.prodMk p.continuous)).subtype_mk _⟩
  let H : (ContinuousMap.id X).Homotopy (j.comp r) := {
    toContinuousMap := @ContinuousMap.mk _ _ _ X.str
      (fun q ↦ D (q.2, q.1))
      ((continuous_kification_of_interval (Y := raw f g) D).comp continuous_swap)
    map_zero_left := by
      intro x
      refine point_ext rfl ?_ (fun t ↦ ?_)
      · change (x.val.2.2 (σ 0 * 1), x.val.2.1.2) = x.val.2.1
        rw [unitInterval.symm_zero, one_mul, x.property.2]
        rfl
      · change x.val.2.2 (σ 0 * t) = x.val.2.2 t
        rw [unitInterval.symm_zero, one_mul]
    map_one_left := by
      intro x
      refine point_ext rfl ?_ (fun t ↦ ?_)
      · change (x.val.2.2 (σ 1 * 1), x.val.2.1.2) = (x.val.1.1, x.val.2.1.2)
        rw [unitInterval.symm_one, zero_mul, x.property.1]
        rfl
      · change x.val.2.2 (σ 1 * t) = x.val.1.1
        rw [unitInterval.symm_one, zero_mul, x.property.1]
        rfl }
  exact (whiteheadCompatibility r).mpr
    (P202.Topology.weakHomotopyEquivalence_of_deformation r j (fun _ ↦ rfl) H)

end KTheoryFoundations.Topology.PathPullback
