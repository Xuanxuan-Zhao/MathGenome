import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_5
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Tactic.Linarith

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMesh
noncomputable section
open Set Metric Filter P202.Cellular P202.Cellular.AbstractSimplicialComplex P202.Topology
open scoped Topology
namespace JointTopology.CellApprox
open HMesh
universe u v w
variable {V : Type v} [TopologicalSpace V] {W : Type u}
  {L : AbstractSimplicialComplex W} {D : Chart V}

private theorem smallTarget (D : Chart V) : ball D.c D.r ⊆ D.e.target :=
  ball_subset_closedBall.trans ((closedBall_subset_closedBall (D.rb.trans D.bR).le).trans D.inside)

private theorem pieces_of (reg : regularSpec.{u,0}) (fib : fiberSpec.{u,0})
    (hL : L.IsFinite) (f : L.Realization → V) (g : L.Realization → Coord D.k)
    (a : L.Realization → Coord D.k) (hg : Interpolates L a g)
    (S : Set L.Simplex)
    (cov : ∀ x, f x ∈ D.e.symm '' ball D.c D.r → ∃ s ∈ S, x ∈ range (L.simplexChart s))
    (eq : ∀ s ∈ S, ∀ x ∈ range (L.simplexChart s), f x ∈ D.e.source ∧ D.e (f x) = g x) :
    Pieces L D f := by
  let : Finite L.Simplex := hL.to_subtype
  let A := fun s : L.Simplex => fun i : s.val => a (corner L s i)
  refine ⟨S, A, Set.toFinite _, cov, ?_, (reg L hL A).mono ?_⟩
  · intro s hs p
    obtain ⟨h,e⟩ := eq s hs _ ⟨p,rfl⟩
    exact ⟨h,e.trans (hg.2 s p)⟩
  intro y hy
  refine ⟨hy, ?_⟩
  intro h s hs
  rw [← fib L s (A s) g (hg.2 s) y]
  apply congrArg (Set.image _)
  ext p
  obtain ⟨hm,he⟩ := eq s hs _ ⟨p,rfl⟩
  simp only [mem_ofPred_eq, ← he]
  constructor
  · intro e
    rw [e, D.e.right_inv (smallTarget D h)]
  · intro e
    rw [← e, D.e.left_inv hm]

private def Good {X : Type*} (D : Chart V) (f : X → V) (g : X → Coord D.k) : Set X :=
  {x | f x ∈ D.e.source ∧ dist (D.e (f x)) D.c < (D.b + D.R)/2 ∧
       dist (g x) (D.e (f x)) < min (D.b - D.r) ((D.R - D.b)/2)}

private theorem goodOpen {X : Type*} [TopologicalSpace X] (D : Chart V)
    {f : X → V} {g : X → Coord D.k} (hf : Continuous f) (hg : Continuous g) :
    IsOpen (Good D f g) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h,h₁,h₂⟩
  have hc := (D.e.continuousAt h).comp (hf.continuousAt (x := x))
  exact inter_mem ((D.e.open_source.preimage hf).mem_nhds h)
    (inter_mem ((hc.dist continuousAt_const).eventually (gt_mem_nhds h₁))
      ((hg.continuousAt.dist hc).eventually (gt_mem_nhds h₂)))


private structure Patch (L : AbstractSimplicialComplex W) (D : Chart V)
    (f : L.Realization → V) (h : unitInterval × L.Realization → V) : Prop where
  cont : ∀ p, f p.2 ∈ D.e.source → ContinuousAt h p
  start : ∀ x, f x ∈ D.e.source → h (0,x) = f x
  stays : ∀ p, f p.2 ∈ D.e.source → h p ∈ D.e.source
  fixed : ∀ p, f p.2 ∈ D.e.source → f p.2 ∉ D.e.symm '' closedBall D.c D.R → h p = f p.2
  pieces : ∀ F : L.Realization → V, (∀ x, F x ∈ D.e.source → f x ∈ D.e.source) →
    (∀ x, f x ∈ D.e.source → F x = h (1,x)) → Pieces L D F

private theorem buildPatch (reg : regularSpec.{u,0}) (fib : fiberSpec.{u,0})
    (hL : L.IsFinite) {f : L.Realization → V} (hf : Continuous f)
    (g : L.Realization → Coord D.k) (hg : Interpolates L (D.e ∘ f) g)
    (good : ∀ s : L.Simplex,
      (range (L.simplexChart s) ∩ f ⁻¹' (D.e.symm '' closedBall D.c D.b)).Nonempty →
      range (L.simplexChart s) ⊆ Good D f g) :
    ∃ h, Patch L D f h := by
  let : Finite L.Simplex := hL.to_subtype
  let : CompactSpace L.Realization := ⟨finiteRealization_compact L hL⟩
  let : T2Space L.Realization := (finiteRealization_coordinateEmbedding L hL).t2Space
  let S := {s : L.Simplex |
    (range (L.simplexChart s) ∩ f ⁻¹' (D.e.symm '' closedBall D.c D.b)).Nonempty}
  let A := ⋃ s : S, range (L.simplexChart s.val)
  have hA : IsCompact A := isCompact_iUnion fun s : S =>
    isCompact_range (continuous_simplexChart L s.val)
  have sub : A ⊆ Good D f g := iUnion_subset fun s => good s.val s.property
  obtain ⟨w,hw₀,hw₁,hw⟩ := exists_continuous_zero_one_of_isClosed
    (goodOpen D hf hg.1).isClosed_compl hA.isClosed
    (disjoint_compl_left_iff_subset.mpr sub)
  let z := D.e ∘ f
  let q := fun p : unitInterval × L.Realization =>
    ((p.1 : ℝ) * w p.2) • (g p.2 - z p.2) + z p.2
  have zero : ∀ p : unitInterval × L.Realization, p.2 ∉ Good D f g → q p = z p.2 := by
    intro p hp
    have e : w p.2 = 0 := hw₀ hp
    simp [q,e]
  have near : ∀ p : unitInterval × L.Realization, p.2 ∈ Good D f g →
      dist (q p) (z p.2) < min (D.b - D.r) ((D.R - D.b)/2) := by
    intro p hp
    have h₀ : 0 ≤ (p.1 : ℝ) * w p.2 := mul_nonneg p.1.property.1 (hw _).1
    have h₁ : (p.1 : ℝ) * w p.2 ≤ 1 :=
      (mul_le_of_le_one_left (hw _).1 p.1.property.2).trans (hw _).2
    unfold q
    rw [dist_add_self_left, norm_smul, Real.norm_of_nonneg h₀, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg h₁) hp.2.2
  have tgt : ∀ p : unitInterval × L.Realization, f p.2 ∈ D.e.source → q p ∈ D.e.target := by
    intro p hp
    by_cases h : p.2 ∈ Good D f g
    · apply D.inside
      rw [mem_closedBall]
      have h₁ : dist (z p.2) D.c < (D.b + D.R)/2 := h.2.1
      linarith [(lt_min_iff.mp (near p h)).2, dist_triangle (q p) (z p.2) D.c]
    rw [zero p h]
    exact D.e.map_source hp
  refine ⟨D.e.symm ∘ q, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply (D.e.continuousAt_symm (tgt p hp)).comp
    have hz : ContinuousAt (fun t : unitInterval × L.Realization => z t.2) p :=
      ((D.e.continuousAt hp).comp (hf.continuousAt (x := p.2))).comp continuousAt_snd
    exact ((continuous_fst.subtype_val.continuousAt.mul
      (w.continuous.comp continuous_snd).continuousAt).smul
        ((hg.1.comp continuous_snd).continuousAt.sub hz)).add hz
  · intro x hx
    simpa [q,z] using D.e.left_inv hx
  · exact fun p hp => D.e.map_target (tgt p hp)
  · intro p hp ho
    have hn : p.2 ∉ Good D f g := by
      intro h
      exact ho ⟨_, mem_closedBall.mpr (by linarith [h.2.1,D.bR] :
        dist (D.e (f p.2)) D.c ≤ D.R), D.e.left_inv hp⟩
    rw [Function.comp_apply, zero p hn]
    exact D.e.left_inv hp
  intro F rev eq
  apply pieces_of reg fib hL F g _ hg S
  · rintro x ⟨y,hy,he⟩
    have hx := rev x (he ▸ D.e.map_target (smallTarget D hy) : F x ∈ D.e.source)
    have e : q (1,x) = y := by
      have ee := (eq x hx).symm.trans he.symm
      exact D.e.symm.injOn (tgt (1,x) hx) (smallTarget D hy) ee
    have hb : dist (z x) D.c ≤ D.b := by
      have h₁ := mem_ball.mp hy
      by_cases h : x ∈ Good D f g
      · have ht := (lt_min_iff.mp (near (1,x) h)).1
        change dist (q (1,x)) (z x) < _ at ht
        rw [e, dist_comm] at ht
        linarith [dist_triangle (z x) y D.c]
      · rw [zero (1,x) h] at e
        change z x = y at e
        rw [e]
        exact (h₁.trans D.rb).le
    obtain ⟨s,hs⟩ := mem_iUnion.mp (show x ∈ ⋃ s, range (L.simplexChart s) by
      rw [simplexCharts_cover]; trivial)
    exact ⟨s, ⟨x, hs, z x, mem_closedBall.mpr hb, D.e.left_inv hx⟩, hs⟩
  · intro s hs x hx
    have hm := (good s hs hx).1
    have e : w x = 1 := hw₁ (mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩)
    rw [eq x hm, Function.comp_apply, D.e.right_inv (tgt (1,x) hm)]
    exact ⟨D.e.map_target (tgt (1,x) hm), by simp [q,e]⟩

private theorem eventuallyPatch (interp : interpolationSpec.{u,0})
    (reg : regularSpec.{u,0}) (fib : fiberSpec.{u,0})
    (K : AbstractSimplicialComplex W) (hK : K.IsFinite)
    (D : Chart V) (f : K.Realization → V) (hf : Continuous f) :
    ∀ᶠ n in atTop, (K.Subdivision n).IsFinite → Continuous (K.iteratedSubdivisionMap n) →
      ∃ h, Patch (K.Subdivision n) D (f ∘ K.iteratedSubdivisionMap n) h := by
  let C := f ⁻¹' (D.e.symm '' closedBall D.c D.b)
  let U := f ⁻¹' (D.e.symm '' ball D.c ((D.b + D.R)/2))
  have hC : IsCompact C := (finiteRealization_compact K hK).of_isClosed_subset
    (D.middle.preimage hf) (subset_univ _)
  have sub : ball D.c ((D.b + D.R)/2) ⊆ D.e.target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith [D.bR])).trans D.inside)
  have hU : IsOpen U := (D.e.isOpen_image_symm_of_subset_target isOpen_ball sub).preimage hf
  have cu : C ⊆ U := preimage_mono (image_mono (closedBall_subset_ball (by linarith [D.bR])))
  have hc : ContinuousOn (D.e ∘ f) U := by
    apply D.e.continuousOn.comp hf.continuousOn
    rintro x ⟨y,hy,he⟩
    rw [← he]
    exact D.e.map_target (sub hy)
  obtain ⟨N,hN⟩ := interp K hK C U hC hU cu _ hc
    (min (D.b - D.r) ((D.R - D.b)/2)) (lt_min (by linarith [D.rb]) (by linarith [D.bR]))
  refine eventually_atTop.2 ⟨N, fun n hn hL hcont => ?_⟩
  obtain ⟨g,hg,hclose⟩ := hN n hn
  apply buildPatch reg fib hL (hf.comp hcont) g hg
  rintro s ⟨p,hp,hcp⟩ x hx
  obtain ⟨⟨y,hy,he⟩,hd⟩ := hclose s ⟨_,⟨p,hp,rfl⟩,hcp⟩ x ⟨s,hx,x,hx,hx⟩
  refine ⟨?_,?_,hd⟩
  · rw [Function.comp_apply, ← he]
    exact D.e.map_target (sub hy)
  · rw [Function.comp_apply, ← he, D.e.right_inv (sub hy)]
    exact hy

private theorem glue {J : Type w} [Finite J] (D : J → Chart V)
    (dis : Pairwise (fun i j => Disjoint (D i).e.source (D j).e.source))
    (f : L.Realization → V) (hf : Continuous f)
    (patches : ∀ i, ∃ h, Patch L (D i) f h) :
    ∃ H : unitInterval × L.Realization → V, Continuous H ∧
      (∀ x, H (0,x) = f x) ∧
      (∀ t x, (∀ i, f x ∉ (D i).e.source) → H (t,x) = f x) ∧
      (∀ i t x, f x ∈ (D i).e.source → H (t,x) ∈ (D i).e.source) ∧
      ∀ i, Pieces L (D i) (fun x => H (1,x)) := by
  classical
  choose h hh using patches
  have unique : ∀ i j y, y ∈ (D i).e.source → y ∈ (D j).e.source → i = j := by
    intro i j y a b
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) a b
  have ex : ∀ p : unitInterval × L.Realization, ∃ y : V,
      (∀ i, f p.2 ∈ (D i).e.source → y = h i p) ∧
      ((∀ i, f p.2 ∉ (D i).e.source) → y = f p.2) := by
    intro p
    by_cases he : ∃ i, f p.2 ∈ (D i).e.source
    · obtain ⟨i,hi⟩ := he
      exact ⟨h i p, fun j hj => by rw [unique i j _ hi hj], fun no => (no i hi).elim⟩
    exact ⟨f p.2, fun i hi => (he ⟨i,hi⟩).elim, fun _ => rfl⟩
  choose H hH using ex
  have stays : ∀ i t x, f x ∈ (D i).e.source → H (t,x) ∈ (D i).e.source := by
    intro i t x hx
    rw [(hH (t,x)).1 i hx]
    exact (hh i).stays _ hx
  refine ⟨H, ?_, ?_, fun t x => (hH (t,x)).2, stays, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    by_cases he : ∃ i, f p.2 ∈ (D i).e.source
    · obtain ⟨i,hi⟩ := he
      apply ((hh i).cont p hi).congr
      filter_upwards [((D i).e.open_source.preimage (hf.comp
        (continuous_snd (X := unitInterval)))).mem_nhds hi] with q hq
      exact ((hH q).1 i hq).symm
    apply (hf.comp continuous_snd).continuousAt.congr
    have outside : ∀ᶠ q : unitInterval × L.Realization in 𝓝 p,
        ∀ i, f q.2 ∉ (D i).e.symm '' closedBall (D i).c (D i).R := by
      apply eventually_all.mpr
      intro i
      apply ((D i).large.isOpen_compl.preimage (hf.comp continuous_snd)).mem_nhds
      rintro ⟨y,hy,ey⟩
      apply he
      refine ⟨i, ?_⟩
      change (D i).e.symm y = f p.2 at ey
      rw [← ey]
      exact (D i).e.map_target ((D i).inside hy)
    filter_upwards [outside] with q hq
    by_cases ht : ∃ i, f q.2 ∈ (D i).e.source
    · obtain ⟨i,hi⟩ := ht
      exact (((hH q).1 i hi).trans ((hh i).fixed q hi (hq i))).symm
    exact ((hH q).2 (not_exists.mp ht)).symm
  · intro x
    by_cases he : ∃ i, f x ∈ (D i).e.source
    · obtain ⟨i,hi⟩ := he
      exact ((hH (0,x)).1 i hi).trans ((hh i).start x hi)
    exact (hH (0,x)).2 (not_exists.mp he)
  · intro i
    apply (hh i).pieces _ _ (fun x hx => (hH (1,x)).1 i hx)
    intro x hx
    by_cases he : ∃ j, f x ∈ (D j).e.source
    · obtain ⟨j,hj⟩ := he
      rw [unique i j _ hx (stays j 1 x hj)]
      exact hj
    rwa [← (hH (1,x)).2 (not_exists.mp he)]

theorem approximation_conditional (mesh : meshSpec.{u}) (interp : interpolationSpec.{u,0})
    (reg : regularSpec.{u,0}) (fib : fiberSpec.{u,0}) : approximationSpec.{u,v,w} := by
  intro W K hK V inst J fj D dis f hf
  obtain ⟨d,hd,_⟩ := finite_realization_metric K hK
  obtain ⟨N,hN⟩ := mesh K hK d hd 1 zero_lt_one
  have ev := eventually_all.mpr (fun i => eventuallyPatch interp reg fib K hK (D i) f hf)
  obtain ⟨n, hn, hall⟩ := ((eventually_ge_atTop N).and ev).exists
  obtain ⟨hL,⟨e,he⟩,_⟩ := hN n hn
  have hc : Continuous (K.iteratedSubdivisionMap n) := he ▸ e.continuous
  obtain ⟨H,hH,start,fixed,stays,pieces⟩ :=
    glue (L := K.Subdivision n) D dis _ (hf.comp hc) (fun i => hall i hL hc)
  refine ⟨fun p => H (p.1,e.symm p.2), n,
    hH.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)),
    ?_, ?_, ?_, hL, ⟨e,he⟩, fun m hm => iteratedSubdivision_simplex_card_bound K m hm n, ?_⟩
  · intro x
    simpa only [Function.comp_apply, ← he, e.apply_symm_apply] using start (e.symm x)
  · intro t x hx
    have h := fixed t (e.symm x)
    simp only [Function.comp_apply, ← he, e.apply_symm_apply] at h
    exact h hx
  · intro i t x hx
    have h := stays i t (e.symm x)
    simp only [Function.comp_apply, ← he, e.apply_symm_apply] at h
    exact h hx
  · intro i
    simp only [← he, e.symm_apply_apply]
    exact pieces i

end JointTopology.CellApprox

universe v8_closure_f89b229e99d23d93_u0 v8_closure_f89b229e99d23d93_u1 v8_closure_f89b229e99d23d93_u2
theorem _root_.«JointTopology».«CellApprox».«approximation» : _root_.«JointTopology».«CellApprox».«approximationSpec».{v8_closure_f89b229e99d23d93_u0, v8_closure_f89b229e99d23d93_u1, v8_closure_f89b229e99d23d93_u2} :=
  @_root_.«JointTopology».«CellApprox».«approximation_conditional».{v8_closure_f89b229e99d23d93_u0, v8_closure_f89b229e99d23d93_u1, v8_closure_f89b229e99d23d93_u2} (@_root_.«JointTopology».«HMesh».«mesh».{v8_closure_f89b229e99d23d93_u0}) (@_root_.«JointTopology».«HMesh».«interpolation».{v8_closure_f89b229e99d23d93_u0, 0}) (@_root_.«JointTopology».«HMesh».«regular».{v8_closure_f89b229e99d23d93_u0, 0}) (@_root_.«JointTopology».«HMesh».«fiber».{v8_closure_f89b229e99d23d93_u0, 0})
