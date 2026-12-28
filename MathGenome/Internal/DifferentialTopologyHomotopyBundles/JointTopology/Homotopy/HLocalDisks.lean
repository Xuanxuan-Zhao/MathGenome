import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalDisks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_5
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric Filter P202.Cellular P202.Cellular.AbstractSimplicialComplex P202.Topology
open scoped Topology
namespace JointTopology.CellApprox
open HMesh
open private full_of_open augmented_eq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMesh
open private smallTarget from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_5
universe u v w
variable {W : Type u} {L : AbstractSimplicialComplex W}
  {V : Type v} [TopologicalSpace V] {D : Chart V}


private theorem avoidFaces (s : L.Simplex) (a : s.val → Coord D.k)
    [CompleteSpace (Coord D.k)] :
    ∃ U : Set (Coord D.k), IsOpen U ∧ Dense U ∧
      ∀ q ∈ U, Function.Injective (augmented a) →
        ∀ w, augmented a w = (1,q) → ∀ i, w i ≠ 0 := by
  classical
  let P (i : s.val) : (s.val → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let S (i : s.val) := (LinearMap.ker (P i)).map (augmented a)
  let G (i : s.val) : Set (Coord D.k) := {y | (1,y) ∈ S i → S i = ⊤}
  have ho (i) : IsOpen (G i) := by
    by_cases h : S i = ⊤
    · simp [G,h]
    have eq : G i = ((fun y : Coord D.k => ((1 : ℝ),y)) ⁻¹' (S i : Set _))ᶜ := by
      ext; simp [G,h]
    rw [eq]
    exact ((S i).closed_of_finiteDimensional.preimage
      (continuous_const.prodMk continuous_id)).isOpen_compl
  have hd (i) : Dense (G i) := by
    rw [dense_iff_inter_open]
    intro U hu hn
    by_contra he
    have h : ∀ y ∈ U, (1,y) ∈ S i := by
      intro y hy
      by_contra hh
      exact he ⟨y,hy,fun h' => (hh h').elim⟩
    obtain ⟨x,hx⟩ := hn
    exact he ⟨x,hx,fun _ => full_of_open _ U hu ⟨x,hx⟩ h⟩
  refine ⟨⋂ i, G i, isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd, ?_⟩
  intro q hq inj w hw i hi
  have ht : S i = ⊤ := mem_iInter.mp hq i ⟨w,hi,hw⟩
  have h1 : augmented a (fun _ => 1) ∈ S i := ht.symm ▸ Submodule.mem_top
  obtain ⟨z,hz,he⟩ := h1
  change z i = 0 at hz
  rw [inj he] at hz
  exact one_ne_zero hz


private def Active {s : L.Simplex} (a : s.val → Coord D.k) (Y : Set (Coord D.k)) : Prop :=
  s.val.card = D.k + 1 ∧ ∃ e : (s.val → ℝ) ≃ₗ[ℝ] ℝ × Coord D.k,
    (∀ w, e w = augmented a w) ∧ ∀ y ∈ Y, ∀ i, 0 < e.symm (1,y) i

private theorem stable {s : L.Simplex} (a : s.val → Coord D.k)
    (bound : s.val.card ≤ D.k + 1) (q : Coord D.k)
    (reg : (1,q) ∈ LinearMap.range (augmented a) →
      Function.Surjective (augmented a) ∧
      Module.finrank ℝ (LinearMap.ker (augmented a)) + Module.finrank ℝ (Coord D.k) + 1 =
        s.val.card)
    (avoid : Function.Injective (augmented a) →
      ∀ w, augmented a w = (1,q) → ∀ i, w i ≠ 0) :
    ∃ U ∈ 𝓝 q, Active (L := L) (D := D) (s := s) a U ∨
      ∀ y ∈ U, ∀ w, augmented a w = (1,y) → ¬ ∀ i, 0 ≤ w i := by
  by_cases hr : (1,q) ∈ LinearMap.range (augmented a)
  · obtain ⟨surj,h⟩ := reg hr
    rw [finrank_euclideanSpace_fin] at h
    have inj : Function.Injective (augmented a) :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
    let e := LinearEquiv.ofBijective (augmented a) ⟨inj,surj⟩
    have hc (i : s.val) : Continuous (fun y : Coord D.k => e.symm (1,y) i) :=
      (continuous_apply i).comp (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_const.prodMk continuous_id))
    by_cases hp : ∀ i, 0 ≤ e.symm (1,q) i
    · have he : ∀ᶠ y in 𝓝 q, ∀ i, 0 < e.symm (1,y) i := by
        apply eventually_all.mpr
        intro i
        exact (hc i).continuousAt.eventually (lt_mem_nhds
          ((hp i).lt_of_ne (avoid inj _ (e.apply_symm_apply (1,q)) i).symm))
      exact ⟨_,he,Or.inl ⟨by omega,e,fun _ => rfl,fun _ hy => hy⟩⟩
    push Not at hp
    obtain ⟨i,hi⟩ := hp
    refine ⟨{y | e.symm (1,y) i < 0}, (hc i).continuousAt.eventually
      (gt_mem_nhds hi), Or.inr ?_⟩
    intro y hy w hw pos
    have eq : w = e.symm (1,y) := e.injective (hw.trans (e.apply_symm_apply _).symm)
    rw [eq] at pos
    exact not_lt.mpr (pos i) hy
  have hc := (LinearMap.range (augmented a)).closed_of_finiteDimensional
  refine ⟨_, (hc.preimage (continuous_const.prodMk (continuous_id (X := Coord D.k)))).isOpen_compl.mem_nhds
    (x := q) hr, Or.inr ?_⟩
  exact fun y hy w hw _ => hy ⟨w,hw⟩


private theorem oneDisk {s : L.Simplex} {f : L.Realization → V}
    (hf : Continuous f) (a : s.val → Coord D.k)
    (aff : ∀ p : L.GeometricSimplex s, f (L.simplexChart s p) ∈ D.e.source ∧
      D.e (f (L.simplexChart s p)) = ∑ i : s.val, p.weights i • a i)
    {Y : Set (Coord D.k)} (closed : IsClosed Y) (inside : Y ⊆ D.e.target)
    (act : Active (L := L) (D := D) (s := s) a Y) :
    let B := D.e.symm '' Y
    let A := range (L.simplexChart s) ∩ f ⁻¹' B
    s.val.card = D.k + 1 ∧
      (∃ e : (s.val → ℝ) ≃ₗ[ℝ] ℝ × Coord D.k, ∀ p : L.GeometricSimplex s,
        f (L.simplexChart s p) ∈ D.e.source ∧
        e (fun i => p.weights i) = (1, D.e (f (L.simplexChart s p)))) ∧
      A ⊆ L.simplexChart s '' L.simplexInterior s ∧ IsClosed A ∧ BijOn f A B := by
  intro B A
  obtain ⟨card,e,he,pos⟩ := act
  let g := fun p => D.e (f (L.simplexChart s p))
  have eq (p : L.GeometricSimplex s) : e (fun i => p.weights i) = (1,g p) := by
    have ht := p.total
    rw [Finsupp.sum_fintype _ _ (by simp)] at ht
    unfold g
    rw [he, augmented_eq, ht, (aff p).2]
  have iffB (p : L.GeometricSimplex s) : f (L.simplexChart s p) ∈ B ↔ g p ∈ Y := by
    constructor
    · rintro ⟨y,hy,h⟩
      unfold g
      rwa [← h,D.e.right_inv (inside hy)]
    exact fun h => ⟨_,h,D.e.left_inv (aff p).1⟩
  refine ⟨card,⟨e,fun p => ⟨(aff p).1,eq p⟩⟩,?_,?_,fun _ hx => hx.2,?_,?_⟩
  · rintro _ ⟨⟨p,rfl⟩,hp⟩
    refine ⟨p,?_,rfl⟩
    intro i
    have h := pos _ ((iffB p).mp hp) i
    rwa [← eq p,e.symm_apply_apply] at h
  · let : T2Space L.Realization := simplicialHausdorff L
    have hg : Continuous g := D.e.continuousOn.comp_continuous
      (hf.comp (continuous_simplexChart L s)) (fun p => (aff p).1)
    have hA : A = L.simplexChart s '' (g ⁻¹' Y) := by
      ext x
      constructor
      · rintro ⟨⟨p,rfl⟩,hp⟩
        exact ⟨p,(iffB p).mp hp,rfl⟩
      rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,(iffB p).mpr hp⟩
    rw [hA]
    exact ((closed.preimage hg).isCompact.image (continuous_simplexChart L s)).isClosed
  · rintro _ ⟨⟨p,rfl⟩,_⟩ _ ⟨⟨t,rfl⟩,_⟩ h
    have hpt : (fun i => p.weights i) = (fun i => t.weights i) := by
      apply e.injective
      rw [eq, eq]
      unfold g
      rw [h]
    have : p = t := by ext i; exact congrFun hpt i
    rw [this]
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨p,hp,_⟩ := (HMesh.fiber L s a (D.e ∘ f) (fun p => (aff p).2) y ▸
      (show e.symm (1,y) ∈ slice a y from
        ⟨fun i => (pos y hy i).le, by rw [← he,e.apply_symm_apply]⟩) :
      e.symm (1,y) ∈ (fun p : L.GeometricSimplex s => fun i => p.weights i) ''
        {p | (D.e ∘ f) (L.simplexChart s p) = y})
    change D.e (f (L.simplexChart s p)) = y at hp
    have h : f (L.simplexChart s p) = D.e.symm y := by
      rw [← hp,D.e.left_inv (aff p).1]
    exact ⟨_,⟨⟨p,rfl⟩,⟨y,hy,h.symm⟩⟩,h⟩


theorem Pieces.localDisks {f : L.Realization → V}
    (pieces : Pieces L D f) (hf : Continuous f) (hL : L.IsFinite)
    (bound : ∀ s : L.Simplex, s.val.card ≤ D.k + 1) :
    LocalDisks L D f := by
  classical
  intro ε hε
  obtain ⟨S,a,_,cov,aff,reg⟩ := pieces
  let : Finite L.Simplex := hL
  choose G ho hd avoid using fun s => avoidFaces (L := L) (D := D) s (a s)
  obtain ⟨q,⟨hb,hg⟩,hq⟩ := reg.inter_open_nonempty
    (ball D.c D.r ∩ ⋂ s, G s) (isOpen_ball.inter (isOpen_iInter_of_finite ho))
    ((dense_iInter_of_isOpen ho hd).inter_open_nonempty _ isOpen_ball
      ⟨D.c,mem_ball_self D.pos⟩)
  choose U hu casesU using fun s => stable (L := L) (D := D) (s := s) (a s)
    (bound s) q (fun h => ⟨(hq.1 s h).1,(hq.1 s h).2.1⟩) (avoid s q (mem_iInter.mp hg s))
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hb) (iInter_mem.mpr hu))
  let r := min δ (ε/2)
  let Y := closedBall q r
  have sub : Y ⊆ ball D.c D.r ∩ ⋂ s, U s :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub
  have inside : Y ⊆ D.e.target := fun y hy => smallTarget D (sub hy).1
  let T := {s : L.Simplex | s ∈ S ∧ Active (L := L) (D := D) (s := s) (a s) Y}
  have disks (s) (hs : s ∈ T) := oneDisk (L := L) (D := D) (s := s)
    hf (a s) (aff s hs.1) (show IsClosed Y from isClosed_closedBall) inside hs.2
  refine ⟨q,r,T,lt_min hδ (half_pos hε),lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε),
    fun _ hy => (sub hy).1,Set.toFinite _,?_⟩
  intro B A
  refine ⟨?_,?_,disks⟩
  · apply Subset.antisymm _ (iUnion_subset fun s => iUnion_subset fun _ => inter_subset_right)
    rintro x ⟨y,hy,he⟩
    obtain ⟨s,hs,p,rfl⟩ := cov x ⟨y,(sub hy).1,he⟩
    refine mem_iUnion₂.mpr ⟨s,⟨hs,?_⟩,⟨p,rfl⟩,y,hy,he⟩
    have hU : Y ⊆ U s := fun z hz => mem_iInter.mp (sub hz).2 s
    rcases casesU s with ⟨card,e,eq,pos⟩ | no
    · exact ⟨card,e,eq,fun z hz => pos z (hU hz)⟩
    have ht := p.total
    rw [Finsupp.sum_fintype _ _ (by simp)] at ht
    exfalso
    apply no y (hU hy) (fun i => p.weights i) _ p.nonneg
    rw [augmented_eq,ht,← (aff s hs p).2,← he,D.e.right_inv (inside hy)]
  · rw [Set.pairwiseDisjoint_iff]
    rintro s hs t ht ⟨x,hx,hx'⟩
    have supp (i) (hi : i ∈ T) (h : x ∈ A i) :=
      (simplicialChart_interior L i x).mp ((disks i hi).2.2.1 h)
    exact Subtype.ext ((supp s hs hx).symm.trans (supp t ht hx'))

theorem localDisks : localDisksSpec.{u,v,w} := by
  intro W K hK m _ bound V inst J fj D dim dis f hf
  obtain ⟨H,n,hH,start,fixed,stays,hL,⟨e,he⟩,card,pieces⟩ :=
    approximation K hK D dis f hf
  refine ⟨H,n,hH,start,fixed,stays,hL,⟨e,he⟩,fun i =>
    (pieces i).localDisks ?_ hL ?_⟩
  · rw [← he]
    exact hH.comp (continuous_const.prodMk e.continuous)
  · rw [dim i]
    exact card _ bound

end JointTopology.CellApprox
