import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesMayGeometry

noncomputable section
open Set Topology KTheoryFoundations.QuasifibrationExcisionSpec
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesApproximation.May
open Layout Whisker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem projections : GeometrySpec.projections :=
  fun _ => ⟨first_zero, second_zero, raiseHomeo_apply⟩

private lemma closedAll {A J : Type} [TopologicalSpace A] {P : A → J → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter h

private lemma closedImp {A : Type} [TopologicalSpace A] {p : Prop} {P : A → Prop}
    (h : p → IsClosed {x | P x}) : IsClosed {x | p → P x} := by
  by_cases hp : p
  · simpa [hp] using h hp
  simp [hp]

private lemma closedSome {A J : Type} [TopologicalSpace A] [Finite J] {P : A → J → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∃ i, P x i} := by
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite h

variable {r n : ℕ}

private lemma deadClosed {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    {f : A → Particle Z (Sph r)} (hf : Continuous f) :
    IsClosed {x | ¬ live (pole r) (f x)} := by
  simp only [live,not_and_or,ne_eq,not_not]
  exact (isClosed_eq hf.snd.fst continuous_const).union (isClosed_eq hf.snd.snd continuous_const)

namespace Fiber

abbrev Target (r : ℕ) := StrictFiber (second r) (origin (r+1))

def up (r : ℕ) : Rectangles.Space r → Target r :=
  Quotient.lift (fun v => (⟨plane.pack _ (insert v),(second_zero _).mpr (insert_full v)⟩ : Target r))
    (by
      intro u v h
      apply Subtype.ext
      apply eq_of_full (insert_full u) (insert_full v)
      rw [insert_graph,insert_graph]
      exact h)

lemma up_injective : Function.Injective (up r) := by
  intro x y
  obtain ⟨u,rfl⟩ := Rectangles.pack_quot.surjective x
  obtain ⟨v,rfl⟩ := Rectangles.pack_quot.surjective y
  intro h
  have e : plane.graph _ (insert u) = plane.graph _ (insert v) :=
    Quotient.exact (congrArg Subtype.val h)
  apply Quotient.sound
  change Rectangles.graph u = Rectangles.graph v
  rw [← insert_graph,← insert_graph,e]

lemma up_continuous : Continuous (up r) := by
  apply Rectangles.pack_quot.continuous_iff.mpr
  apply Continuous.subtype_mk (f := plane.pack _ ∘ insert)
  apply (plane.pack_quot _).continuous.comp
  apply continuous_sigma_iff.mpr
  intro m
  apply continuous_sigmaMk.comp (f := allUp)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  unfold bead
  have hv : Continuous fun a : Rectangles.Ordered r m => a.val := continuous_subtype_val
  have hp := (continuous_apply i).comp (continuous_subtype_val.comp hv.fst.fst)
  have hw := (continuous_apply i).comp hv.snd
  exact ((hp.fst.prodMk (hw.fst.subtype_mk _)).prodMk (hp.snd.prodMk (hw.snd.subtype_mk _))).prodMk
    (((continuous_apply i).comp hv.fst.snd).prodMk continuous_const)

def piece (r : ℕ) (s : Set (Fin n)) : Set (Two r n) :=
  {u | (∀ i, i ∉ s → ¬ live (pole r) (u.val i)) ∧
    (∀ i, i ∈ s → (u.val i).2.2 = 1) ∧
    (∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j → separated (u.val i) (u.val j))}

lemma piece_closed (s : Set (Fin n)) : IsClosed (piece r s) := by
  have hc (i : Fin n) : Continuous fun u : Two r n => u.val i :=
    (continuous_apply _).comp continuous_subtype_val
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact closedAll fun i => closedImp fun _ => deadClosed (hc i)
  · exact closedAll fun i => closedImp fun _ => isClosed_eq (hc i).snd.snd continuous_const
  · refine closedAll fun i => closedImp fun _ => closedAll fun j => closedImp fun _ =>
      closedImp fun _ => ?_
    unfold separated centre size
    have hw (l) := continuous_subtype_val.comp (hc l).fst.fst.snd
    have hh (l) := continuous_subtype_val.comp (hc l).fst.snd.snd
    exact (isClosed_le ((hw i).add (hw j)) ((hc i).fst.fst.fst.dist (hc j).fst.fst.fst)).union
      (isClosed_le ((hh i).add (hh j)) ((hc i).fst.snd.fst.dist (hc j).fst.snd.fst))

lemma covered (u : Two r n) (h : full plane (pole r) ⟨n,u⟩) :
    ∃ s, u ∈ piece r s := by
  have ht (i) (hi : live (pole r) (u.val i)) := h _ ⟨hi,i,rfl⟩
  exact ⟨{i | live (pole r) (u.val i)}, fun _ hi => hi, ht,
    fun i hi j hj hij => (sep_iff _ _ (ht i hi) (ht j hj)).mpr (u.property _ _ hij hi hj)⟩

lemma chart (r : ℕ) (s : Set (Fin n)) :
    ∃ f : piece r s → Rectangles.Raw r, Continuous f ∧
      ∀ a, (up r (Rectangles.pack (f a))).val = plane.pack _ ⟨n,a.val⟩ := by
  classical
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let g : Fin k → Fin n := fun i => (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let x (a : piece r s) (i : Fin k) := a.val.val (g i)
  have sep (a : piece r s) (i j) (h : i ≠ j) : separated (x a i) (x a j) :=
    a.property.2.2 _ (e i).property _ (e j).property (hg.ne h)
  let v : piece r s → Rectangles.Ordered r k := fun a =>
    ⟨((⟨centre ∘ x a,fun i j hij => by
        by_contra h
        exact distinct (sep a i j h) hij⟩,fun i => (x a i).2.1),size ∘ x a),
      fun i => ⟨(x a i).1.1.2.property,(x a i).1.2.2.property⟩,sep a⟩
  have hv : Continuous v := by
    have hx (i) : Continuous fun a : piece r s => x a i :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact ((continuous_pi fun i => (hx i).fst.fst.fst.prodMk (hx i).fst.snd.fst).subtype_mk _ |>.prodMk
      (continuous_pi fun i => (hx i).snd.fst)).prodMk
        (continuous_pi fun i => (continuous_subtype_val.comp (hx i).fst.fst.snd).prodMk
          (continuous_subtype_val.comp (hx i).fst.snd.snd))
  refine ⟨Sigma.mk k ∘ v, continuous_sigmaMk.comp hv, ?_⟩
  intro a
  have inside (i) (hi : live (pole r) (a.val.val i)) : i ∈ s :=
    Classical.byContradiction fun h => a.property.1 i h hi
  have ht (i) (hi : i ∈ s) := a.property.2.1 i hi
  apply eq_of_full (insert_full ⟨k,v a⟩) (by
    rintro _ ⟨h,i,rfl⟩
    exact ht i (inside i h))
  rw [insert_graph]
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨x a i,⟨⟨hi,by rw [show (x a i).2.2 = 1 from ht _ (e i).property]; exact one_ne_zero⟩,
      g i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨hi,i,rfl⟩,rfl⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨i,inside i hi⟩
    have he : g j = i := congrArg Subtype.val hj
    subst i
    exact ⟨j,hi.1,rfl⟩

lemma up_surjective : Function.Surjective (up r) := by
  rintro ⟨y,hy⟩
  obtain ⟨⟨m,u⟩,rfl⟩ := (plane.pack_quot (pole r)).surjective y
  obtain ⟨s,h⟩ := covered u ((second_zero _).mp hy)
  obtain ⟨f,_,he⟩ := chart r s
  exact ⟨_,Subtype.ext (he ⟨u,h⟩)⟩

lemma up_closed : IsClosedMap (up r) := by
  intro K hK
  suffices H : IsClosed (Subtype.val '' (up r '' K)) by
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      H.preimage (continuous_subtype_val (p := fun x => second r x = origin (r+1)))
  rw [(isQuotientMap_iff_isClosed.mp (plane.pack_quot (pole r))).2,isClosed_sigma_iff]
  intro m
  choose f hf he using fun s : Set (Fin m) => chart r s
  have eq : Sigma.mk m ⁻¹' (plane.pack (pole r) ⁻¹' (Subtype.val '' (up r '' K))) =
      ⋃ s, Subtype.val '' ((Rectangles.pack ∘ f s) ⁻¹' K) := by
    ext u
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,e⟩
      have hy : second r (plane.pack _ ⟨m,u⟩) = origin (r+1) :=
        (congrArg (second r) e.symm).trans (up r x).property
      obtain ⟨s,h⟩ := covered u ((second_zero _).mp hy)
      refine mem_iUnion.mpr ⟨s,⟨u,h⟩,?_,rfl⟩
      have hh : Rectangles.pack (f s ⟨u,h⟩) = x :=
        up_injective (Subtype.ext ((he s ⟨u,h⟩).trans e.symm))
      change Rectangles.pack (f s ⟨u,h⟩) ∈ K
      rwa [hh]
    · intro h
      obtain ⟨s,a,ha,rfl⟩ := mem_iUnion.mp h
      exact ⟨_,⟨_,ha,rfl⟩,he s a⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun s => (piece_closed s).isClosedMap_subtype_val _
    (hK.preimage (Rectangles.pack_quot.continuous.comp (hf s)))

def homeo (r : ℕ) : Rectangles.Space r ≃ₜ Target r :=
  (Equiv.ofBijective (up r) ⟨up_injective,up_surjective⟩).toHomeomorphOfContinuousClosed
    up_continuous up_closed

end Fiber

theorem identification : GeometrySpec.identification := by
  intro r
  refine ⟨Fiber.homeo r,fun _ => rfl,?_⟩
  apply Quotient.sound
  change plane.graph _ (Fiber.insert (emptyRect r)) = plane.graph _ (plane.nil _)
  rw [plane.graph_nil]
  exact eq_empty_of_forall_notMem fun _ ⟨_,i,_⟩ => Fin.elim0 i

namespace Filtration

def indices (u : One r n) := {i | live (pole r) (u.val i)}

lemma count (u : One r n) :
    (horizontal.graph (pole r) ⟨n,u⟩).ncard = (indices u).ncard := by
  have he : horizontal.graph (pole r) ⟨n,u⟩ = u.val '' indices u := by
    ext x
    exact ⟨fun ⟨h,i,e⟩ => ⟨i,by rw [← e] at h; exact h,e⟩,fun ⟨i,h,e⟩ =>
      ⟨by rw [← e]; exact h,i,e⟩⟩
  rw [he]
  apply InjOn.ncard_image
  intro i hi j hj h
  by_contra hn
  have a := u.property i j hn hi hj
  rw [h] at a
  have bad := (horizontal.width (u.val j).1).not_ge
  exact a.elim id (fun b => b.elim (fun e => bad e.1) (fun e => bad e.1))

def level (r k : ℕ) : Set (TotalOne r) := {y | (survivors r y).ncard ≤ k}

lemma level_closed (r k : ℕ) : IsClosed (level r k) := by
  rw [(isQuotientMap_iff_isClosed.mp (horizontal.pack_quot (pole r))).2,isClosed_sigma_iff]
  intro m
  have he : Sigma.mk m ⁻¹' (horizontal.pack (pole r) ⁻¹' level r k) =
      {u : One r m | ∃ s : {s : Set (Fin m) // s.ncard ≤ k},
        ∀ i, i ∉ s.val → ¬ live (pole r) (u.val i)} := by
    ext u
    change (horizontal.graph (pole r) ⟨m,u⟩).ncard ≤ k ↔ ∃ _, _
    rw [count]
    constructor
    · exact fun h => ⟨⟨indices u,h⟩,fun _ hi => hi⟩
    · rintro ⟨s,hs⟩
      have sub : indices u ⊆ s.val := fun i hi => Classical.byContradiction fun h => hs i h hi
      exact (ncard_le_ncard sub).trans s.property
  rw [he]
  exact closedSome fun s => closedAll fun i => closedImp fun _ =>
    deadClosed ((continuous_apply i).comp continuous_subtype_val)

lemma finite_graph (v : horizontal.Raw (pole r)) : (horizontal.graph _ v).Finite :=
  (finite_range v.2.val).subset fun _ h => h.2

lemma total_t1 (r : ℕ) : T1Space (TotalOne r) := by
  constructor
  intro y
  obtain ⟨v,rfl⟩ := (horizontal.pack_quot (pole r)).surjective y
  rw [(isQuotientMap_iff_isClosed.mp (horizontal.pack_quot (pole r))).2,isClosed_sigma_iff]
  intro m
  let G := horizontal.graph _ v
  have he : Sigma.mk m ⁻¹' (horizontal.pack (pole r) ⁻¹' {horizontal.pack _ v}) =
      {u : One r m | (∀ i, ¬ live (pole r) (u.val i) ∨ u.val i ∈ G) ∧
        ∀ x : G, ∃ i, u.val i = x.val} := by
    ext u
    constructor
    · intro h
      have eq : horizontal.graph (pole r) ⟨m,u⟩ = G := Quotient.exact h
      constructor
      · intro i
        exact or_iff_not_imp_left.mpr fun hi => eq ▸
          (show u.val i ∈ horizontal.graph (pole r) ⟨m,u⟩ from ⟨not_not.mp hi,i,rfl⟩)
      · intro x
        have hmem : x.val ∈ horizontal.graph (pole r) ⟨m,u⟩ := eq.symm ▸ x.property
        exact hmem.2
    · rintro ⟨h,k⟩
      apply Quotient.sound
      change horizontal.graph (pole r) ⟨m,u⟩ = G
      ext x
      exact ⟨fun ⟨hl,i,e⟩ => e ▸ (h i).resolve_left (not_not.mpr (e.symm ▸ hl)),
        fun hx => ⟨hx.1,k ⟨x,hx⟩⟩⟩
  rw [he]
  have hc (i : Fin m) : Continuous fun u : One r m => u.val i :=
    (continuous_apply i).comp continuous_subtype_val
  exact IsClosed.inter (closedAll fun i => (deadClosed (hc i)).union
    ((finite_graph v).isClosed.preimage (hc i)))
    (closedAll fun x => closedSome fun i => isClosed_eq (hc i) continuous_const)

lemma level_mono (r : ℕ) : Monotone (level r) :=
  fun _ _ h _ hx => le_trans hx h

/-- On the arity-m summand an escaping sequence can meet only its first m terms.
Thus each tail is closed in the quotient, contradicting compactness. -/
lemma compact_level (K : Set (TotalOne r)) (hk : IsCompact K) : ∃ n, K ⊆ level r n := by
  letI := total_t1 r
  let q := horizontal.pack (pole r)
  have hq : IsQuotientMap q := horizontal.pack_quot _
  have mono := level_mono r
  have stage (m : ℕ) (a : One r m) : q ⟨m,a⟩ ∈ level r m := by
    change (horizontal.graph (pole r) ⟨m,a⟩).ncard ≤ m
    rw [count]
    simpa using ncard_le_card (indices a)
  by_contra! bad
  choose x hx hbad using fun n => not_subset.mp (bad n)
  let T (i : ℕ) := x '' Ici i
  have closed (i : ℕ) : IsClosed (T i) := by
    rw [(isQuotientMap_iff_isClosed.mp hq).2,isClosed_sigma_iff]
    intro m
    have eq : Sigma.mk m ⁻¹' (q ⁻¹' T i) = (q ∘ Sigma.mk m) ⁻¹' (x '' Ico i m) := by
      ext a
      constructor
      · rintro ⟨j,hj,e⟩
        exact ⟨j,⟨hj,lt_of_not_ge fun h => hbad j (e.symm ▸ mono h (stage m a))⟩,e⟩
      · rintro ⟨j,hj,e⟩
        exact ⟨j,hj.1,e⟩
    rw [eq]
    exact ((finite_Ico i m).image x).isClosed.preimage
      (hq.continuous.comp continuous_sigmaMk)
  have dis : Disjoint K (⋂ i, T i) := by
    apply disjoint_left.mpr
    intro y _ hy
    obtain ⟨⟨m,a⟩,rfl⟩ := hq.surjective y
    obtain ⟨j,hj,e⟩ := mem_iInter.mp hy m
    exact hbad j (e.symm ▸ mono hj (stage m a))
  obtain ⟨i,hi⟩ := hk.elim_directed_family_closed T closed dis
    (fun i j => ⟨max i j,image_mono (Ici_subset_Ici.mpr (le_max_left _ _)),
      image_mono (Ici_subset_Ici.mpr (le_max_right _ _))⟩)
  exact disjoint_left.mp hi (hx i) ⟨i,mem_Ici.mpr le_rfl,rfl⟩

lemma zero (r : ℕ) : secondStage r 0 = {origin (r+1)} := by
  ext y
  change (survivors (r+1) y.val).ncard ≤ 0 ↔ y = origin (r+1)
  rw [← Subtype.val_inj]
  generalize y.val = z
  obtain ⟨v,rfl⟩ := (horizontal.pack_quot (pole (r+1))).surjective z
  change (horizontal.graph _ v).ncard ≤ 0 ↔
    horizontal.pack _ v = horizontal.pack _ (horizontal.nil _)
  rw [Nat.le_zero, ncard_eq_zero (finite_graph v), ← horizontal.graph_nil (pole (r+1))]
  exact ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩

end Filtration

open Filtration

theorem stages : GeometrySpec.stages := by
  intro r
  constructor
  · refine ⟨?_,?_,rfl,fun K _ => ⟨1,subset_univ K⟩⟩
    · intro i j h
      by_cases hj : j = 0
      · rw [show i = j by omega]
      · simp [firstStage,hj]
    · intro n
      unfold firstStage
      split
      · exact isClosed_singleton
      · exact isClosed_univ
  · refine ⟨fun i j h x hx => le_trans hx h, fun n =>
      (level_closed (r+1) n).preimage continuous_subtype_val,Filtration.zero r,?_⟩
    intro K hK
    -- Intervals is the strict fiber with the induced topology.
    obtain ⟨n,hn⟩ := compact_level (Subtype.val '' K) (hK.image continuous_subtype_val)
    exact ⟨n,fun x hx => hn (mem_image_of_mem Subtype.val hx)⟩

end IndexGeometry.TOP05.JamesApproximation.May
