import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SReorderUpper
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SReorderLower

/-! # Performing a chosen matched pair first (TOP02-6.10)

The upper factorization and the lower exchange meet at the same single
upper attachment. On its unchanged patch, free-face coordinates determine
both the belt intersections and the local projection used for transversality.
The lower exchange also controls the new seam collars on that patch.
-/

noncomputable section
namespace JointTopology.ReorderData
open HandleData SurgeryData Set
universe u
variable {d k q r : ℕ} {L M D L' M' D' : Closed.{u} d}
  {W Y Z W' Y' Z' : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z D}
  {F' : Face W' L'} {G' : Face Y' M'} {J' : Face Z' D'}

/-- Keep the sphere parameter, the crossing neighborhood and the same
local diffeomorphism to the first disk coordinates. -/
theorem crossingFreeTransport (H : HandleLayer F G k q) (i : Index H)
    {T U : Body.{u} (d+1)} {N D : Closed.{u} d} {J : Face T N} {K : Face U D}
    (H' : HandleLayer J K k q) (i' : Index H') {r : ℕ}
    {b : Framing M (k+1) r} {b' : Framing D (k+1) r}
    (h : Crossing H i b)
    (eq : ∀ t, ∀ z ∈ freeFace k q, H.outgoing.map (b.a t) = (H.marks.get i).2 z ↔
      H'.outgoing.map (b'.a t) = (H'.marks.get i').2 z) :
    Crossing H' i' b' := by
  obtain ⟨s,hs,V,hV,hsV,p,hp,he⟩ := h
  refine ⟨s,?_,V,hV,hsV,p,?_,he⟩
  · intro t
    rw [← hs t]
    constructor
    · rintro ⟨z,hz,hzt⟩
      exact ⟨z,hz,((eq _ z hz.2).mpr hzt.symm).symm⟩
    · rintro ⟨z,hz,hzt⟩
      exact ⟨z,hz,((eq _ z hz.2).mp hzt.symm).symm⟩
  · intro t
    exact ⟨(hp t).1,((eq _ _ (hp t).1).mp (hp t).2.symm).symm⟩

def MapsBlock (H : HandleLayer F G k q) (i : Index H)
    (H' : HandleLayer F' G' k q) (i' : Index H') (e : PatchMap M M') : Prop :=
  ∀ z ∈ freeFace k q, ∃ x : e.src,
    H.outgoing.map x.val = (H.marks.get i).2 z ∧
    H'.outgoing.map (e.map x) = (H'.marks.get i').2 z

theorem blockIff {H : HandleLayer F G k q} {i : Index H}
    {H' : HandleLayer F' G' k q} {i' : Index H'} {e : PatchMap M M'}
    (hb : MapsBlock H i H' i' e) {X : Type*} {b : X → M.X} {c : X → M'.X}
    (hc : Carries e b c) (t : X) (z : Handle k q) (hz : z ∈ freeFace k q) :
    H.outgoing.map (b t) = (H.marks.get i).2 z ↔
    H'.outgoing.map (c t) = (H'.marks.get i').2 z := by
  obtain ⟨x,hx,hx'⟩ := hb z hz
  obtain ⟨h,ht⟩ := hc t
  rw [← hx,← hx',← ht,(Lower.faceInj _).eq_iff,(Lower.faceInj _).eq_iff,e.smooth.1.injective.eq_iff]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- The two residual batches are labelled by the same unchosen indices.
Check disjointness on the full attaching regions, pulling back the new
collars only where those regions lie. -/
def transportMatching
    {H : HandleLayer F G k q} {K : HandleLayer G J (k+1) r}
    (m : Matching H K) (i : Index H)
    {H' : HandleLayer F' G' k q} {K' : HandleLayer G' J' (k+1) r}
    (α : {j : Index H // j ≠ i} ≃ Index H')
    (β : {j : Index H // j ≠ i} ≃ Index K') (e : PatchMap M M')
    (blocks : ∀ j, MapsBlock H j.val H' (α j) e)
    (feet : ∀ j, Carries e (K.marks.get (m.partner j.val)).1.a
      (K'.marks.get (β j)).1.a)
    (zones : ∀ j (x : e.src), e.map x ∈ collarSet H' (α j) →
      x.val ∈ faceSet H j.val ∪ collarSet H j.val) :
    Matching H' K' where
  partner := α.symm.trans β
  cross j := by
    obtain ⟨l,rfl⟩ := α.surjective j
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact crossingFreeTransport H l.val H' (α l) (m.cross l.val)
      (blockIff (blocks l) (feet l))
  apart j j' h := by
    obtain ⟨l,rfl⟩ := α.surjective j
    obtain ⟨l',rfl⟩ := α.surjective j'
    have ne : l'.val ≠ l.val := fun he => h (congrArg α (Subtype.ext he))
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ hy
    apply Set.disjoint_left.mp (m.apart l.val l'.val ne) (mem_range_self t)
    rcases hy with ⟨z,hz,he⟩ | hy
    · exact .inl ⟨z,hz,((blockIff (blocks l') (feet l) t z hz).mpr he.symm).symm⟩
    · obtain ⟨hx,eq⟩ := feet l t
      exact zones l' ⟨_,hx⟩ (eq.symm ▸ hy)

end JointTopology.ReorderData

namespace JointTopology.Surgery
open HandleData SurgeryData ReorderData Set
universe u

/-- On the common open patch even the rims of the omitted feet are absent. -/
theorem common : commonType.{u} := by
  intro d k A B C hk hd P m i
  exact Lower.commonRegion P.lower i _ (m.apart i)

/-- Isolate the chosen upper handle and commute the matched pair past
the remaining lowers. The residual upper layer then starts on exactly
the outgoing face produced by the residual lower layer. -/
theorem reorder : reorderType.{u} := by
  intro d k A B C hk hd P m i
  obtain ⟨N,D,L,S,e,base,away,src,coord,F,K,β,f,baseUpper,feet,df,δ₂,h₂,rel₂⟩ :=
    reorderUpper hk hd P m i
  obtain ⟨E,Q,first,start,single,chosen,only,foot,v,inside,retained,block,upper,
      H,α,w,oldCoords,lowerFeet,baseLower,blocks,zones,δ₁,h₁,rel₁⟩ :=
    reorderLower hk hd P m i N D L S base away e src coord
  let rest := transportMatching (H' := H) (K' := K) m i α β e blocks feet zones
  refine ⟨{
    endPair := E
    pairBody := Q
    first := first
    sameStart := start
    single := single
    chosen := chosen
    only := only
    sameFoot := foot
    common := v
    inside := inside
    retained := retained
    block := block
    upper := upper
    middle := N
    intermediate := D
    finalBody := F
    lowerRest := H
    upperRest := K
    rest := rest
    labels := α
    oldPatch := w
    oldCoords := oldCoords
    lowerFeet := lowerFeet
    newPatch := e
    upperFeet := ?_
    remainingBlocks := blocks
    baseLower := baseLower
    baseUpper := baseUpper
    compare := f
    diffeo := df
    relative := ?_
  }⟩
  · intro j
    have partner : rest.partner (α j) = β j := congrArg β (α.symm_apply_apply j)
    rw [partner]
    exact feet j
  · -- Use a height that also lies in the collar of the shared cut.
    refine ⟨min δ₁ (min δ₂ L.left.width),lt_min h₁ (lt_min h₂ L.left.pos),?_⟩
    intro a s t ht small
    obtain ⟨hs₁,hs⟩ := lt_min_iff.mp small
    obtain ⟨hs₂,hw⟩ := lt_min_iff.mp hs
    let r : Ico (0 : ℝ) L.left.width := ⟨s.val,s.property.1,hw⟩
    rw [rel₁ a s r rfl hs₁]
    exact rel₂ a r t ht hs₂

end JointTopology.Surgery
