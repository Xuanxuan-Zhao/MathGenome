import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.UniformStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RegularFibers

open Set FirstOrder Filter Topology
universe u v w
namespace JointFoundations.FND03
open Unary RF
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
  {A : Set M} {m : ℕ} {Y : Set (Power M (m+1))}
variable [TopologicalSpace M] [OrderTopology M]

lemma finiteFiberDef (o : OMinimal L M) (d : A.Definable L Y) :
    A.Definable L {x | (vertical Y x).Finite} := by
  obtain ⟨ne,dense,lo,hi,_⟩ := o.1
  have e (x : Power M m) : (vertical Y x).Finite ↔
      ¬ ∃ a b : M, a < b ∧ ∀ y, a < y → y < b → y ∈ vertical Y x := by
    constructor
    · rintro h ⟨a,b,ab,k⟩
      exact infI ab (h.subset fun y hy => k y hy.1 hy.2)
    intro h
    by_contra hn
    have dx : (univ : Set M).Definable₁ L (vertical Y x) :=
      (d.mono (subset_univ _)).preimage_map
        (snocDef (fixedDef (z := x)) (DefinableFun.proj (i := (0 : Fin 1)) L))
    obtain ⟨a,b,ab,k⟩ := large o dx hn
    exact h ⟨a,b,ab,fun _ l r => k ⟨l,r⟩⟩
  simp only [e]
  apply negF
  apply exF
  apply exF
  refine conjF (ltF o _ _) ?_
  apply allF
  refine impF (ltF o _ _) (impF (ltF o _ _) ?_)
  exact d.preimage_map (snocDef
    (g := fun v i => v (Sum.inl (Sum.inl (Sum.inl i)))) (fun _ => DefinableFun.proj L)
    (DefinableFun.proj (i := Sum.inr ()) L))


private lemma lowerCellBound (o : OMinimal L M) (d : A.Definable L Y)
    (fin : ∀ x, (vertical Y x).Finite)
    (lower : ∀ n < m, uniformFinitenessAt L (univ : Set M) n)
    {C : Set (Power M m)} {F : Set (Fin m)} (hc : Cell L A C F) (hf : F ≠ univ) :
    ∃ N : ℕ, ∀ x ∈ C, (vertical Y x).ncard ≤ N := by
  obtain ⟨k,i,hi,hr,_,_,_,_,g,_,inv⟩ := cellProjection o hc
  have hk : k < m := by
    simpa using Fintype.card_lt_of_injective_not_surjective i hi.injective
      (fun hs => hf (hr.symm.trans (range_eq_univ.mpr hs)))
  let T := {v : Power M (k+1) | ∃ x ∈ C, (∀ j, x (i j) = v j.castSucc) ∧
    v (Fin.last k) ∈ vertical Y x}
  have dt : A.Definable L T := by
    apply existsTuple (R := fun v (x : Power M m) => x ∈ C ∧
      (∀ j, x (i j) = v j.castSucc) ∧ v (Fin.last k) ∈ vertical Y x)
    refine conjF ((cellTopology o hc).1.preimage_comp Sum.inr)
      (conjF (everyF fun j => eqF _ _) ?_)
    exact d.preimage_map (snocDef (g := fun v => v ∘ Sum.inr)
      (fun _ => DefinableFun.proj L) (DefinableFun.proj (i := Sum.inl (Fin.last k)) L))
  obtain ⟨N,hN⟩ := lower k hk T (dt.mono (subset_univ _))
  refine ⟨N,fun x hx => ?_⟩
  have e : vertical T (x ∘ i) = vertical Y x := by
    ext y
    simp only [vertical,T,mem_ofPred_eq,Fin.snoc_castSucc,Fin.snoc_last]
    constructor
    · rintro ⟨z,hz,h,hy⟩
      have eq : z ∘ i = x ∘ i := funext h
      have zx : z = x := (inv.1 hz).symm.trans ((congrArg g eq).trans (inv.1 hx))
      exact zx ▸ hy
    exact fun hy => ⟨x,hx,fun _ => rfl,hy⟩
  have b : (vertical T (x ∘ i)).Finite → (vertical T (x ∘ i)).ncard ≤ N := hN _
  rw [e] at b
  exact b (fin x)

private lemma regularCellBound (o : OMinimal L M) (d : A.Definable L Y)
    (fin : ∀ x, (vertical Y x).Finite)
    {C : Set (Power M m)} {F : Set (Fin m)} (hc : Cell L A C F)
    (reg : ∀ x ∈ C, RegularFiber (vertical Y) x) :
    ∃ N : ℕ, ∀ x ∈ C, (vertical Y x).ncard ≤ N := by
  obtain ⟨dc,⟨a,ha⟩,_⟩ := cellTopology o hc
  let k := (vertical Y a).ncard
  let S := C ∩ sizeSet Y k
  have eq : S = C := by
    refine cellConnected o hc S inter_subset_left
      ((dc.inter (sizeDef o d fin k)).mono (subset_univ _)) ?_ ?_ ⟨a,ha,rfl⟩
    · intro x hx
      filter_upwards [self_mem_nhdsWithin,
        (localSize (reg x hx.1)).filter_mono nhdsWithin_le_nhds] with y hy h
      exact ⟨hy,h.trans hx.2⟩
    · intro x hx
      filter_upwards [self_mem_nhdsWithin,
        (localSize (reg x hx.1)).filter_mono nhdsWithin_le_nhds] with y hy h
      exact ⟨hy,fun hys => hx.2 ⟨hx.1,h.symm.trans hys.2⟩⟩
  refine ⟨k,fun x hx => ?_⟩
  have hs : x ∈ S := eq.symm ▸ hx
  exact le_of_eq hs.2

private lemma allFiniteBound (o : OMinimal L M) (d : A.Definable L Y)
    (fin : ∀ x, (vertical Y x).Finite)
    (ih : 2 ≤ m → decompositionAt L A m ∧
      ∀ n < m, uniformFinitenessAt L (univ : Set M) n) :
    ∃ N : ℕ, ∀ x, (vertical Y x).ncard ≤ N := by
  by_cases hm : 2 ≤ m
  · obtain ⟨hd,lower⟩ := ih hm
    let R := {x | RegularFiber (vertical Y) x}
    obtain ⟨P,hp,co,_⟩ := hd {R} ∅ (finite_singleton _) finite_empty
      (by rintro _ rfl; exact regularDefinable o d fin) (by simp)
    have part : PartitionByCells L A P := by
      cases m with
      | zero => exact hp
      | succ m => exact hp.1
    let size := fun x => (vertical Y x).ncard
    have bound : BddAbove (⋃ C ∈ P, size '' C) := by
      apply part.1.bddAbove_biUnion.mpr
      intro C hC
      obtain ⟨F,hc⟩ := part.2.2.2 C hC
      suffices ∃ N, ∀ x ∈ C, size x ≤ N by
        obtain ⟨N,hN⟩ := this
        exact ⟨N,by rintro _ ⟨x,hx,rfl⟩; exact hN x hx⟩
      by_cases hf : F = univ
      · obtain ⟨_,ne,_,op,_⟩ := cellTopology o hc
        obtain ⟨x,xc,xr⟩ := (regularDense o hm hd lower d fin).inter_open_nonempty C (op hf) ne
        apply regularCellBound o d fin hc
        change C ⊆ R
        obtain ⟨Q,hQ,e⟩ := co R (mem_singleton _)
        change x ∈ R at xr
        rw [e] at xr ⊢
        obtain ⟨B,hB,xb⟩ := mem_sUnion.mp xr
        rw [part.2.2.1.elim hC (hQ hB) (not_disjoint_iff.mpr ⟨x,xc,xb⟩)]
        exact subset_sUnion_of_mem hB
      exact lowerCellBound o d fin lower hc hf
    obtain ⟨N,hN⟩ := bound
    refine ⟨N,fun x => ?_⟩
    have hx : x ∈ ⋃₀ P := part.2.1.symm ▸ mem_univ _
    obtain ⟨C,hC,xc⟩ := mem_sUnion.mp hx
    exact hN (mem_iUnion₂.mpr ⟨C,hC,mem_image_of_mem size xc⟩)
  have h : m = 0 ∨ m = 1 := by omega
  rcases h with rfl | rfl
  · let a : Power M 0 := Fin.elim0
    exact ⟨(vertical Y a).ncard,fun x => by rw [Subsingleton.elim x a]⟩
  let T := {p : M × M | p.2 ∈ vertical Y (fun _ => p.1)}
  have dt : A.Definable₂ L T :=
    d.preimage_map (snocDef (g := fun v _ => v (0 : Fin 2))
      (fun _ => DefinableFun.proj L) (DefinableFun.proj (i := (1 : Fin 2)) L))
  obtain ⟨N,hN⟩ := planarBound o dt (fun t => fin (fun _ => t))
  refine ⟨N,fun x => ?_⟩
  have e : (fun _ : Fin 1 => x 0) = x := funext fun j => congrArg x (Subsingleton.elim _ j)
  simpa only [T,mem_ofPred_eq,e] using hN (x 0)

theorem uniformStep (o : OMinimal L M) {A : Set M} {m : ℕ}
    (ih : 2 ≤ m → decompositionAt L A m ∧
      ∀ n < m, uniformFinitenessAt L (univ : Set M) n) :
    uniformFinitenessAt L A m := by
  intro Y d
  let Z := Y ∩ baseTuple ⁻¹' {x | (vertical Y x).Finite}
  have dz : A.Definable L Z := d.inter ((finiteFiberDef o d).preimage_comp Fin.castSucc)
  have e (x : Power M m) :
      vertical Z x = {y | y ∈ vertical Y x ∧ (vertical Y x).Finite} := by
    have b (y : M) : baseTuple (Fin.snoc x y) = x := by funext i; simp [baseTuple]
    ext y
    simp only [vertical,Z,mem_ofPred_eq,mem_inter_iff,mem_preimage,b]
  have fin (x : Power M m) : (vertical Z x).Finite := by
    rw [e]
    by_cases h : (vertical Y x).Finite
    · exact h.subset fun _ hy => hy.1
    simp [h]
  obtain ⟨N,hN⟩ := allFiniteBound o dz fin ih
  refine ⟨N,fun x hx => ?_⟩
  change (vertical Y x).Finite at hx
  simpa only [e,hx,and_true,ofPred_mem_eq] using hN x

end JointFoundations.FND03
