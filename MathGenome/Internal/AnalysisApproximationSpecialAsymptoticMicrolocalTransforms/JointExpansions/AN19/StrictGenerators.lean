import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.StrictGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Sheaves

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19
open OperatorSpec FiltrationSpec StrictSpec
namespace StrictProof
variable {X : TopCat.{u}} {A : ComplexAtlas X} {O : HolomorphicRingSheaf A}
variable {M : Modules (operatorSheaf O)} {U V W B : Opens X} {r : ℕ}
variable {d : Fin r → ℤ} {s : Fin r → Sections M U} {k l : ℤ}

lemma rr (h : V ≤ U) (i : W ≤ V) (m : Sections M U) :
    restrict M i (restrict M h m) = restrict M (i.trans h) m :=
  (M.val.map_comp_apply (homOfLE h).op (homOfLE i).op m).symm

lemma rid (m : Sections M U) : restrict M le_rfl m = m :=
  ConcreteCategory.congr_hom (M.val.presheaf.map_id (Opposite.op U)) m

lemma rz (i : V ≤ U) : restrict M i 0 = 0 :=
  map_zero (M.val.restrictₛₗ (homOfLE i).op)

lemma rs (i : V ≤ U) (m n : Sections M U) :
    restrict M i (m-n) = restrict M i m - restrict M i n :=
  map_sub (M.val.restrictₛₗ (homOfLE i).op) m n

variable {a b : Fin r → Scalars (operatorSheaf O) V}
lemma down (i : W ≤ V) (ha : a ∈ shiftedOrder O d V k) :
    restrictTuple (operatorSheaf O) i a ∈ shiftedOrder O d W k :=
  fun j x => ha j (homOfLE i x)

lemma up (h : k ≤ l) (ha : a ∈ shiftedOrder O d V k) :
    a ∈ shiftedOrder O d V l :=
  fun j x => below_mono (show (k-d j+1).toNat ≤ (l-d j+1).toNat by omega) (ha j x)

lemma diff (ha : a ∈ shiftedOrder O d V k) (hb : b ∈ shiftedOrder O d V k) :
    a-b ∈ shiftedOrder O d V k :=
  fun j => (filtration O V _).sub_mem (ha j) (hb j)

lemma bound (a : Fin r → Scalars (operatorSheaf O) V) (d : Fin r → ℤ) (x : V) :
    ∃ (W : Opens X) (i : W ≤ V), x.val ∈ W ∧ ∃ k,
      restrictTuple (operatorSheaf O) i a ∈ shiftedOrder O d W k := by
  have H (j : Fin r) : ∃ W : Opens X, x.val ∈ W ∧ ∃ n : ℕ,
      ∀ y : V, y.val ∈ W → (a j).val y ∈ below n := by
    obtain ⟨W,h,i,_,n,g⟩ := (a j).property x
    exact ⟨W,h,n,fun y hy => g ⟨y.val,hy⟩⟩
  choose W hw n hn using H
  obtain ⟨k,hk⟩ := (Set.finite_range (fun j => (n j : ℤ) + d j)).bddAbove
  refine ⟨V ⊓ ⨅ j, W j, inf_le_left, ⟨x.property,?_⟩,k,fun j y => ?_⟩
  · change x.val ∈ (↑(iInf W) : Set X)
    rw [Opens.coe_iInf,Set.mem_iInter]
    exact hw
  · have t : (n j : ℤ) + d j ≤ k := hk (Set.mem_range_self j)
    exact below_mono (show n j ≤ (k-d j+1).toNat by omega)
      (hn j ⟨y.val,y.property.1⟩ ((iInf_le W j : (⨅ j, W j) ≤ W j) y.property.2))

lemma zeroGen (h : V ≤ U) : 0 ∈ generatedPieces O d s V k := by
  intro x
  exact ⟨V,le_rfl,h,x.property,0,fun _ => (filtration _ _ _).zero_mem,
    (map_zero _).trans (rz (M := M) le_rfl).symm⟩

lemma low (b : ℤ) (hb : ∀ j, b ≤ d j) (hk : k < b)
    (m : Sections M V) (hm : m ∈ generatedPieces O d s V k) : m = 0 := by
  have H (x : V) : ∃ (W : Opens X) (i : W ≤ V), x.val ∈ W ∧ restrict M i m = restrict M i 0 := by
    obtain ⟨W,i,j,h,a,ha,e⟩ := hm x
    have z : a = 0 := by
      funext t
      have g := ha t
      rw [filtration_negative O _ (sub_neg.mpr (hk.trans_le (hb t)))] at g
      exact g
    exact ⟨W,i,h,by rw [← e,z,map_zero,rz]⟩
  choose W i hw he using H
  apply TopCat.Sheaf.eq_of_locally_eq' (underlying M) W V (fun x => homOfLE (i x))
  · intro y hy
    exact (le_iSup W ⟨y,hy⟩ : W ⟨y,hy⟩ ≤ iSup W) (hw ⟨y,hy⟩)
  · exact he

lemma generatedFiltered (d : Fin r → ℤ) (hs : generates M s) :
    filteredOn O (generatedPieces O d s) U := by
  refine ⟨fun V h k => ⟨zeroGen h,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro m hm n hn x
    obtain ⟨W,i,j,hx,a,ha,e⟩ := hm x
    obtain ⟨T,p,q,hy,b,hb,f⟩ := hn x
    let u : W ⊓ T ≤ W := inf_le_left
    let v : W ⊓ T ≤ T := inf_le_right
    refine ⟨_,u.trans i,u.trans j,⟨hx,hy⟩,_,diff (down u ha) (down v hb),?_⟩
    rw [map_sub,← familyMap_restrict M s j u,← familyMap_restrict M s q v,e,f,rr,rr,rs]
  · intro W i m hm x
    obtain ⟨T,p,q,hy,b,hb,f⟩ := hm (homOfLE i x)
    let v : W ⊓ T ≤ T := inf_le_right
    refine ⟨_,inf_le_left,v.trans q,⟨x.property,hy⟩,_,down v hb,?_⟩
    rw [← familyMap_restrict M s q v,f,rr,rr]
  · intro m hm x
    obtain ⟨W,i,hx,g⟩ := hm x
    obtain ⟨T,p,q,hy,b,hb,f⟩ := g ⟨x.val,hx⟩
    exact ⟨T,p.trans i,q,hy,b,hb,f.trans (rr i p m)⟩
  · intro l hl m hm x
    obtain ⟨W,i,j,hx,a,ha,e⟩ := hm x
    exact ⟨W,i,j,hx,a,up hl ha,e⟩
  · intro m hm l P hp x
    obtain ⟨W,i,j,hx,a,ha,e⟩ := hm x
    let Q : Scalars (operatorSheaf O) W := (operatorSheaf O).obj.map (homOfLE i).op P
    have hq : Q ∈ filtration O W l := fun y => hp (homOfLE i y)
    refine ⟨W,i,j,hx,Q • a,fun t => ?_,?_⟩
    · rw [show k+l-d t = l+(k-d t) by omega]
      exact filtration_mul O hq (ha t)
    · rw [map_smul,e]
      exact (M.val.map_smul (homOfLE i).op P m).symm
  · intro V h m x
    obtain ⟨W,i,hx,a,e⟩ := hs V h m x.val x.property
    obtain ⟨T,p,hy,k,g⟩ := bound a d ⟨x.val,hx⟩
    refine ⟨k,T,p.trans i,hy,fun y => ⟨T,le_rfl,p.trans (i.trans h),y.property,_,g,?_⟩⟩
    rw [← familyMap_restrict M s (i.trans h) p,e,rr,rid]
  · intro x
    obtain ⟨b,hb⟩ := (Set.finite_range d).bddBelow
    exact ⟨U,x.property,le_rfl,b,fun _ _ _ hk => low b (fun j => hb (Set.mem_range_self j)) hk⟩

lemma top (d : Fin r → ℤ) (s : Fin r → Sections M U) :
    generatesGraded O (generatedPieces O d s) d s := by
  classical
  constructor
  · intro j x
    refine ⟨U,le_rfl,le_rfl,x.property,Pi.single j 1,fun t => ?_,?_⟩
    · by_cases h : t = j
      · subst t
        rw [Pi.single_eq_same,sub_self]
        intro y a
        change (1 : Action O y.val) * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * 1 = 0
        rw [one_mul,mul_one,sub_self]
      · rw [Pi.single_eq_of_ne h]
        exact (filtration _ _ _).zero_mem
    · change ∑ t, (Pi.single j 1 : Fin r → Scalars (operatorSheaf O) U) t • restrict M le_rfl (s t) = _
      simp [Pi.single_apply,ite_smul]
  · intro V h k m hm x
    obtain ⟨W,i,j,hx,a,ha,e⟩ := hm x
    refine ⟨W,i,hx,a,ha,?_⟩
    rw [e,sub_self]
    exact zeroGen j

variable {F : Pieces O M}

lemma image (hf : filteredOn O F B) (hu : U ≤ B) (g : generatesGraded O F d s)
    (h : V ≤ U) (ha : a ∈ shiftedOrder O d V k) :
    familyMap M s h a ∈ F V k := by
  let H := hf.1 V (h.trans hu) k
  let G : AddSubgroup (Sections M V) :=
    { carrier := F V k
      zero_mem' := H.1
      neg_mem' := fun x => by simpa using H.2.1 _ H.1 _ x
      add_mem' := fun x y => by simpa using H.2.1 _ x _ (H.2.1 _ H.1 _ y) }
  change ∑ j, a j • restrict M h (s j) ∈ G
  apply G.sum_mem
  intro j _
  have t := (hf.1 U hu (d j)).2.2.1 V h _ (g.1 j)
  have y := (hf.1 V (h.trans hu) (d j)).2.2.2.2.2 _ t _ _ (ha j)
  rw [show d j + (k-d j) = k by omega] at y
  exact y

lemma descend (hf : filteredOn O F B) (hu : U ≤ B) (g : generatesGraded O F d s)
    (h : V ≤ U) (m : Sections M V) (hm : m ∈ F V k) :
    m ∈ generatedPieces O d s V k := by
  intro x
  obtain ⟨T,hx,ht,b,hb⟩ := hf.2.2 ⟨x.val,h.trans hu x.property⟩
  have aux (n : ℕ) (W : Opens X) (i : W ≤ U) (j : W ≤ T) (l : ℤ)
      (hl : l < b + n) (z : Sections M W) (hz : z ∈ F W l) :
      z ∈ generatedPieces O d s W l := by
    induction n generalizing W l with
    | zero =>
      rw [hb W j l (by omega) z hz]
      exact zeroGen i
    | succ n ih =>
      intro y
      obtain ⟨D,p,hy,c,hc,e⟩ := g.2 W i l z hz y
      obtain ⟨E,q,u,he,t,ht',f⟩ :=
        ih D (p.trans i) (p.trans j) (l-1) (by omega) _ e ⟨y.val,hy⟩
      refine ⟨E,q.trans p,u,he,t + restrictTuple (operatorSheaf O) q c,
        fun w => (filtration O E _).add_mem (up (show l-1 ≤ l by omega) ht' w) (down q hc w),?_⟩
      rw [map_add,f,rs,rr,familyMap_restrict,sub_add_cancel]
  let p : V ⊓ T ≤ V := inf_le_left
  obtain ⟨E,q,u,he,t,ht',f⟩ := aux (k-b+1).toNat _ (p.trans h) inf_le_right k
    (by omega) _ ((hf.1 V (h.trans hu) k).2.2.1 _ p m hm) ⟨x.val,⟨x.property,hx⟩⟩
  exact ⟨E,q.trans p,u,he,t,ht',f.trans (rr p q m)⟩

lemma strictOfGraded (hf : filteredOn O F B) (hu : U ≤ B) (g : generatesGraded O F d s) :
    strict O M F d s := by
  constructor
  · intro V h m x hx
    obtain ⟨k,W,i,hy,e⟩ := hf.2.1 V (h.trans hu) m ⟨x,hx⟩
    obtain ⟨T,p,q,ht,a,_,f⟩ := descend hf hu g (i.trans h) _ e ⟨x,hy⟩
    exact ⟨T,p.trans i,ht,a,f.trans (rr i p m)⟩
  intro V h k
  apply Set.Subset.antisymm (fun _ hm => descend hf hu g h _ hm)
  intro m hm
  apply (hf.1 V (h.trans hu) k).2.2.2.1 m
  intro x
  obtain ⟨W,i,j,hx,a,ha,e⟩ := hm x
  exact ⟨W,i,hx,e ▸ image hf hu g j ha⟩

lemma kernelOfStrict (st : strict O M F d s) : gradedKernel O M F d s := by
  intro V h k a ha
  refine ⟨fun e => ⟨fun t => ⟨e,t⟩,fun t => t.2⟩,?_⟩
  rw [st.2 V h]
  constructor
  · intro e x
    obtain ⟨W,i,j,hx,c,hc,f⟩ := e x
    rw [familyMap_restrict] at f
    refine ⟨W,i,hx,restrictTuple (operatorSheaf O) i a - c,?_,
      diff (down i ha) (up (by omega) hc),?_⟩
    · change familyMap M s j _ = 0
      rw [map_sub,f,sub_self]
    · rw [sub_sub_cancel]
      exact hc
  · intro e x
    obtain ⟨W,i,hx,b,hb,_,t⟩ := e x
    change familyMap M s (i.trans h) b = 0 at hb
    refine ⟨W,i,i.trans h,hx,_,t,?_⟩
    rw [map_sub,hb,sub_zero,familyMap_restrict]

end StrictProof
open StrictProof

theorem generatedGood : generatedGoodType.{u} := by
  intro X A O M U r d s hs
  exact ⟨⟨generatedFiltered d hs,fun x => ⟨U,x.property,le_rfl,r,d,s,top d s⟩⟩,top d s⟩

theorem strictLifts : strictLiftsType.{u} := by
  intro X A O M F B hf x
  obtain ⟨U,hx,h,r,d,s,g⟩ := hf.2 x
  have st := strictOfGraded hf.1 h g
  exact ⟨U,hx,h,r,d,s,g,st,kernelOfStrict st⟩

end JointExpansions.AN19
