import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRemainderCounts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHalfOpenCones
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finsupp.Multiset

noncomputable section
open Filter Topology Module A056.GLattice
namespace A056.Geometry.HalfOpen
variable {d : ℕ} {D : Set (Set (E d))} {b : Frame d} {u z : E d × ℝ}

private lemma grid_eq : (integerGrid : Set (E d)) =
    (lattice (LinearEquiv.refl ℝ (E d)) : Set (E d)) := by
  rw [lattice_eq_image]
  exact (Set.image_id _).symm

private lemma minus {w : E d × ℝ} (hz : integral z) (hw : integral w) : integral (z-w) := by
  obtain ⟨a,n,hn⟩ := hz
  obtain ⟨c,m,hm⟩ := hw
  rw [grid_eq] at a c
  refine ⟨?_,n-m,by simp [hn,hm]⟩
  rw [grid_eq]
  exact (lattice (LinearEquiv.refl ℝ (E d))).sub_mem a c

private lemma plus {w : E d × ℝ} (hz : integral z) (hw : integral w) : integral (z+w) := by
  obtain ⟨a,n,hn⟩ := hz
  obtain ⟨c,m,hm⟩ := hw
  rw [grid_eq] at a c
  refine ⟨?_,n+m,by simp [hn,hm]⟩
  rw [grid_eq]
  exact (lattice (LinearEquiv.refl ℝ (E d))).add_mem a c

private lemma altitude (hb : unitFrame b) (m : Fin (d+1) → ℕ) :
    (steps b m).2 = ((∑ i, m i : ℕ) : ℝ) := by
  simp [steps,Prod.snd_sum,fun i => (hb i).2]

private lemma whole (hb : unitFrame b) (m : Fin (d+1) → ℕ) : integral (steps b m) := by
  refine ⟨?_,(∑ i, m i : ℕ),by simp [altitude hb]⟩
  rw [grid_eq, steps, Prod.fst_sum]
  apply Submodule.sum_mem
  intro i _
  have h := (hb i).1
  rw [grid_eq] at h
  rw [Prod.smul_fst, Nat.cast_smul_eq_nsmul]
  simpa using (lattice (LinearEquiv.refl ℝ (E d))).smul_mem (m i : ℤ) h

private lemma coord (b : Frame d) (m : Fin (d+1) → ℕ) (i) :
    b.repr (steps b m) i = m i := by
  unfold steps
  rw [b.repr_sum_self]

private lemma splitCoord (x t : ℝ) (hx : 0 < x ∨ x = 0 ∧ 0 < t) :
    ∃! n : ℕ, if 0 < t then x - n ∈ Set.Ico (0 : ℝ) 1 else x - n ∈ Set.Ioc (0 : ℝ) 1 := by
  by_cases ht : 0 < t
  · simp only [ite_eq_left ht,Set.mem_Ico]
    have h : 0 ≤ x := by rcases hx with h|h <;> linarith
    refine ⟨⌊x⌋₊,⟨sub_nonneg.mpr (Nat.floor_le h),by linarith [Nat.lt_floor_add_one x]⟩,?_⟩
    intro n hn
    exact ((Nat.floor_eq_iff h).mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩).symm
  · simp only [ite_eq_right ht,Set.mem_Ioc]
    have hp := hx.resolve_right (fun h => ht h.2)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hp).ne'
    have h : x ≤ (n : ℝ)+1 := by simpa [hn] using Nat.le_ceil x
    have g : (n : ℝ) < x := Nat.lt_ceil.mp (by omega)
    refine ⟨n,⟨by linarith,by linarith⟩,?_⟩
    intro m hm
    have a : m < ⌈x⌉₊ := Nat.lt_ceil.mpr (by linarith [hm.1])
    have c : ⌈x⌉₊ ≤ m+1 := Nat.ceil_le.mpr (by push_cast; linarith [hm.2])
    omega

theorem decompose : decomposeType := by
  intro d b hb u z hz hp
  choose m hm using fun i => (splitCoord _ _ (hp i)).exists
  refine ⟨(m,z-steps b m),⟨⟨minus hz (whole hb m),?_⟩,by simp⟩,?_⟩
  · intro i
    simpa only [map_sub,Finsupp.sub_apply,coord] using hm i
  · rintro ⟨n,w⟩ ⟨hw,e⟩
    change z = steps b n + w at e
    have f : n = m := by
      funext i
      refine (splitCoord _ _ (hp i)).unique ?_ (hm i)
      rw [e,map_add,Finsupp.add_apply,coord,add_sub_cancel_left]
      exact hw.2 i
    subst n
    simp [e]

private lemma allOnes (b : Frame d) :
    ∑ i, b i = steps b (fun _ => 1) := by simp [steps]

private lemma swap (hb : unitFrame b) (hu : ∀ i, b.repr u i ≠ 0)
    (hz : box b u z) : box b (-u) (reflectBox b z) := by
  unfold reflectBox
  rw [allOnes]
  refine ⟨minus (whole hb _) hz.1,?_⟩
  intro i
  have a := hz.2 i
  rw [map_neg,Finsupp.neg_apply,map_sub,Finsupp.sub_apply,coord,Nat.cast_one]
  rcases (hu i).lt_or_gt with h|h
  · rw [ite_eq_left (neg_pos.mpr h)]
    rw [ite_eq_right (not_lt.mpr h.le)] at a
    exact ⟨by linarith [a.2],by linarith [a.1]⟩
  · rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le))]
    rw [ite_eq_left h] at a
    exact ⟨by linarith [a.2],by linarith [a.1]⟩

theorem reflection : reflectionType := by
  intro d b hb u hu z
  have e : reflectBox b (reflectBox b z) = z := sub_sub_cancel _ _
  refine ⟨⟨swap hb hu,fun h => ?_⟩,?_,e⟩
  · simpa only [neg_neg,e] using swap hb (u := -u) (by simpa using hu) h
  · simp [reflectBox,Prod.snd_sum,fun i => (hb i).2]

private lemma place (hz : box b u z) (m : Fin (d+1) → ℕ) :
    piece b u (steps b m + z) := by
  intro i
  rw [map_add,Finsupp.add_apply,coord]
  have a := hz.2 i
  have n : (0 : ℝ) ≤ m i := by positivity
  split at a
  · rename_i h
    exact (add_nonneg n a.1).eq_or_lt.elim (fun e => Or.inr ⟨e.symm,h⟩) Or.inl
  · exact Or.inl (add_pos_of_nonneg_of_pos n a.1)

private lemma bounds (hb : unitFrame b) (hu : 0 < u.2) (hz : box b u z) :
    ∃ h : Fin (d+1), z.2 = (h.val : ℝ) := by
  have ht (x : E d × ℝ) : ∑ i, b.repr x i = x.2 := by
    simpa [-Basis.sum_repr,Prod.snd_sum,fun i => (hb i).2] using congrArg Prod.snd (b.sum_repr x)
  obtain ⟨i,hi⟩ : ∃ i, 0 < b.repr u i := by
    by_contra! hh
    exact hu.not_ge ((ht u) ▸ Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i))
  have a (j) : 0 ≤ b.repr z j ∧ b.repr z j ≤ 1 := by
    have g := hz.2 j
    split at g
    · exact ⟨g.1,g.2.le⟩
    · exact ⟨g.1.le,g.2⟩
  have l : 0 ≤ z.2 := (ht z) ▸ Finset.sum_nonneg (s := Finset.univ) (fun j _ => (a j).1)
  have r : z.2 < (d : ℝ)+1 := by
    have g := hz.2 i
    rw [ite_eq_left hi] at g
    simpa [ht] using Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (a j).2)
      ⟨i,Finset.mem_univ i,g.2⟩
  obtain ⟨n,e⟩ := hz.1.2
  rw [e] at l r
  have l' : 0 ≤ n := by exact_mod_cast l
  have r' : n < (d : ℤ)+1 := by exact_mod_cast r
  exact ⟨⟨n.toNat,by omega⟩,by rw [e]; exact_mod_cast (Int.toNat_of_nonneg l').symm⟩

private def Ways (d k h : ℕ) := {m : Fin (d+1) → ℕ // (∑ i, m i) + h = k}

private lemma ways (d k h : ℕ) (lim : h ≤ k+d) : Finite (Ways d k h) ∧
    Nat.card (Ways d k h) = Nat.choose (k+d-h) d := by
  by_cases a : h ≤ k
  · let e : Sym (Fin (d+1)) (k-h) ≃ Ways d k h :=
      (Sym.equivNatSumOfFintype _ _).trans (Equiv.subtypeEquivRight (fun _ => by omega))
    refine ⟨Finite.of_injective _ e.symm.injective,?_⟩
    rw [← Nat.card_congr e,Sym.natCard_sym_eq_choose,Nat.card_eq_fintype_card,Fintype.card_fin,
      show d+1+(k-h)-1 = k+d-h by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  · haveI : IsEmpty (Ways d k h) := ⟨fun m => by have := m.property; omega⟩
    exact ⟨inferInstance,by rw [Nat.card_of_isEmpty,Nat.choose_eq_zero_of_lt (by omega)]⟩

variable {B : MaxCell D → Frame d} {C : Set (E d × ℝ)}

private lemma tally (hb : ∀ S, unitFrame (B S)) (hp : partition D B u C)
    (H : Fin (d+1) → ℕ) (hin : Function.Injective H)
    (coverH : ∀ S w, box (B S) u w → ∃ h, w.2 = (H h : ℝ))
    (hf : ∀ h, Finite (remainders B u (H h))) (k : ℕ) (lim : ∀ h, H h ≤ k+d) :
    ({x | (x,(k : ℝ)) ∈ C} ∩ integerGrid).ncard =
      ∑ h, Nat.card (remainders B u (H h)) * Nat.choose (k+d-H h) d := by
  let T := Σ h, remainders B u (H h) × Ways d k (H h)
  let X := {x | (x,(k : ℝ)) ∈ C} ∩ integerGrid
  let f : T → E d × ℝ := fun p => steps (B p.2.1.val.1) p.2.2.val + p.2.1.val.2
  have fe (p : T) : (f p).2 = (k : ℝ) := by
    dsimp [f]
    rw [altitude (hb _),p.2.1.property.2,← Nat.cast_add,p.2.2.property]
  have fp (p : T) : piece (B p.2.1.val.1) u (f p) := place p.2.1.property.1 _
  have fi (p : T) : integral (f p) := plus (whole (hb _) _) p.2.1.property.1.1
  let g : T → X := fun p => ⟨(f p).1,by
    refine ⟨?_,(fi p).1⟩
    change ((f p).1,(k : ℝ)) ∈ C
    rw [← fe p,Prod.mk.eta]
    exact (hp.1 _).1.mpr ⟨_,fp p⟩⟩
  have inj : Function.Injective g := by
    intro p q e
    have E : f p = f q := Prod.ext (congrArg Subtype.val e) ((fe p).trans (fe q).symm)
    have S := (hp.1 _).2 _ q.2.1.val.1 (fp p) (by rw [E]; exact fp q)
    have U := decompose _ (hb _) _ _ (fi p) (fp p)
    rcases p with ⟨h,⟨⟨s,w⟩,hw,ew⟩,⟨m,hm⟩⟩
    rcases q with ⟨j,⟨⟨t,v⟩,hv,ev⟩,⟨n,hn⟩⟩
    change s = t at S
    subst t
    have L : (m,w) = (n,v) := U.unique ⟨hw,rfl⟩ ⟨hv,E⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj L
    have hj : h = j := hin (Nat.cast_injective (R := ℝ) (ew.symm.trans ev))
    subst j
    rfl
  have sur : Function.Surjective g := by
    rintro ⟨x,hx,hg⟩
    obtain ⟨s,hs⟩ := (hp.1 (x,k)).1.mp hx
    obtain ⟨⟨m,w⟩,⟨hw,e⟩,_⟩ := decompose _ (hb s) _ _ ⟨hg,k,by simp⟩ hs
    obtain ⟨h,eh⟩ := coverH s w hw
    have hm : (∑ i, m i) + H h = k := by
      have l := congrArg Prod.snd e.symm
      change (steps (B s) m).2 + w.2 = (k : ℝ) at l
      rw [altitude (hb s),eh] at l
      exact_mod_cast l
    exact ⟨⟨h,⟨(s,w),hw,eh⟩,⟨m,hm⟩⟩,Subtype.ext (congrArg Prod.fst e.symm)⟩
  haveI fw (h) : Finite (Ways d k (H h)) := (ways d k _ (lim h)).1
  change Nat.card X = _
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)]
  unfold T
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun h _ => by rw [Nat.card_prod,(ways d k _ (lim h)).2]

private lemma finiteR {Q : Set (E d)} (hq : Bornology.IsBounded Q)
    (hp : partition D B u (cone Q)) (h : ℕ) : Finite (remainders B u h) := by
  let X := ((fun x => (h : ℝ) • x) '' Q) ∩ integerGrid
  have fx : X.Finite := by
    unfold X
    rw [grid_eq]
    apply lattice_finite_inter
    exact ((Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure,hq.closure⟩).image (show Continuous (fun x : E d => (h : ℝ) • x) by fun_prop)).isBounded.subset
        (Set.image_mono subset_closure)
  have pp (r : remainders B u h) : piece (B r.val.1) u r.val.2 := by
    simpa [steps] using place r.property.1 (fun _ => 0)
  let f : remainders B u h → X := fun r => ⟨r.val.2.1,by
    obtain ⟨_,x,hx,e⟩ := (hp.1 _).1.mpr ⟨_,pp r⟩
    exact ⟨⟨x,hx,(congrArg (fun t : ℝ => t • x) r.property.2.symm).trans e.symm⟩,r.property.1.1.1⟩⟩
  letI : Finite X := fx
  apply Finite.of_injective f
  intro p q e
  have a : p.val.2 = q.val.2 :=
    Prod.ext (congrArg Subtype.val e) (p.property.2.trans q.property.2.symm)
  exact Subtype.ext (Prod.ext ((hp.1 _).2 _ _ (pp p) (by rw [a]; exact pp q)) a)

private def mirror (hb : ∀ S, unitFrame (B S)) (hu : ∀ S i, (B S).repr u i ≠ 0)
    (h j : ℕ) (e : h+j = d+1) : remainders B u h ≃ remainders B (-u) j where
  toFun p := ⟨(p.val.1,reflectBox (B p.val.1) p.val.2),by
    have a := reflection _ (hb p.val.1) _ (hu _) p.val.2
    refine ⟨a.1.mp p.property.1,?_⟩
    dsimp
    rw [a.2.1,p.property.2]
    have t : (h : ℝ)+j = d+1 := by exact_mod_cast e
    linarith⟩
  invFun p := ⟨(p.val.1,reflectBox (B p.val.1) p.val.2),by
    have a := reflection _ (hb p.val.1) _ (hu _) p.val.2
    refine ⟨?_,?_⟩
    · apply (reflection _ (hb _) _ (hu _) _).1.mpr
      rw [a.2.2]
      exact p.property.1
    · dsimp
      rw [a.2.1,p.property.2]
      have t : (h : ℝ)+j = d+1 := by exact_mod_cast e
      linarith⟩
  left_inv p := Subtype.ext (Prod.ext rfl (sub_sub_cancel _ _))
  right_inv p := Subtype.ext (Prod.ext rfl (sub_sub_cancel _ _))

theorem counts : countsType := by
  intro d Q hq D B u hb hu hn hp hm
  have pos : 0 < u.2 := by
    obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((shift u (0,-1)).eventually (mem_interior_iff_mem_nhds.mp hu))).exists
    change 0 < t at ht
    have a : 0 ≤ (u + t • ((0,-1) : E d × ℝ)).2 := ht'.1
    simp at a
    linarith
  have bound (S) (z) (hz : box (B S) u z) := bounds (hb S) pos hz
  have fin := finiteR hq hp
  refine ⟨bound,fin,?_,?_⟩
  · intro k
    have e : {x | (x,(k : ℝ)) ∈ cone Q} = (fun x => (k : ℝ) • x) '' Q := by
      ext x
      simp [cone,eq_comm]
    rw [← e]
    exact tally hb hp Fin.val Fin.val_injective bound (fun h => fin _) k (fun h => by omega)
  · intro k hk
    let H (h : Fin (d+1)) := d+1-h.val
    have he (h : Fin (d+1)) : h.val + H h = d+1 := by unfold H; omega
    let e (h : Fin (d+1)) := mirror hb hn _ _ (he h)
    have hf (h) : Finite (remainders B (-u) (H h)) := by
      letI := fin h.val
      exact Finite.of_injective _ (e h).symm.injective
    have coverM (S) (w) (hw : box (B S) (-u) w) : ∃ h, w.2 = (H h : ℝ) := by
      have a := reflection _ (hb S) _ (hn S) w
      have hw' : box (B S) u (reflectBox (B S) w) := by
        apply (reflection _ (hb S) _ (hn S) _).1.mpr
        rwa [a.2.2]
      obtain ⟨h,eh⟩ := bound S _ hw'
      rw [a.2.1] at eh
      have t : (h.val : ℝ) + H h = d+1 := by exact_mod_cast he h
      exact ⟨h,by linarith⟩
    have hi : Function.Injective H := by
      intro i j hij
      exact Fin.ext (by have := he i; have := he j; omega)
    rw [← slice (Q := Q) (show 0 < (k : ℝ) by exact_mod_cast hk),
      tally hb hm H hi coverM hf k (fun h => by have := he h; omega)]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Nat.card_congr (e h),show k+d-H h = k+h.val-1 by have := he h; omega]

end A056.Geometry.HalfOpen
