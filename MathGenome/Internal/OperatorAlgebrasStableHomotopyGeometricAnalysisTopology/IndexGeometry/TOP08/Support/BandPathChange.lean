import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandPathChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandPinch
import Mathlib.Topology.Subpath

noncomputable section
namespace IndexGeometry.TOP08.BandPathChange
open JointTopology.HandleData Geometry Surgery Set NormedSpace BandPinchSpec BandPinch BandRoundingSpec
open scoped InnerProductSpace unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Space} {q r : ℕ} {P : Set (Datum M q r)} {a b c : M}

theorem transitive : BandPathChangeSpec.transitive := by
  intro M q r P a b p d e h k
  induction k with
  | start => exact h
  | deform _ w ih => exact ih.deform w
  | prefixLoop _ W hw z leg α ih => exact ih.prefixLoop W hw z leg α

lemma suffix {p d : Path a b} (h : Adjust P a b p d) (w : Path b c) :
    Adjust P a c (p.trans w) (d.trans w) := by
  induction h with
  | start => exact .start
  | deform _ e ih => exact ih.deform (e.hcomp (.refl _))
  | prefixLoop _ W hw z leg α ih =>
    exact (ih.prefixLoop W hw z leg α).deform (.symm (.trans_assoc _ _ _))

lemma cancel (p : Path a b) (d : Path b c) :
    (p.symm.trans (p.trans d)).Homotopic d :=
  (Path.Homotopic.trans_assoc _ _ _).symm.trans (((Path.Homotopic.symm_trans p).hcomp (.refl d)).trans
    (.refl_trans d))

lemma prepend (w : Path a b) {p d : Path b c} (h : Adjust P b c p d) :
    Adjust P a c (w.trans p) (w.trans d) := by
  induction h with
  | start => exact .start
  | deform _ e ih => exact ih.deform ((Path.Homotopic.refl _).hcomp e)
  | @prefixLoop d _ W hw z leg α ih =>
    apply (ih.prefixLoop W hw z (w.trans leg) α).deform
    rw [Path.trans_symm]
    apply Path.Homotopic.Quotient.eq.mp
    have he := Path.Homotopic.Quotient.eq.mpr (cancel w d)
    simp only [Path.Homotopic.Quotient.mk_trans] at he
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc,he]

lemma transport {a' b' : M} {p d : Path a b} {p' d' : Path a' b'}
    (h : Adjust P a b p d) (hp : ∀ t, p t = p' t) (hd : ∀ t, d t = d' t) :
    Adjust P a' b' p' d' := by
  have ea : a = a' := by simpa using hp 0
  have eb : b = b' := by simpa using hp 1
  subst a' b'
  rwa [← Path.ext (funext hp),← Path.ext (funext hd)]

lemma excursion {T : Datum M q r} (ht : T ∈ P) (v : S q)
    (p d : Path a b) (hp : ∀ t, p t = core T v)
    (hd : ∀ t, ∃ y, d t = core T y) : Adjust P a b p d := by
  obtain ⟨g,hg⟩ := liftMap T d d.continuous hd
  have e : a = core T v := p.source.symm.trans (hp 0)
  have e' : b = core T v := p.target.symm.trans (hp 1)
  let α : Path v v := ⟨g,(coreEmb T).injective ((hg 0).trans (d.source.trans e)),
    (coreEmb T).injective ((hg 1).trans (d.target.trans e'))⟩
  have h : Adjust P _ _ (Path.refl (core T v)) (along T α) := by
    apply (Adjust.start.prefixLoop T ht v (Path.refl _) α).deform
    exact (Path.Homotopic.trans_refl _).trans ((Path.Homotopic.refl_trans _).trans
      (.trans_refl _))
  exact transport h (fun t => (hp t).symm) hg

/-- Retain the last exterior subdivision point while consecutive pieces stay inside. -/
lemma divide (s : I → ℝ) (hs : Continuous s) (h0 : 2 < s 0) (h1 : 2 < s 1)
    (D : I → I → Prop) (start : D 0 0)
    (join : ∀ i j k, D i j → D j k → D i k)
    (outer : ∀ i j, i ≤ j → (∀ x ∈ Icc i j, 1 < s x) → D i j)
    (inner : ∀ i j, i ≤ j → 1 < s i → 1 < s j →
      (∀ x ∈ Icc i j, s x < 3/2) → D i j) : D 0 1 := by
  let U : Bool → Set I := fun b => if b then {x | 1 < s x} else {x | s x < 3/2}
  obtain ⟨t,ht,hm,⟨n,hn⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) (by
      intro b; cases b
      · exact isOpen_lt hs continuous_const
      · exact isOpen_lt continuous_const hs)
    (by
      intro x _
      apply mem_iUnion.mpr
      by_cases h : 1 < s x
      · exact ⟨true,h⟩
      · exact ⟨false,show s x < 3/2 by linarith⟩)
  have aux (m : ℕ) : ∃ i ≤ t m, D 0 i ∧ 1 < s i ∧
      (i = t m ∨ ∀ x ∈ Icc i (t m), s x < 3/2) := by
    induction m with
    | zero => rw [ht]; exact ⟨0,le_rfl,start,by linarith,.inl rfl⟩
    | succ m ih =>
      obtain ⟨i,hi,di,si,ei⟩ := ih
      have le := hm (Nat.le_succ m)
      obtain ⟨b,hb⟩ := hc m
      cases b with
      | false =>
        change Icc (t m) (t (m+1)) ⊆ {x | s x < 3/2} at hb
        refine ⟨i,hi.trans le,di,si,.inr ?_⟩
        intro x hx
        rcases le_or_gt (t m) x with h|h
        · exact hb ⟨h,hx.2⟩
        rcases ei with e|e
        · exact (h.not_ge (e ▸ hx.1 : t m ≤ x)).elim
        exact e x ⟨hx.1,h.le⟩
      | true =>
        have ho : ∀ x ∈ Icc (t m) (t (m+1)), 1 < s x := fun _ hx => hb hx
        refine ⟨_,le_rfl,join _ (t m) _ ?_ (outer _ _ le ho),
          ho _ (right_mem_Icc.mpr le),.inl rfl⟩
        rcases ei with e|e
        · exact e ▸ di
        exact join _ i _ di (inner _ _ hi si (ho _ (left_mem_Icc.mpr le)) e)
  obtain ⟨i,hi,di,si,ei⟩ := aux n
  rw [hn n le_rfl] at hi ei
  rcases ei with e|e
  · exact e ▸ di
  exact join _ i _ di (inner _ _ hi si (by linarith) e)


lemma compare {T : Datum M q r} (ht : T ∈ P) (v : S q)
    (p d : Path a b) (s : I → ℝ) (hs : Continuous s) (h0 : 2 < s 0) (h1 : 2 < s 1)
    (ho : ∀ t, 1 < s t → p t = d t)
    (hi : ∀ t, s t < 3/2 → p t = core T v ∧ ∃ y, d t = core T y) :
    Adjust P a b p d := by
  let D := fun i j : I => ∃ (e : p i = d i) (e' : p j = d j),
    Adjust P _ _ (p.subpath i j) ((d.subpath i j).cast e e')
  suffices h : D 0 1 by
    obtain ⟨e,e',h⟩ := h
    rw [Path.subpath_zero_one,Path.subpath_zero_one] at h
    exact transport h (fun _ => rfl) (fun _ => rfl)
  apply divide s hs h0 h1 D
  · have e := ho 0 (by linarith)
    refine ⟨e,e,?_⟩
    rw [Path.subpath_self,Path.subpath_self]
    exact transport (Adjust.start (previous := P) (γ := Path.refl (p 0)))
      (fun _ => rfl) (fun _ => e)
  · rintro i j k ⟨ei,ej,h⟩ ⟨_,ek,g⟩
    refine ⟨ei,ek,?_⟩
    have hh := transitive (suffix h (p.subpath j k)) (prepend _ g)
    exact (transitive (Adjust.start.deform (Path.Homotopic.subpath_trans_subpath p i j k).symm)
      hh).deform ((Path.Homotopic.subpath_trans_subpath d i j k).pathCast ei ek)
  · intro i j le h
    refine ⟨ho _ (h _ (left_mem_Icc.mpr le)),ho _ (h _ (right_mem_Icc.mpr le)),?_⟩
    apply transport (Adjust.start (previous := P) (γ := p.subpath i j)) (fun _ => rfl)
    intro t
    exact ho _ (h _ (by rw [← uIcc_of_le le,← Path.range_subpathAux]; exact mem_range_self t))
  · intro i j le si sj h
    refine ⟨ho _ si,ho _ sj,excursion ht v _ _ ?_ ?_⟩
    · intro t
      exact (hi (Icc.convexComb i j t) (h _ (by
        rw [← uIcc_of_le le,← Path.range_subpathAux]; exact mem_range_self t))).1
    · intro t
      exact (hi (Icc.convexComb i j t) (h _ (by
        rw [← uIcc_of_le le,← Path.range_subpathAux]; exact mem_range_self t))).2


variable {C T : Datum M q r} {u v : S q} {R : Orth q}
  {L : Path (core C u) (core T v)} {h : ℝ} {f : C(S q,M)}

lemma far (hh : 0 < h) {x : S q} (hx : x ∉ N u h) : 2 < radius u h x := by
  by_contra! he
  obtain ⟨p,hp,e,hn⟩ := radiusChart hh x he
  exact hx ⟨p,hp,by nlinarith,e⟩

/-- Stretch the neck to give a constant annulus. In the other family the bubble
is absent and the whole neck grows from the original pole. -/
lemma families (F : Model C T u v R L h f) (hh : 0 < h) :
    let s := radius u h
    ∃ G K : C(I × S q,M),
      (∀ x, K (0,x) = f x) ∧
      (∀ x, ∀ t, 2 < s x → G (t,x) = f x ∧ K (t,x) = f x) ∧
      (∀ x, 1 < s x → G (1,x) = K (1,x)) ∧
      (∀ x, s x < 3/2 → G (1,x) = core T v ∧ ∃ y, K (1,x) = core T y) ∧
      (∀ x, ∃ y : S q, G (0,x) = core C y ∧ y.val ≠ -x.val) := by
  intro s
  have cs : Continuous s := radiusCont u hh
  have edge (x) (e : s x = 2) : f x = core C u := by
    rw [neckValue F hh x (show 1 ≤ s x by linarith) e.le,
      show radius u h x = 2 from e,sub_self,Path.extend_zero]
  have mid (x) (e : s x = 1) : f x = core T v := by
    rw [neckValue F hh x e.ge (show s x ≤ 2 by linarith),
      show radius u h x = 1 from e,show (2:ℝ)-1=1 by norm_num,Path.extend_one]
  let W := fun (k : I → ℝ) (z : I × S q) =>
    if s z.2 ≤ 2 then L.extend (k z.1 * (2-s z.2)) else f z.2
  have cw (k : I → ℝ) (ck : Continuous k) : Continuous (W k) := by
    apply continuous_if_le (cs.comp continuous_snd) continuous_const
      (L.continuous_extend.comp (show Continuous (fun z : I × S q => k z.1 * (2-s z.2))
        by fun_prop)).continuousOn (f.continuous.comp continuous_snd).continuousOn
    intro z hz
    change s z.2 = 2 at hz
    simp only [Function.comp_apply]
    rw [hz,sub_self,mul_zero,Path.extend_zero,edge _ hz]
  let G := W (fun t => 2*t.val)
  let J := W (fun t => 1+t.val)
  let K := fun z : I × S q => if s z.2 ≤ 1 then f z.2 else J z
  have ck : Continuous K := by
    apply continuous_if_le (cs.comp continuous_snd) continuous_const
      (f.continuous.comp continuous_snd).continuousOn (cw (fun t => 1+t.val) (by fun_prop) : Continuous J).continuousOn
    intro z hz
    change f z.2 = J z
    change s z.2 = 1 at hz
    unfold J W
    rw [if_pos (by linarith : s z.2 ≤ 2),mid _ hz,Path.extend_of_one_le _ (by
      rw [hz]; linarith [z.1.property.1])]
  refine ⟨⟨G,cw (fun t => 2*t.val) (by fun_prop)⟩,⟨K,ck⟩,?_,?_,?_,?_,?_⟩
  · intro x
    change K (0,x) = _
    unfold K J W
    split
    · rfl
    split
    · rename_i ha hb
      simpa [s] using (neckValue F hh x (le_of_not_ge ha) hb).symm
    · rfl
  · intro x t hx
    change G (t,x) = _ ∧ K (t,x) = _
    simp [G,K,J,W,hx.not_ge,show ¬ s x ≤ 1 by linarith]
  · intro x hx
    change G (1,x) = K (1,x)
    norm_num [G,K,J,W,hx.not_ge]
  · intro x hx
    change G (1,x) = _ ∧ ∃ y, K (1,x) = _
    have e : G (1,x) = core T v := by
      unfold G W
      rw [if_pos (by linarith : s x ≤ 2),Path.extend_of_one_le _ (by norm_num; linarith)]
    refine ⟨e,?_⟩
    unfold K
    split
    · rename_i ha
      obtain ⟨p,hp,ep,en⟩ := radiusChart hh x (show s x ≤ 2 by linarith)
      obtain ⟨y,_,ey⟩ := F.innerDisk x p hp ep (en.trans_le (mul_le_of_le_one_left hh.le ha))
      exact ⟨y,ey⟩
    · exact ⟨v,by simpa [G,J,W,one_add_one_eq_two] using e⟩
  · intro x
    change ∃ y : S q, G (0,x) = core C y ∧ _
    unfold G W
    split
    · rename_i ha
      refine ⟨u,by simp,?_⟩
      obtain ⟨p,hp,ep,_⟩ := radiusChart hh x ha
      intro eq
      have et := congrArg (fun w => ⟪u.val,w⟫_ℝ) eq
      simp only [ep,ξ,NormedSpace.normalize,inner_neg_right,real_inner_smul_right,
        inner_add_right,self,hp,add_zero,mul_one] at et
      linarith [inv_nonneg.mpr (norm_nonneg (u.val+p))]
    · rename_i ha
      exact outerCore F hh x (le_of_not_ge ha)


lemma chordPaths {X Z : S q} (p d : Path X Z)
    (hne : ∀ t, (d t).val ≠ -(p t).val) : p.Homotopic d := by
  let w := fun z : I × I => (1-z.1.val) • (p z.2).val + z.1.val • (d z.2).val
  have hw (z) : w z ≠ 0 := by
    intro he
    have e := eq_neg_of_add_eq_zero_right he
    have en := congrArg norm e
    rw [norm_neg,norm_smul,norm_smul,unitNorm,unitNorm,
      Real.norm_of_nonneg z.1.property.1,Real.norm_of_nonneg (sub_nonneg.mpr z.1.property.2)] at en
    rw [show 1-z.1.val = z.1.val by linarith,← smul_neg] at e
    have ns : z.1.val ≠ 0 := by linarith
    apply hne z.2
    simpa only [inv_smul_smul₀ ns] using congrArg (fun y => z.1.val⁻¹ • y) e
  refine ⟨{ toFun := fun z => ⟨normalize (w z),mem_sphere_zero_iff_norm.mpr (norm_normalize (hw z))⟩
            continuous_toFun := (normCont (by unfold w; fun_prop) hw).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t; exact Subtype.ext (by simp [w,fixedNorm])
  · intro t; exact Subtype.ext (by simp [w,fixedNorm])
  · intro t i hi
    have e : d i = p i := by rcases hi with rfl|hi <;> simp_all only [mem_singleton_iff,Path.source,Path.target]
    apply Subtype.ext
    change normalize (w (t,i)) = (p i).val
    simp only [w,e,← add_smul,sub_add_cancel,one_smul,fixedNorm]

variable {X Z : S q}

lemma through (δ : Path X Z) (A : C(I × S q,M)) (p d : Path a b)
    (e0 : ∀ t, A (0,δ t) = p t) (e1 : ∀ t, A (1,δ t) = d t)
    (ex : ∀ t, A (t,X) = a) (ez : ∀ t, A (t,Z) = b) : p.Homotopic d := by
  refine ⟨{ toFun := fun z => A (z.1,δ z.2)
            continuous_toFun := by fun_prop
            map_zero_left := e0
            map_one_left := e1
            prop' := ?_ }⟩
  intro t i hi
  change A (t,δ i) = p i
  rcases hi with rfl|hi
  · rw [Path.source,Path.source,ex]
  · rw [mem_singleton_iff.mp hi,Path.target,Path.target,ez]


theorem result : BandPathChangeSpec.result := by
  intro M q r P C B T ht u v R L h hh f F H H0 H1 Hfix X Z δ hX hZ hx hz p d
  obtain ⟨G,K,k0,outside,outer,inner,old⟩ := families F hh
  have fx := far hh hX
  have fz := far hh hZ
  have gx (t) := (outside X t fx).1.trans (F.outside X hX)
  have gz (t) := (outside Z t fz).1.trans (F.outside Z hZ)
  have kx (t) := (outside X t fx).2.trans (F.outside X hX)
  have kz (t) := (outside Z t fz).2.trans (F.outside Z hZ)
  obtain ⟨m,hm⟩ := liftMap C (fun x => G (0,x)) (by fun_prop) (by
    intro x
    obtain ⟨y,hy,_⟩ := old x
    exact ⟨y,hy⟩)
  let δ' := (δ.map m.continuous).cast
    ((coreEmb C).injective ((hm X).trans (gx 0))).symm
    ((coreEmb C).injective ((hm Z).trans (gz 0))).symm
  have chord : δ.Homotopic δ' := by
    apply chordPaths
    intro t
    change (m (δ t)).val ≠ _
    obtain ⟨y,hy,ne⟩ := old (δ t)
    rw [(coreEmb C).injective ((hm _).trans hy)]
    exact ne
  let g : Path (core C X) (core C Z) :=
    ⟨⟨fun t => G (1,δ t),by fun_prop⟩,by simpa using gx 1,by simpa using gz 1⟩
  let k : Path (core C X) (core C Z) :=
    ⟨⟨fun t => K (1,δ t),by fun_prop⟩,by simpa using kx 1,by simpa using kz 1⟩
  let l := (δ.map f.continuous).cast (F.outside X hX).symm (F.outside Z hZ).symm
  have pg : p.Homotopic g :=
    (chord.map ⟨core C,(coreEmb C).continuous⟩).trans
      (through δ G (along C δ') g (fun t => (hm (δ t)).symm) (fun _ => rfl) gx gz)
  have dk : d.Homotopic k :=
    (through δ H d l (fun t => H0 (δ t)) (fun t => H1 (δ t))
      (fun t => Hfix t X hX) (fun t => Hfix t Z hZ)).trans
      (through δ K l k (fun t => k0 (δ t)) (fun _ => rfl) kx kz)
  have gk : Adjust P _ _ g k :=
    compare ht v g k (radius u h ∘ δ) ((radiusCont u hh).comp δ.continuous)
      (by simpa using fx) (by simpa using fz) (fun t => outer (δ t)) (fun t => inner (δ t))
  have pd := (transitive (Adjust.start.deform pg) gk).deform dk.symm
  exact ⟨pd,fun _ => suffix pd⟩

end IndexGeometry.TOP08.BandPathChange
