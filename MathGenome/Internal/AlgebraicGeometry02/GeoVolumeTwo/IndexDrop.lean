import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StarStep
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.IndexDrop

noncomputable section
namespace GeoVolumeTwo.IndexDrop
open Toric StarStep
universe u
variable {N : Type u} [AddCommGroup N] {Δ Γ : Set (Set (RealSpace N))}
  {S τ : Set (RealSpace N)} {w : N}

/-! ### Counting maximal cones and well-founded descent -/

lemma maximalAbove (h : IsFan Δ) (hs : S ∈ Δ) :
    ∃ T ∈ maximalCones Δ, S ⊆ T := by
  obtain ⟨T,hi,ht,hm⟩ := h.2.1.1.exists_le_maximal hs
  exact ⟨T,⟨ht,fun U hu hu' => le_antisymm (hm hu hu') hu'⟩, hi⟩

lemma finiteMax (h : IsFan Δ) : (maximalCones Δ).Finite :=
  h.2.1.1.subset fun _ hs => hs.1

lemma bound (h : IsFan Δ) (hs : S ∈ maximalCones Δ) :
    Toric.multiplicity S ≤ maxIndex Δ :=
  le_csSup ((finiteMax h).image Toric.multiplicity).bddAbove ⟨S,hs,rfl⟩

lemma peak (h : IsFan Δ) : (peakCones Δ).Nonempty := by
  obtain ⟨T,ht,_⟩ := maximalAbove h h.2.2
  obtain ⟨S,hs,hm⟩ := (finiteMax h).exists_maximalFor Toric.multiplicity _ ⟨T,ht⟩
  refine ⟨S,hs,le_antisymm (bound h hs) (csSup_le ⟨_,S,hs,rfl⟩ ?_)⟩
  rintro _ ⟨U,hu,rfl⟩
  exact le_of_not_gt fun hl => hl.not_ge (hm hu hl.le)

lemma lexDrop (h : IsFan Δ) (g : IsFan Γ)
    (lost : ∃ T ∈ peakCones Δ, T ∉ maximalCones Γ)
    (src : ∀ C ∈ maximalCones Γ, C ∈ maximalCones Δ ∨
      ∃ S ∈ maximalCones Δ, Toric.multiplicity C < Toric.multiplicity S) :
    Prod.Lex (· < ·) (· < ·) (indexMeasure Γ) (indexMeasure Δ) := by
  have key : ∀ C ∈ maximalCones Γ, maxIndex Δ ≤ Toric.multiplicity C → C ∈ peakCones Δ := by
    intro C hc hi
    rcases src C hc with ho|⟨S,hs,hl⟩
    · exact ⟨ho, le_antisymm (bound h ho) hi⟩
    · exact False.elim (hl.not_ge ((bound h hs).trans hi))
  rcases lt_or_ge (maxIndex Γ) (maxIndex Δ) with hl|hl
  · exact Prod.Lex.left _ _ hl
  obtain ⟨C,hc,he⟩ := peak g
  have eq := he.symm.trans (key C hc (he.symm ▸ hl)).2
  unfold indexMeasure
  rw [eq]
  apply Prod.Lex.right
  apply Set.ncard_lt_ncard _ ((finiteMax h).subset fun _ hs => hs.1)
  obtain ⟨T,ht,hn⟩ := lost
  exact ⟨fun A ha => key A ha.1 (ha.2.symm ▸ hl),fun sub => hn (sub ht).1⟩

lemma starSimple (h : IsFan Δ) (simpΔ : ∀ S ∈ Δ, Simplicial S) :
    ∀ C ∈ starSubdivision Δ w, Simplicial C := by
  rintro C (⟨hc,_⟩|⟨F,hf,hn,⟨S,hs,hw,hi⟩,rfl⟩)
  · exact simpΔ C hc
  · exact simpleOver (simpΔ F hf) (avoiding (nested h hf hs hi) hw hn)


lemma terminationFrom (idx : IndexDropSpec.indices.{u}) (dec : IndexDropSpec.decrease.{u}) :
    IndexDropSpec.terminate.{u} := by
  intro N inst Δ
  have wf := InvImage.wf (@indexMeasure N inst) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  induction Δ using wf.induction with
  | h Δ ih =>
    intro h hs
    by_cases reg : ∀ S ∈ Δ, Regular S
    · exact ⟨[],Δ,.done _,h,⟨fun S hm => ⟨S,hm,Set.Subset.rfl⟩,
        fun S hm x hx => ⟨S,hm,Set.Subset.rfl,hx⟩⟩,rfl,reg,fun _ hm _ => hm,fun _ => rfl⟩
    have bad : ∃ S ∈ Δ, 1 < Toric.multiplicity S := by
      by_contra! small
      apply reg
      intro S hm
      obtain ⟨hp,he,_⟩ := idx h.1 (hs S hm)
      exact he.mp (le_antisymm (small S hm) hp)
    obtain ⟨w,step⟩ := dec h hs bad
    have saved := step
    obtain ⟨_,_,hg,sg,lt,τ,I,a,hc,_⟩ := step
    obtain ⟨ht,hp,hi,_,_,_,_,miss⟩ := hc
    obtain ⟨ws,Γ,run,hΓ,sub,sup,rΓ,keep,_⟩ := ih (starSubdivision Δ w) lt hg sg
    have ref := refineStep h (latticeNe h.1 hp.1)
    refine ⟨w :: ws,Γ,.step saved run,hΓ,transSub sub ref,sup.trans ref.support_eq,
      rΓ,?_,fun e => (reg e).elim⟩
    intro S hm hr
    exact keep S (.inl ⟨hm,fun hw => (miss S hm ((centers h ht hi hm).mp hw)).2 hr⟩) hr

lemma highPeak (idx : IndexDropSpec.indices.{u}) (h : IsFan Δ)
    (hs : ∀ S ∈ Δ, Simplicial S) (bad : ∃ S ∈ Δ, 1 < Toric.multiplicity S) :
    1 < maxIndex Δ := by
  obtain ⟨A,ha,hb⟩ := bad
  obtain ⟨B,hb',hi⟩ := maximalAbove h ha
  obtain ⟨hp,_,hd⟩ := idx h.1 (hs B hb'.1)
  exact hb.trans_le ((Nat.le_of_dvd hp (hd A (nested h ha hb'.1 hi))).trans (bound h hb'))

lemma makeStep (idx : IndexDropSpec.indices.{u}) (h : IsFan Δ)
    (hs : ∀ S ∈ Δ, Simplicial S) {I : Finset N} {a : N → ℝ}
    (hc : IndexCenter Δ τ w I a)
    (formula : ∀ S ∈ maximalCones Δ, τ ⊆ S → ∀ v ∈ I,
      (Toric.multiplicity (replacement S w v) : ℝ) = a v * Toric.multiplicity S)
    (desc : ∀ C, C ∈ maximalCones (starSubdivision Δ w) ↔
      (C ∈ maximalCones Δ ∧ toReal N w ∉ C) ∨
      ∃ S ∈ maximalCones Δ, τ ⊆ S ∧ ∃ v ∈ I, C = replacement S w v) :
    IndexStep Δ w := by
  have hg := newFan h (latticeNe h.1 hc.2.1.1)
  have sg := starSimple (w := w) h hs
  have drop : ∀ S ∈ maximalCones Δ, τ ⊆ S → ∀ v ∈ I,
      Toric.multiplicity (replacement S w v) < Toric.multiplicity S := by
    intro S hm hi v hv
    have pos : (0 : ℝ) < Toric.multiplicity S := by
      exact_mod_cast (idx h.1 (hs S hm.1)).1
    have lt := mul_lt_mul_of_pos_right (hc.2.2.2.2.2.1 v hv).2 pos
    rw [one_mul, ← formula S hm hi v hv] at lt
    exact_mod_cast lt
  refine ⟨h,hs,hg,sg,lexDrop h hg ?_ ?_,τ,I,a,hc,?_,desc⟩
  · obtain ⟨S,hm,hi,_⟩ := hc.2.2.2.1
    refine ⟨S,hm,fun ht => ?_⟩
    rcases (desc S).mp ht with ho|⟨T,ht',hj,v,hv,e⟩
    · exact ho.2 ((centers h hc.1 hc.2.2.1 hm.1.1).mpr hi)
    · have lt := drop T ht' hj v hv
      rw [← e,hm.2] at lt
      exact lt.not_ge (bound h ht')
  · intro C hm
    rcases (desc C).mp hm with ho|⟨T,ht,hj,v,hv,rfl⟩
    · exact .inl ho.1
    · exact .inr ⟨T,ht,drop T ht hj v hv⟩
  · intro S hm hi v hv
    have hh := (desc _).mpr (.inr ⟨S,hm,hi,v,hv,rfl⟩)
    exact ⟨hh,formula S hm hi v hv,(idx h.1 (sg _ hh.1)).1,drop S hm hi v hv⟩

open ConeDual
variable {F A B : Set (RealSpace N)}

/-! ### Maximal cones of a star subdivision -/

lemma facetGap (h : IsFan Δ) (hs : S ∈ Δ) (hf : FacetOf F S)
    (ha : A ∈ Δ) (hi : F ⊆ A) (hj : A ⊆ S) : F = A ∨ A = S := by
  by_contra! ne
  have lt := strictDim h.1 (nested h (h.2.1.2.2.1 S hs F hf.1) ha hi) ne.1
  have lt' := strictDim h.1 (nested h ha hs hj) ne.2
  have eq : coneDim F + 1 = coneDim S := hf.2
  omega

lemma maximalJoin (h : IsFan Δ) (hs : S ∈ maximalCones Δ)
    (hw : toReal N w ∈ S) (hf : FacetOf F S) (hn : toReal N w ∉ F) :
    coneOver w F ∈ maximalCones (starSubdivision Δ w) := by
  have fm := h.2.1.2.2.1 S hs.1 F hf.1
  refine ⟨.inr ⟨F,fm,hn,⟨S,hs.1,hw,faceSub hf.1⟩,rfl⟩,?_⟩
  intro D hd hi
  have wd : toReal N w ∈ D :=
    hi ⟨1,zero_le_one,0,(genPrimal (h.2.1.2.1 F fm).1).closed.zero,by simp⟩
  have fd : F ⊆ D := fun x hx => hi ⟨0,le_rfl,x,hx,by simp⟩
  rcases hd with ho|⟨B,hb,bn,⟨T,ht,wt,bt⟩,rfl⟩
  · exact (ho.2 wd).elim
  have dt := overSub (h.2.1.2.1 T ht).1 wt bt
  have inter := h.2.1.2.2.1 S hs.1 _ (h.2.1.2.2.2 S hs.1 T ht).1
  have eq : S ∩ T = S := (facetGap h hs.1 hf inter
    (Set.subset_inter (faceSub hf.1) (fd.trans dt)) Set.inter_subset_left).resolve_left
      (fun e => hn (e.symm ▸ (show toReal N w ∈ S ∩ T from ⟨hw,wt⟩)))
  have st : S ⊆ T := fun x hx => (show x ∈ S ∩ T by rwa [eq]).2
  have et := hs.2 T ht st
  subst T
  have fb : F ⊆ B := by
    intro x hx
    obtain ⟨t,ht',y,hy,e⟩ := fd hx
    have z := coeffLE h hs.1 hw fm hn (bt hy) hx (s := 0) (t := t) (by simpa using e.symm)
    rw [e,le_antisymm z ht',zero_smul,zero_add]
    exact hy
  have eb := (facetGap h hs.1 hf hb fb bt).resolve_right (fun e => bn (e.symm ▸ hw))
  rw [eb]

lemma maximalStar (h : IsFan Δ) (ne : toReal N w ≠ 0) (C : Set (RealSpace N)) :
    C ∈ maximalCones (starSubdivision Δ w) ↔
    (C ∈ maximalCones Δ ∧ toReal N w ∉ C) ∨
    ∃ S ∈ maximalCones Δ, toReal N w ∈ S ∧
      ∃ F, FacetOf F S ∧ toReal N w ∉ F ∧ C = coneOver w F := by
  have hg := newFan h ne
  have ref := refineStep h ne
  constructor
  · intro hc
    obtain ⟨A,ha,ca⟩ := ref.1 C hc.1
    obtain ⟨S,hs,asub⟩ := maximalAbove h ha
    have cs := ca.trans asub
    by_cases hw : toReal N w ∈ S
    · obtain ⟨a,ham,he⟩ := sumPoint (genPrimal (hg.2.1.2.1 C hc.1).1)
      obtain ⟨F,hf,hn,hx⟩ := coverFacet h.1 (h.2.1.2.1 S hs.1) hw ne (cs ham)
      have j := maximalJoin h hs hw hf hn
      obtain ⟨m,hm,e⟩ := (hg.2.1.2.2.2 C hc.1 _ j.1).1
      have ez : m (toReal N a) = 0 := (show toReal N a ∈ {x ∈ C | pairing m x = 0} by rw [← e]; exact ⟨ham,hx⟩).2
      refine .inr ⟨S,hs,hw,F,hf,hn,(hc.2 _ j.1 ?_).symm⟩
      intro x hx'
      exact (show x ∈ C ∩ coneOver w F by rw [e]; exact ⟨hx',(he m hm).mp ez x hx'⟩).2
    · have eq := hc.2 S (.inl ⟨hs.1,hw⟩) cs
      subst C
      exact .inl ⟨hs,hw⟩
  · rintro (⟨hc,hn⟩|⟨S,hs,hw,F,hf,hn,rfl⟩)
    · refine ⟨.inl ⟨hc.1,hn⟩,fun D hd hi => ?_⟩
      obtain ⟨T,ht,dt⟩ := ref.1 D hd
      rw [hc.2 T ht (hi.trans dt)] at dt
      exact Set.Subset.antisymm dt hi
    · exact maximalJoin h hs hw hf hn

/-! ### Primitive generators and coordinates on a simplicial cone -/

lemma primitiveDual (hl : IsLattice N) (hp : Primitive w) :
    ∃ m : Character N, m w = 1 := by
  classical
  obtain ⟨hf,hr⟩ := hl
  let b := Module.Free.chooseBasis ℤ N
  let J : Ideal ℤ := LinearMap.range (Module.Dual.eval ℤ N w)
  let d := Submodule.IsPrincipal.generator J
  have hd : ∀ i, (d.natAbs : ℤ) ∣ b.repr w i := by
    intro i
    rw [Int.natCast_natAbs,abs_dvd]
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp ⟨b.coord i,rfl⟩
  choose c hc using hd
  have eq : w = d.natAbs • (∑ i, c i • b i) := by
    conv => lhs; rw [← b.sum_repr w]
    simp only [hc,mul_smul,Nat.cast_smul_eq_nsmul,Finset.smul_sum]
  have h1 := hp.2 _ _ eq
  obtain ⟨m,hm⟩ := Submodule.IsPrincipal.generator_mem J
  change m w = d at hm
  have he : |d| = 1 := by rw [← Int.natCast_natAbs,h1, Nat.cast_one]
  rcases le_total 0 d with h|h
  · exact ⟨m,by rw [hm,← abs_of_nonneg h, he]⟩
  · exact ⟨-m,by rw [LinearMap.neg_apply,hm,← abs_of_nonpos h,he]⟩

lemma charEval (m : Character N) (v : N) :
    extendCharacter N m (toReal N v) = (m v : ℝ) := by
  exact (Module.Dual.baseChange_apply_tmul ℝ m 1 v).trans (by simp)

lemma primitiveUnique (hl : IsLattice N) {v : N} (hv : Primitive v)
    (hw : Primitive w) (h : toReal N w ∈ ray v) : w = v := by
  obtain ⟨m,hm⟩ := primitiveDual hl hv
  obtain ⟨t,ht,e⟩ := h
  have et := congrArg (extendCharacter N m) e
  simp only [map_smul,charEval,hm,Int.cast_one,smul_eq_mul,mul_one] at et
  have hn : 0 ≤ m w := by exact_mod_cast (et.symm ▸ ht : (0:ℝ) ≤ m w)
  have eq : w = (m w).toNat • v := by
    by_contra ne
    apply latticeNe hl (sub_ne_zero.mpr ne)
    rw [map_sub,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← Int.cast_natCast,Int.toNat_of_nonneg hn,e,et,sub_self]
  simpa [hw.2 _ _ eq] using eq


variable {r : ℕ} {v : Fin r → N}

lemma dualFamily (li : LinearIndependent ℝ (toReal N ∘ v)) :
    ∃ f : Fin r → RealDual N, ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0 := by
  let b := Module.Basis.span li
  choose f hf using fun i => (b.coord i).exists_extend
  refine ⟨f,fun i j => ?_⟩
  have e := LinearMap.congr_fun (hf i) (b j)
  rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply] at e
  simpa [b,eq_comm] using e

lemma normalize (hl : IsLattice N) (hs : Simplicial S) :
    ∃ r, ∃ v : Fin r → N, S = positiveSpan v ∧
      LinearIndependent ℝ (toReal N ∘ v) ∧ ∀ i, Primitive (v i) := by
  obtain ⟨r,u,rfl,li⟩ := hs
  have ne (i) : u i ≠ 0 := fun e => li.ne_zero i (by simp [e])
  choose v hv d hd e using fun i => primitiveFactor hl (ne i)
  have p (i) : 0 < (d i : ℝ) := by exact_mod_cast hd i
  have eq (i) : toReal N (u i) = (d i : ℝ) • toReal N (v i) := by
    rw [e i,map_nsmul,Nat.cast_smul_eq_nsmul]
  have cancel (a : Fin r → ℝ) (i) :
      (a i / d i) • toReal N (u i) = a i • toReal N (v i) := by
    rw [eq, smul_smul,div_mul_cancel₀ _ (p i).ne']
  refine ⟨r,v,?_,?_,hv⟩
  · ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨fun i => a i * d i,fun i => mul_nonneg (ha i) (p i).le,by simp only [eq,smul_smul]⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨fun i => a i / d i,fun i => div_nonneg (ha i) (p i).le,by simp only [cancel]⟩
  · rw [Fintype.linearIndependent_iff] at li ⊢
    intro a ha i
    have z := li (fun j => a j / d j) (by simpa only [Function.comp_apply,cancel] using ha) i
    exact (div_eq_zero_iff.mp z).resolve_right (p i).ne'

lemma dualSum {f : Fin r → RealDual N}
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0)
    (a : Fin r → ℝ) (i) :
    f i (∑ j, a j • toReal N (v j)) = a i := by
  simp [map_sum,hf]

lemma faceCoeff (h : FaceOf F (positiveSpan v)) {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i)
    (he : ∑ j, a j • toReal N (v j) ∈ F) {i} (hi : a i ≠ 0) :
    toReal N (v i) ∈ F := by
  obtain ⟨m,hm,rfl⟩ := h
  have z : m (∑ j, a j • toReal N (v j)) = 0 := he.2
  rw [map_sum] at z
  have pos (j) : 0 ≤ m (a j • toReal N (v j)) := by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (ha j) (hm _ (combMem (toReal N ∘ v) j))
  have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).mp z i (Finset.mem_univ i)
  rw [map_smul,smul_eq_mul] at zi
  exact ⟨combMem (toReal N ∘ v) i,(mul_eq_zero.mp zi).resolve_left hi⟩


lemma rayMem (w : N) : toReal N w ∈ ray w := ⟨1,zero_le_one,by simp⟩

lemma faceRays (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) (h : FaceOf F (positiveSpan v)) :
    primitiveRays F = {w ∈ Set.range v | toReal N w ∈ F} := by
  obtain ⟨f,hf⟩ := dualFamily li
  have nonneg (i) (x) (hx : x ∈ positiveSpan v) : 0 ≤ f i x := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [dualSum hf]
    exact ha i
  ext w
  constructor
  · rintro ⟨hw,hr⟩
    have hm := faceSub hr (rayMem w)
    refine ⟨?_,hm⟩
    obtain ⟨a,ha,e⟩ := faceSub h hm
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! z
      exact latticeNe hl hw.1 (by simpa [z] using e)
    have gen (j) (hj : a j ≠ 0) := faceCoeff h ha (e ▸ hm) hj
    obtain ⟨m,hd,eq⟩ := hr
    have z : m (toReal N w) = 0 := by
      have mem := rayMem w
      rw [eq] at mem
      exact mem.2
    rw [e,map_sum] at z
    have nonneg' (j) : 0 ≤ m (a j • toReal N (v j)) := by
      by_cases hj : a j = 0
      · simp [hj]
      rw [map_smul,smul_eq_mul]
      exact mul_nonneg (ha j) (hd _ (gen j hj))
    have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg' j)).mp z i (Finset.mem_univ i)
    rw [map_smul,smul_eq_mul] at zi
    exact ⟨i,primitiveUnique hl hw (hp i) (by rw [eq]; exact ⟨gen i hi,(mul_eq_zero.mp zi).resolve_left hi⟩)⟩
  · rintro ⟨⟨i,rfl⟩,hm⟩
    let J := Finset.univ.erase i
    let m : RealDual N := ∑ j ∈ J, f j
    have eval (x) : m x = ∑ j ∈ J, f j x := by simp [m,LinearMap.sum_apply]
    refine ⟨hp i,m,fun x hx => ?_,?_⟩
    · change 0 ≤ m x
      rw [eval]
      exact Finset.sum_nonneg fun j _ => nonneg j x (faceSub h hx)
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨(genPrimal (faceGen ⟨r,v,rfl⟩ h)).closed.scale ht hm,?_⟩
      change m _ = 0
      rw [map_smul,eval,Finset.sum_eq_zero (fun j hj => (hf j i).trans (ite_eq_right (Finset.mem_erase.mp hj).1.symm)),smul_zero]
    · rintro ⟨hx,hz⟩
      obtain ⟨a,ha,e⟩ := faceSub h hx
      change m x = 0 at hz
      rw [e,eval] at hz
      simp only [dualSum hf] at hz
      refine ⟨a i,ha i,e.trans (Finset.sum_eq_single i ?_ (by simp))⟩
      intro j hj ne
      rw [(Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha k)).mp hz j (Finset.mem_erase.mpr ⟨ne,hj⟩),zero_smul]

lemma fullRays (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) : primitiveRays (positiveSpan v) = Set.range v := by
  rw [faceRays hl li hp (selfFace _)]
  refine Set.Subset.antisymm (fun _ h => h.1) ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i,rfl⟩,combMem (toReal N ∘ v) i⟩

lemma raysLe (S : Set (RealSpace N)) :
    Submodule.span ℤ (primitiveRays S) ≤ spanLattice S :=
  Submodule.span_le.mpr fun x hx => Submodule.subset_span (faceSub hx.2 (rayMem x))

lemma latticeMono (hi : F ⊆ S) : spanLattice F ≤ spanLattice S :=
  fun _ hx => Submodule.span_mono hi hx

lemma faceZero (h : FaceOf F (positiveSpan v)) {f : Fin r → RealDual N}
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0)
    {i} (hi : toReal N (v i) ∉ F) : Submodule.span ℝ F ≤ LinearMap.ker (f i) := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨a,ha,e⟩ := faceSub h hx
  change f i x = 0
  rw [e,dualSum hf]
  exact Classical.byContradiction fun hn => hi (faceCoeff h ha (e ▸ hx) hn)

/-! ### The ray lattice of a face is obtained by intersection -/

lemma faceIntersection (hl : IsLattice N) (hs : Simplicial S) (h : FaceOf F S) :
    spanLattice F ⊓ Submodule.span ℤ (primitiveRays S) =
      Submodule.span ℤ (primitiveRays F) := by
  obtain ⟨r,v,rfl,li,hp⟩ := normalize hl hs
  apply le_antisymm
  · rw [fullRays hl li hp,faceRays hl li hp h]
    obtain ⟨f,hf⟩ := dualFamily li
    intro x hx
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx.2
    apply Submodule.sum_mem
    intro i _
    by_cases hi : toReal N (v i) ∈ F
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,rfl⟩,hi⟩)
    have z : f i (toReal N (∑ j, c j • v j)) = 0 := faceZero h hf hi hx.1
    simp only [map_sum,map_zsmul,← Int.cast_smul_eq_zsmul ℝ] at z
    rw [← map_sum,dualSum hf (fun j => (c j : ℝ))] at z
    have hz : c i = 0 := by exact_mod_cast z
    simp [hz]
  · refine le_inf (raysLe F) (Submodule.span_mono ?_)
    rw [fullRays hl li hp,faceRays hl li hp h]
    exact fun _ hx => hx.1

lemma faceDvd (hl : IsLattice N) (hs : Simplicial S) (h : FaceOf F S) :
    Toric.multiplicity F ∣ Toric.multiplicity S := by
  let H := (spanLattice F).toAddSubgroup
  let K := (Submodule.span ℤ (primitiveRays S)).toAddSubgroup
  let L := (spanLattice S).toAddSubgroup
  have sub : H ⊔ K ≤ L := sup_le (latticeMono (faceSub h)) (raysLe S)
  have eq : Toric.multiplicity F = K.relIndex H := by
    unfold Toric.multiplicity
    rw [← faceIntersection hl hs h]
    change (H ⊓ K).relIndex H = _
    rw [inf_comm,AddSubgroup.inf_relIndex_right]
  rw [eq,← AddSubgroup.relIndex_sup_right]
  exact ⟨_,(AddSubgroup.relIndex_mul_relIndex K (H ⊔ K) L le_sup_right sub).symm⟩

/-! ### Rank, finite index and the basis extension criterion -/

lemma spanPos (v : Fin r → N) : Submodule.span ℝ (positiveSpan v) =
    Submodule.span ℝ (Set.range (toReal N ∘ v)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,_,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact combMem (toReal N ∘ v) i

lemma latticeRank (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v)) :
    Module.finrank ℤ (spanLattice (positiveSpan v)) = r := by
  obtain ⟨qf,qr⟩ := quotientLattice hl (positiveSpan v)
  obtain ⟨hf,hr⟩ := hl
  have : Module.Finite ℝ (RealSpace N) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  have surj : Function.Surjective (proj (positiveSpan v)) :=
    LinearMap.lTensor_surjective ℝ (spanLattice (positiveSpan v)).mkQ_surjective
  have eq := (proj (positiveSpan v)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,projKer ⟨r,v,rfl⟩,spanPos,
    finrank_span_eq_card li,Fintype.card_fin] at eq
  unfold RealSpace at eq
  rw [Module.finrank_baseChange,Module.finrank_baseChange] at eq
  exact Nat.add_left_cancel ((spanLattice (positiveSpan v)).finrank_quotient_add_finrank.trans eq.symm)

lemma intLI (li : LinearIndependent ℝ (toReal N ∘ v)) : LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro a h i
  have z := congrArg (toReal N) h
  simp only [map_sum,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,map_zero] at z
  exact_mod_cast li (fun j => (a j : ℝ)) z i


lemma indexPos (hl : IsLattice N) (hs : Simplicial S) : 0 < Toric.multiplicity S := by
  obtain ⟨r,v,rfl,li,hp⟩ := normalize hl hs
  let L := spanLattice (positiveSpan v)
  let K := Submodule.span ℤ (primitiveRays (positiveSpan v))
  have le : K ≤ L := raysLe _
  have rk : Module.finrank ℤ K = Module.finrank ℤ L := by
    unfold K L
    rw [fullRays hl li hp,finrank_span_eq_card (intLI li),Fintype.card_fin,latticeRank hl li]
  obtain ⟨hf,hr⟩ := hl
  have fin := (K.comap L.subtype).finiteQuotientOfFreeOfRankEq
    ((Submodule.comapSubtypeEquivOfLe le).finrank_eq.trans rk)
  exact Nat.card_pos (α := L ⧸ K.comap L.subtype)

lemma retract (hl : IsLattice N) (S : Set (RealSpace N)) :
    ∃ p : N →ₗ[ℤ] spanLattice S, ∀ x ∈ spanLattice S, (p x : N) = x := by
  obtain ⟨qf,qr⟩ := quotientLattice hl S
  let L := spanLattice S
  obtain ⟨s,he⟩ := L.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.mkQ_surjective)
  let p := LinearMap.id (R := ℤ) (M := N) - s.comp L.mkQ
  have mem (x) : p x ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change L.mkQ (x - s (L.mkQ x)) = 0
    rw [map_sub,← LinearMap.comp_apply,he,LinearMap.id_apply,sub_self]
  refine ⟨p.codRestrict L mem,fun x hx => ?_⟩
  change x - s (L.mkQ x) = x
  rw [show L.mkQ x = 0 from Submodule.Quotient.mk_eq_zero _ |>.mpr hx,map_zero,sub_zero]

lemma extendBasis (hl : IsLattice N) (b : Module.Basis (Fin r) ℤ (spanLattice S)) :
    ∃ n, ∃ B : Module.Basis (Fin n) ℤ N, ∃ i : Fin r ↪ Fin n, ∀ j, B (i j) = b j := by
  classical
  obtain ⟨f,fix⟩ := retract hl S
  obtain ⟨hf,hr⟩ := hl
  let L := spanLattice S
  have hc : IsCompl L (LinearMap.ker f) :=
    LinearMap.isCompl_of_proj fun x => Subtype.ext (fix x x.property)
  let c := Module.Free.chooseBasis ℤ (LinearMap.ker f)
  let d := (b.prod c).map (L.prodEquivOfIsCompl _ hc)
  let e := Fintype.equivFin (Fin r ⊕ Module.Free.ChooseBasisIndex ℤ (LinearMap.ker f))
  refine ⟨_,d.reindex e,⟨fun j => e (.inl j),fun _ _ h => Sum.inl.inj (e.injective h)⟩,?_⟩
  intro j
  change d.reindex e (e (.inl j)) = _
  simp [d]

lemma regularOfOne (hl : IsLattice N) (hs : Simplicial S) (ho : Toric.multiplicity S = 1) :
    Regular S := by
  obtain ⟨r,v,rfl,li,hp⟩ := normalize hl hs
  have eq : Submodule.span ℤ (Set.range v) = spanLattice (positiveSpan v) := by
    rw [← fullRays hl li hp]
    exact le_antisymm (raysLe _) (AddSubgroup.relIndex_eq_one.mp ho)
  let b := (Module.Basis.span (intLI li)).map (LinearEquiv.ofEq _ _ eq)
  obtain ⟨n,B,i,e⟩ := extendBasis hl b
  refine ⟨n,r,B,i,?_⟩
  have he : (fun j => B (i j)) = v := by
    funext j
    rw [e]
    simp [b]
  rw [he]

lemma basisPrimitive {n} (b : Module.Basis (Fin n) ℤ N) (i) : Primitive (b i) := by
  refine ⟨b.ne_zero i,fun d z he => ?_⟩
  have e := congrArg (b.coord i) he
  simp [Module.Basis.coord_apply] at e
  have eq := congrArg Int.natAbs e
  simp only [Int.natAbs_one,Int.natAbs_mul,Int.natAbs_natCast] at eq
  exact Nat.eq_one_of_mul_eq_one_right eq.symm

lemma oneOfRegular (hl : IsLattice N) (hs : Regular S) : Toric.multiplicity S = 1 := by
  obtain ⟨n,r,b,i,rfl⟩ := hs
  let v := fun j => b (i j)
  have li : LinearIndependent ℝ (toReal N ∘ v) := by
    convert (b.baseChange ℝ).linearIndependent.comp i i.injective using 1
    funext j
    exact (b.baseChange_apply ℝ (i j)).symm
  apply AddSubgroup.relIndex_eq_one.mpr
  change spanLattice (positiveSpan v) ≤ Submodule.span ℤ (primitiveRays (positiveSpan v))
  rw [fullRays hl li (fun j => basisPrimitive b (i j))]
  intro x hx
  change toReal N x ∈ Submodule.span ℝ (positiveSpan v) at hx
  rw [spanPos] at hx
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ∈ Set.range i
  · obtain ⟨k,rfl⟩ := hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  have ne (k) : i k ≠ j := fun h => hj ⟨k,h⟩
  have z := congrArg (extendCharacter N (b.coord j)) e
  rw [charEval] at z
  simp only [map_sum,Function.comp_apply,map_smul,v,charEval,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,ite_eq_right (ne _),Int.cast_zero,smul_zero,Finset.sum_const_zero] at z
  simp [show b.repr x j = 0 by exact_mod_cast z.symm]

theorem indices : IndexDropSpec.indices.{u} := by
  intro N inst hl S hs
  exact ⟨indexPos hl hs,⟨regularOfOne hl hs,oneOfRegular hl⟩,fun _ => faceDvd hl hs⟩

/-! ### A primitive fractional representative and its minimal face -/

lemma boxPoint (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) (high : 1 < Toric.multiplicity (positiveSpan v)) :
    ∃ w : N, Primitive w ∧ w ∉ Submodule.span ℤ (Set.range v) ∧
      ∃ a : Fin r → ℝ, (∀ i, 0 ≤ a i ∧ a i < 1) ∧
        toReal N w = ∑ i, a i • toReal N (v i) := by
  have bad : ¬ spanLattice (positiveSpan v) ≤ Submodule.span ℤ (Set.range v) := by
    rw [← fullRays hl li hp]
    exact fun he => high.ne' (AddSubgroup.relIndex_eq_one.mpr he)
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp bad
  change toReal N x ∈ Submodule.span ℝ (positiveSpan v) at hx
  rw [spanPos] at hx
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let y := ∑ i, ⌊a i⌋ • v i
  have hy : y ∈ Submodule.span ℤ (Set.range v) := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have nz : x-y ≠ 0 := sub_ne_zero.mpr (fun eq => hn (eq.symm ▸ hy))
  obtain ⟨w,hw,d,hd,eq⟩ := primitiveFactor hl nz
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨w,hw,fun hm => hn ?_,fun i => Int.fract (a i) / d,?_,?_⟩
  · have mem := Submodule.add_mem _ (Submodule.smul_mem (Submodule.span ℤ (Set.range v)) (d:ℤ) hm) hy
    simpa [Nat.cast_smul_eq_nsmul,← eq] using mem
  · intro i
    exact ⟨div_nonneg (Int.fract_nonneg _) pos.le,(div_lt_one pos).mpr
      ((Int.fract_lt_one _).trans_le (by exact_mod_cast hd : (1:ℝ) ≤ d))⟩
  · have he := congrArg (toReal N) eq
    rw [map_sub,← e,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ] at he
    rw [← inv_smul_smul₀ pos.ne' (toReal N w),← he]
    simp only [y,map_sum,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,Function.comp_apply,
      div_eq_inv_mul,Int.fract,mul_sub,sub_smul,Finset.sum_sub_distrib,smul_sub,Finset.smul_sum,smul_smul]


lemma minCenter (h : IsFan Δ) (hs : S ∈ Δ) (hw : toReal N w ∈ S) :
    ∃ τ ∈ Δ, toReal N w ∈ relint τ ∧ τ ⊆ S := by
  have fin : {A ∈ Δ | toReal N w ∈ A}.Finite := h.2.1.1.sep _
  obtain ⟨τ,⟨ht,hm⟩,minimal⟩ := fin.exists_minimal ⟨S,hs,hw⟩
  refine ⟨τ,ht,?_,?_⟩
  · apply relintOfZero h.1 (h.2.1.2.1 τ ht).1 hm
    intro f hf hz x hx
    have face : FaceOf {y ∈ τ | f y = 0} τ := ⟨f,hf,rfl⟩
    have sub := minimal (y := {y ∈ τ | f y = 0})
      ⟨h.2.1.2.2.1 τ ht _ face,hm,hz⟩ (faceSub face)
    exact (sub hx).2
  · have face := (h.2.1.2.2.2 τ ht S hs).1
    have sub := minimal (y := τ ∩ S) ⟨h.2.1.2.2.1 τ ht _ face,hm,hw⟩ Set.inter_subset_left
    exact fun _ hx => (sub hx).2

lemma raySubset (hl : IsLattice N) (hs : Simplicial S) (hf : FaceOf F S) :
    primitiveRays F ⊆ primitiveRays S := by
  obtain ⟨r,v,rfl,li,hp⟩ := normalize hl hs
  rw [faceRays hl li hp hf,fullRays hl li hp]
  exact fun _ hx => hx.1

lemma centerSupport (h : IsFan Δ) (ht : τ ∈ Δ) (hi : toReal N w ∈ relint τ)
    (hs : positiveSpan v ∈ Δ) (sub : τ ⊆ positiveSpan v)
    (li : LinearIndependent ℝ (toReal N ∘ v)) (hp : ∀ i, Primitive (v i))
    {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i) (e : toReal N w = ∑ i, a i • toReal N (v i)) :
    ∀ i, v i ∈ primitiveRays τ ↔ 0 < a i := by
  have hf := nested h ht hs sub
  rw [faceRays h.1 li hp hf]
  obtain ⟨f,hf'⟩ := dualFamily li
  intro i
  constructor
  · intro hm
    by_contra! small
    have z := le_antisymm small (ha i)
    let A := {x ∈ positiveSpan v | f i x = 0}
    have fa : FaceOf A (positiveSpan v) := by
      refine ⟨f i,?_,rfl⟩
      rintro _ ⟨c,hc,rfl⟩
      change f i _ ≥ 0
      rw [dualSum hf']
      exact hc i
    have m := (centers h ht hi (h.2.1.2.2.1 _ hs A fa)).mp
      ⟨⟨a,ha,e⟩,by rw [e,dualSum hf',z]⟩
    have bad := (m hm.2).2
    simp [hf'] at bad
  · intro p
    exact ⟨⟨i,rfl⟩, faceCoeff hf ha (e ▸ (centers h ht hi ht).mpr Set.Subset.rfl) p.ne'⟩

lemma chooseCenter (h : IsFan Δ) (simpΔ : ∀ S ∈ Δ, Simplicial S)
    (high : 1 < maxIndex Δ) : ∃ τ w I a, IndexCenter Δ τ w I a := by
  classical
  obtain ⟨S,hs⟩ := peak h
  obtain ⟨r,v,rfl,li,hp⟩ := normalize h.1 (simpΔ S hs.1.1)
  obtain ⟨w,hw,hn,a,ha,e⟩ := boxPoint h.1 li hp (by rwa [hs.2])
  have pos (i) := (ha i).1
  obtain ⟨τ,ht,hi,sub⟩ := minCenter (w := w) h hs.1.1 ⟨a,pos,e⟩
  have key := centerSupport h ht hi hs.1.1 sub li hp pos e
  have inj : Function.Injective v := fun i j eq => li.injective (congrArg (toReal N) eq)
  let J := Finset.univ.filter (fun i => 0 < a i)
  let I := J.image v
  let c := fun z => (Function.extend v a (fun _ => 0)) z
  have cv (i) : c (v i) = a i := inj.extend_apply _ _ _
  have rays := raySubset h.1 (simpΔ _ hs.1.1) (nested h ht hs.1.1 sub)
  rw [fullRays h.1 li hp] at rays
  have eqI : (I : Set N) = primitiveRays τ := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hz
      exact (key i).mpr (Finset.mem_filter.mp hj).2
    · intro hz
      obtain ⟨i,rfl⟩ := rays hz
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(key i).mp hz⟩,rfl⟩
  refine ⟨τ,w,I,c,ht,hw,hi,⟨_,hs,sub,by rwa [fullRays h.1 li hp]⟩,eqI,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hz
    rw [cv]
    exact ⟨(Finset.mem_filter.mp hj).2,(ha i).2⟩
  · rw [e,Finset.sum_image inj.injOn]
    simp only [cv]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have z := le_antisymm (le_of_not_gt (fun p => hn (Finset.mem_filter.mpr ⟨hi,p⟩))) (pos i)
    rw [z,zero_smul]
  · intro A hm hj
    have face := nested h ht hm hj
    rw [eqI]
    refine ⟨raySubset h.1 (simpΔ A hm) face,fun reg => hn ?_⟩
    have div := faceDvd h.1 (simpΔ A hm) face
    rw [oneOfRegular h.1 reg] at div
    have le : spanLattice τ ≤ Submodule.span ℤ (primitiveRays τ) :=
      AddSubgroup.relIndex_eq_one.mp (Nat.eq_one_of_dvd_one div)
    exact Submodule.span_mono rays (le (Submodule.subset_span ((centers h ht hi ht).mpr Set.Subset.rfl)))

variable {f : Fin r → RealDual N}

def cut (v : Fin r → N) (i : Fin r) :=
  positiveSpan v ∩ (Submodule.span ℝ (toReal N '' (primitiveRays (positiveSpan v) \ {v i})) : Set _)

/-! ### Facets obtained by omitting one primitive generator -/

lemma cutEq (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i))
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0) (i) :
    cut v i = {x ∈ positiveSpan v | f i x = 0} := by
  unfold cut
  rw [fullRays hl li hp]
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,?_⟩
    suffices Submodule.span ℝ (toReal N '' (Set.range v \ {v i})) ≤ LinearMap.ker (f i) from this hm
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨j,rfl⟩,hn⟩,rfl⟩
    exact (hf i j).trans (ite_eq_right fun eq => hn (congrArg v eq))
  · rintro ⟨hx,hz⟩
    refine ⟨hx,?_⟩
    obtain ⟨a,ha,rfl⟩ := hx
    rw [dualSum hf] at hz
    apply Submodule.sum_mem
    intro j _
    by_cases hij : j = i
    · simp [hij,hz]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v j,⟨⟨j,rfl⟩,
        fun eq => hij (li.injective (congrArg (toReal N) eq))⟩,rfl⟩)

lemma cutFacet (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) (i) : FacetOf (cut v i) (positiveSpan v) := by
  obtain ⟨f,hf⟩ := dualFamily li
  rw [cutEq hl li hp hf]
  obtain ⟨fin,fr⟩ := hl
  have : FiniteDimensional ℝ (RealSpace N) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  constructor
  · refine ⟨f i,?_,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    change 0 ≤ f i _
    rw [dualSum hf]
    exact ha i
  apply facetDim (f i) (-(toReal N (v i)))
    (Submodule.neg_mem _ (Submodule.subset_span (combMem (toReal N ∘ v) i))) (by simp [hf])
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨a i,⟨Function.update a i 0,?_,?_⟩,?_⟩
  · intro j
    by_cases e : j = i <;> simp [e,ha]
  · simp only [Function.comp_apply]
    rw [smul_neg,← sub_eq_add_neg,← Finset.sum_erase_eq_sub (f := fun j => a j • toReal N (v j)) (Finset.mem_univ i)]
    conv => rhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self,zero_smul,add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · simp only [Function.comp_apply]
    rw [map_add,dualSum hf,map_smul,map_neg,hf]
    simp


variable {I : Finset N} {a : N → ℝ}

lemma centerEval (h : IsFan Δ) (hc : IndexCenter Δ τ w I a)
    (hs : positiveSpan v ∈ Δ) (sub : τ ⊆ positiveSpan v)
    (li : LinearIndependent ℝ (toReal N ∘ v)) (hp : ∀ i, Primitive (v i))
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0)
    {i} (hi : v i ∈ I) : f i (toReal N w) = a (v i) := by
  obtain ⟨_,_,_,_,_,_,eq,mem⟩ := hc
  have rays := (mem _ hs sub).1
  rw [fullRays h.1 li hp] at rays
  rw [eq,map_sum,Finset.sum_eq_single_of_mem (v i) hi,map_smul,hf]
  · simp
  intro u hu ne
  obtain ⟨j,rfl⟩ := rays hu
  have n : j ≠ i := fun e => ne (congrArg v e)
  simp [hf,n]

lemma describe (h : IsFan Δ) (simpΔ : ∀ S ∈ Δ, Simplicial S)
    (hc : IndexCenter Δ τ w I a) (C) :
    C ∈ maximalCones (starSubdivision Δ w) ↔
      (C ∈ maximalCones Δ ∧ toReal N w ∉ C) ∨
      ∃ S ∈ maximalCones Δ, τ ⊆ S ∧ ∃ u ∈ I, C = replacement S w u := by
  rw [maximalStar h (latticeNe h.1 hc.2.1.1)]
  apply or_congr_right
  apply exists_congr
  intro S
  apply and_congr_right
  intro hs
  rw [centers h hc.1 hc.2.2.1 hs.1]
  apply and_congr_right
  intro sub
  obtain ⟨r,v,rfl,li,hp⟩ := normalize h.1 (simpΔ S hs.1)
  obtain ⟨f,hf⟩ := dualFamily li
  have rays := (hc.2.2.2.2.2.2.2 _ hs.1 sub).1
  rw [fullRays h.1 li hp] at rays
  constructor
  · rintro ⟨F,hfct,hn,rfl⟩
    obtain ⟨u,hu,hm⟩ : ∃ u ∈ I, toReal N u ∉ F := by
      by_contra! all
      apply hn
      rw [hc.2.2.2.2.2.2.1]
      have cl := (genPrimal (faceGen ⟨r,v,rfl⟩ hfct.1)).closed
      exact cl.sum _ _ fun j hj => cl.scale (hc.2.2.2.2.2.1 j hj).1.le (all j hj)
    obtain ⟨i,rfl⟩ := rays hu
    have ff := cutFacet h.1 li hp i
    have inc : F ⊆ cut v i := by
      rw [cutEq h.1 li hp hf]
      exact fun x hx => ⟨faceSub hfct.1 hx,faceZero hfct.1 hf hm (Submodule.subset_span hx)⟩
    have eq : F = cut v i := by
      by_contra ne
      have lt := strictDim h.1 (nested h (h.2.1.2.2.1 _ hs.1 _ hfct.1)
        (h.2.1.2.2.1 _ hs.1 _ ff.1) inc) ne
      exact lt.ne (Nat.add_right_cancel (hfct.2.trans ff.2.symm))
    exact ⟨_,hu,congrArg (coneOver w) eq⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := rays hu
    refine ⟨cut v i,cutFacet h.1 li hp i,?_,rfl⟩
    rw [cutEq h.1 li hp hf]
    intro hz
    exact (hc.2.2.2.2.2.1 _ hu).1.ne' ((centerEval h hc hs.1 sub li hp hf hu).symm.trans hz.2)

lemma splitUpdate (v : Fin r → N) (w : N) (i : Fin r) (c : Fin r → ℝ) :
    ∑ j, c j • toReal N (Function.update v i w j) =
      c i • toReal N w + ∑ j, Function.update c i 0 j • toReal N (v j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
  conv => rhs; rhs; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self,zero_smul,zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma replaceEq (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) (w : N) (i) :
    replacement (positiveSpan v) w (v i) = positiveSpan (Function.update v i w) := by
  obtain ⟨f,hf⟩ := dualFamily li
  change coneOver w (cut v i) = _
  rw [cutEq hl li hp hf]
  ext x
  constructor
  · rintro ⟨t,ht,y,⟨⟨c,hc,rfl⟩,hz⟩,rfl⟩
    rw [dualSum hf] at hz
    refine ⟨Function.update c i t,?_,?_⟩
    · intro j
      by_cases e : j = i <;> simp [e,ht,hc]
    rw [splitUpdate,Function.update_self,Function.update_idem,← hz,Function.update_eq_self]
  · rintro ⟨c,hc,rfl⟩
    rw [splitUpdate]
    refine ⟨c i,hc i,_,⟨⟨Function.update c i 0,?_,rfl⟩,?_⟩,rfl⟩
    · intro j
      by_cases e : j = i <;> simp [e,hc]
    rw [dualSum hf,Function.update_self]

lemma updateLI (li : LinearIndependent ℝ (toReal N ∘ v))
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0)
    {i} (hne : f i (toReal N w) ≠ 0) :
    LinearIndependent ℝ (toReal N ∘ Function.update v i w) := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c e j
  simp only [Function.comp_apply,splitUpdate] at e
  have z := congrArg (f i) e
  rw [map_add,map_smul,dualSum hf,Function.update_self,add_zero,map_zero,smul_eq_mul] at z
  have zi := (mul_eq_zero.mp z).resolve_right hne
  rw [← zi,Function.update_eq_self,zi,zero_smul,zero_add] at e
  exact li c e j

/-! ### The determinant comparison in a common lattice -/

lemma sameLattice (hs : positiveSpan (Function.update v i w) ⊆ positiveSpan v)
    (li : LinearIndependent ℝ (toReal N ∘ v))
    (li' : LinearIndependent ℝ (toReal N ∘ Function.update v i w)) :
    spanLattice (positiveSpan (Function.update v i w)) = spanLattice (positiveSpan v) := by
  have eq : Submodule.span ℝ (positiveSpan (Function.update v i w)) =
      Submodule.span ℝ (positiveSpan v) := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (positiveSpan v)) := by
      rw [spanPos]
      exact Module.Finite.of_basis (Module.Basis.span li)
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hs)
    rw [spanPos,spanPos,finrank_span_eq_card li,finrank_span_eq_card li']
  unfold spanLattice
  rw [eq]

lemma indexDet (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) {L : Submodule ℤ N}
    (eq : spanLattice (positiveSpan v) = L) (b : Module.Basis (Fin r) ℤ L)
    (p : N →ₗ[ℤ] L) (fix : ∀ x ∈ L, (p x : N) = x) :
    Toric.multiplicity (positiveSpan v) = (b.det (p ∘ v)).natAbs := by
  have le := raysLe (positiveSpan v)
  rw [fullRays hl li hp,eq] at le
  unfold Toric.multiplicity
  rw [fullRays hl li hp,eq]
  let K := Submodule.span ℤ (Set.range v)
  have sub : K.toAddSubgroup ≤ L.toAddSubgroup := le
  rw [AddSubgroup.relIndex_eq_natAbs_det _ _ sub (Module.Basis.span (intLI li)) b]
  congr 2
  funext j
  apply Subtype.ext
  simp [fix _ (le (Submodule.subset_span (Set.mem_range_self j)))]
  change ((Module.Basis.span (intLI li) j : Submodule.span ℤ (Set.range v)) : N) = v j
  simp


/-- Freeze all columns except the one being replaced. The resulting character
on the ambient lattice extends to a real linear functional, so the new column
can be expanded using its real coefficients. -/
lemma detUpdate {L : Submodule ℤ N} (b : Module.Basis (Fin r) ℤ L)
    (p : N →ₗ[ℤ] L) (hw : toReal N w ∈ positiveSpan v)
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0)
    (i) : (b.det (p ∘ Function.update v i w) : ℝ) =
      f i (toReal N w) * (b.det (p ∘ v) : ℝ) := by
  let m : Character N := (b.det.toMultilinearMap.toLinearMap (p ∘ v) i).comp p
  have val (x) : m x = b.det (Function.update (p ∘ v) i (p x)) := rfl
  have z (j) (ne : j ≠ i) : m (v j) = 0 := by
    rw [val]
    apply b.det.map_eq_zero_of_eq _ _ ne
    rw [Function.update_self,Function.update_of_ne ne]
    rfl
  have mi : m (v i) = b.det (p ∘ v) := by
    rw [val]
    exact congrArg b.det (Function.update_eq_self i (p ∘ v))
  obtain ⟨c,hc,e⟩ := hw
  have eq := congrArg (extendCharacter N m) e
  rw [charEval,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at eq
  · rw [map_smul,charEval,mi,smul_eq_mul,val] at eq
    rw [Function.comp_update,eq,e,dualSum hf]
  · intro j _ ne
    rw [map_smul,charEval,z j ne,Int.cast_zero,smul_zero]

lemma changeIndex (hl : IsLattice N) (li : LinearIndependent ℝ (toReal N ∘ v))
    (hp : ∀ i, Primitive (v i)) (prim : Primitive w)
    (hw : toReal N w ∈ positiveSpan v)
    (hf : ∀ i j, f i (toReal N (v j)) = if j = i then 1 else 0)
    {i} (pos : 0 < f i (toReal N w)) :
    (Toric.multiplicity (replacement (positiveSpan v) w (v i)) : ℝ) =
      f i (toReal N w) * Toric.multiplicity (positiveSpan v) := by
  have li' := updateLI li hf pos.ne'
  have hp' (j) : Primitive (Function.update v i w j) := by
    by_cases e : j = i <;> simp [e,prim,hp]
  have sub : positiveSpan (Function.update v i w) ⊆ positiveSpan v := by
    rw [← replaceEq hl li hp]
    exact overSub ⟨r,v,rfl⟩ hw (faceSub (cutFacet hl li hp i).1)
  have eq := sameLattice sub li li'
  obtain ⟨p,fix⟩ := retract hl (positiveSpan v)
  let := hl.1
  let := hl.2
  let b := Module.finBasisOfFinrankEq ℤ _ (latticeRank hl li)
  rw [replaceEq hl li hp,indexDet hl li' hp' eq b p fix,indexDet hl li hp rfl b p fix]
  have cast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [cast,cast,detUpdate b p hw hf,abs_mul,abs_of_pos pos]

theorem decrease : IndexDropSpec.decrease.{u} := by
  intro N inst Δ h hs bad
  obtain ⟨τ,w,I,a,hc⟩ := chooseCenter h hs (highPeak indices h hs bad)
  refine ⟨w,makeStep indices h hs hc ?_ (describe h hs hc)⟩
  intro S hm hi u hu
  obtain ⟨r,v,rfl,li,hp⟩ := normalize h.1 (hs S hm.1)
  obtain ⟨f,hf⟩ := dualFamily li
  have rays := (hc.2.2.2.2.2.2.2 _ hm.1 hi).1
  rw [fullRays h.1 li hp] at rays
  obtain ⟨i,rfl⟩ := rays hu
  have eq := centerEval h hc hm.1 hi li hp hf hu
  rw [← eq]
  exact changeIndex h.1 li hp hc.2.1 ((centers h hc.1 hc.2.2.1 hm.1).mpr hi)
    hf (eq.symm ▸ (hc.2.2.2.2.2.1 _ hu).1)

theorem terminate : IndexDropSpec.terminate.{u} := terminationFrom indices decrease

end GeoVolumeTwo.IndexDrop
