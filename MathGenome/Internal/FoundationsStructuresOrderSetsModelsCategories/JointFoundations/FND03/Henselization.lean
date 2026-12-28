import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Lifts

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial
open private immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
universe u v w t
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L}
local notation "ρ" => IsLocalRing.residue

private def Simple {R : Type*} [Field R] {V : ValuationSubring R}
    (p : V[X]) (c x : V) : Prop :=
  p.eval x = 0 ∧ ρ V x = ρ V c ∧ ρ V ((derivative p).eval x) ≠ 0

private theorem res_map {f : K →+* L} (h : IsValuedEmbedding A B f) (c : A) :
    ρ B (integralMap h c) = residueMap h (ρ A c) :=
  (IsLocalRing.ResidueField.map_residue (integralMap h) c).symm

private theorem Simple.map {f : K →+* L} (h : IsValuedEmbedding A B f)
    {p : A[X]} {c x : A} (s : Simple p c x) :
    Simple (p.map (integralMap h)) (integralMap h c) (integralMap h x) := by
  unfold Simple
  rw [eval_map_apply, s.1,map_zero,derivative_map,eval_map_apply,
    res_map,res_map,res_map,s.2.1]
  exact ⟨rfl,rfl,(map_ne_zero_iff _ (residueMap h).injective).mpr s.2.2⟩

private theorem Simple.unique {p : A[X]} {c x y : A}
    (s : Simple p c x) (t : Simple p c y) : x = y := by
  apply simple_lift_unique p s.1 t.1 (s.2.1.trans t.2.1.symm)
  rw [derivative_map,eval_map_apply]
  exact s.2.2

private theorem pull_integral {f : K →+* L} (h : IsValuedEmbedding A B f)
    (c : B) (hc : (c : L) ∈ Set.range f) : c ∈ Set.range (integralMap h) := by
  obtain ⟨z,hz⟩ := hc
  exact ⟨⟨z,(h.mem_iff z).mpr (hz.symm ▸ c.property)⟩,Subtype.ext hz⟩

private theorem root_range {f : K →+* L} (h : IsValuedEmbedding A B f)
    (hh : Henselian A) {q : B[X]} {b x : B} (s : Simple q b x)
    (hq : ∀ n, (q.coeff n : L) ∈ Set.range f) (hb : (b : L) ∈ Set.range f) :
    (x : L) ∈ Set.range f := by
  obtain ⟨p,rfl⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts q).mpr
    (fun n => pull_integral h _ (hq n)) : q ∈ lifts (integralMap h))
  obtain ⟨c,rfl⟩ := pull_integral h b hb
  have tr (r : A[X]) :
      (r.map (integralMap h) |>.map (ρ B)).eval (ρ B x) =
      residueMap h ((r.map (ρ A)).eval (ρ A c)) := by
    rw [s.2.1, eval_map_apply,eval_map_apply,res_map,eval_map_apply]
  have hp := tr p
  rw [eval_map_apply,s.1,map_zero] at hp
  have hd := tr (derivative p)
  rw [eval_map_apply,← derivative_map] at hd
  obtain ⟨y,hy,he⟩ := hh p (ρ A c) ((residueMap h).injective (hp.symm.trans (map_zero _).symm))
    (by rw [derivative_map]; intro e; rw [e,map_zero] at hd; exact s.2.2 hd)
  have sy : Simple p c y := by
    refine ⟨he,hy,?_⟩
    rw [← eval_map_apply,hy]
    intro e
    rw [e,map_zero] at hd
    exact s.2.2 hd
  exact ⟨y,congrArg B.subtype ((sy.map h).unique s)⟩

variable [Algebra K L]
private abbrev indV (B : ValuationSubring L) (F : IntermediateField K L) :=
  B.comap (algebraMap F L)

private theorem incl (B : ValuationSubring L) (F : IntermediateField K L) :
    IsValuedEmbedding (indV B F) B (algebraMap F L) := extends_iff_comap.mpr rfl

private theorem closed_of_hens {F : IntermediateField K L} (h : Henselian (indV B F)) :
    simpleRootsOver B F ⊆ F := by
  rintro _ ⟨p,c,x,hp,hc,rfl,s⟩
  obtain ⟨z,hz⟩ := root_range (incl B F) h (q := p) (b := c) (x := x) s
    (fun n => ⟨⟨_,hp n⟩,rfl⟩) ⟨⟨_,hc⟩,rfl⟩
  exact hz ▸ (show algebraMap F L z ∈ F from z.property)

private theorem hens_of_closed (hh : Henselian B) {F : IntermediateField K L}
    (h : simpleRootsOver B F ⊆ F) : Henselian (indV B F) := by
  intro p a ha hd
  obtain ⟨c,rfl⟩ := IsLocalRing.residue_surjective a
  let i := integralMap (incl B F)
  have tr (r : (indV B F)[X]) :
      (r.map i |>.map (ρ B)).eval (ρ B (i c)) =
      residueMap (incl B F) ((r.map (ρ (indV B F))).eval (ρ (indV B F) c)) := by
    rw [eval_map_apply,eval_map_apply,eval_map_apply]
    exact res_map _ _
  rw [derivative_map] at hd
  have d : (derivative ((p.map i).map (ρ B))).eval (ρ B (i c)) ≠ 0 := by
    rw [derivative_map,derivative_map,tr]
    exact (map_ne_zero_iff _ (residueMap (incl B F)).injective).mpr hd
  obtain ⟨x,hx,he⟩ := hh _ _ ((tr p).trans (by rw [ha,map_zero])) d
  have mx : (x : L) ∈ F := by
    apply h
    refine ⟨p.map i,i c,x,fun n => ?_,(c.val).property,rfl,he,hx,?_⟩
    · rw [coeff_map]
      exact (p.coeff n).val.property
    · rw [derivative_map,← hx,eval_map_apply] at d
      exact d
  let y : indV B F := ⟨⟨x,mx⟩,x.property⟩
  have iy : i y = x := rfl
  refine ⟨y,(residueMap (incl B F)).injective ?_,?_⟩
  · rw [← res_map,← res_map]
    exact hx
  · have inj : Function.Injective i := fun _ _ e => Subtype.ext (Subtype.ext (congrArg B.subtype e))
    apply inj
    rw [← eval_map_apply,iy,he,map_zero]

private theorem union_closed {ι : Type*} [Nonempty ι] {F : ι → IntermediateField K L}
    (hd : Directed (· ≤ ·) F)
    (hc : ∀ i, simpleRootsOver B (F i) ⊆ (↑(iSup F) : Set L)) :
    simpleRootsOver B (iSup F) ⊆ (↑(iSup F) : Set L) := by
  have pick (x : L) (hx : x ∈ iSup F) : ∃ i, x ∈ F i := by
    rw [← SetLike.mem_coe, coe_iSup_of_directed hd,Set.mem_iUnion] at hx
    exact hx
  rintro y ⟨p,c,x,hp,hb,e,s⟩
  choose f hf using fun n => pick _ (hp n)
  obtain ⟨i,hi⟩ := hd.finite_le (fun n : p.support => f n)
  obtain ⟨j,hj⟩ := pick _ hb
  obtain ⟨k,hik,hjk⟩ := hd i j
  apply hc k
  refine ⟨p,c,x,fun n => ?_,hjk hj,e,s⟩
  by_cases hn : n ∈ p.support
  · exact hik (hi ⟨n,hn⟩ (hf n))
  · rw [notMem_support_iff.mp hn]
    exact (F k).zero_mem

private def stage (K : Type u) [Field K] [Algebra K L] (B : ValuationSubring L) :
    ℕ → IntermediateField K L
  | 0 => ⊥
  | n+1 => stage K B n ⊔ IntermediateField.adjoin K (simpleRootsOver B (stage K B n))

private theorem stage_le {F : IntermediateField K L} (hc : simpleRootsOver B F ⊆ F) :
    iSup (stage K B) ≤ F := by
  apply iSup_le
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [stage]
    refine sup_le ih (adjoin_le_iff.mpr ?_)
    rintro y ⟨p,c,x,hp,hb,e,s⟩
    exact hc ⟨p,c,x,fun m => ih (hp m),ih hb,e,s⟩

private theorem stage_hens (K : Type u) [Field K] [Algebra K L] (hh : Henselian B) :
    Henselian (indV B (iSup (stage K B))) := by
  have hm : Monotone (stage K B) := monotone_nat_of_le_succ fun n => by
    change stage K B n ≤ stage K B n ⊔ _
    exact le_sup_left
  apply hens_of_closed hh (union_closed hm.directed_le ?_)
  intro n x hx
  apply le_iSup (stage K B) (n+1)
  rw [stage]
  exact (adjoin_le_iff.mp (show IntermediateField.adjoin K (simpleRootsOver B (stage K B n)) ≤ stage K B n ⊔ _ from le_sup_right)) hx


variable {T : Type w} [Field T] {C : ValuationSubring T}
  {D : Type t} [Field D] {V : ValuationSubring D}

private theorem stage_agree {f g : L →+* T} (hf : IsValuedEmbedding B C f)
    (hg : IsValuedEmbedding B C g) (e : ∀ a : K, f (algebraMap K L a) = g (algebraMap K L a))
    (x : (iSup (stage K B) : IntermediateField K L)) : f x = g x := by
  let F : IntermediateField K L := (f.eqLocusField g).toIntermediateField e
  suffices simpleRootsOver B F ⊆ F from stage_le this x.property
  rintro _ ⟨p,c,y,hp,hc,rfl,s⟩
  have ep : p.map (integralMap hf) = p.map (integralMap hg) := by
    ext n
    rw [coeff_map,coeff_map]
    exact hp n
  have ec : integralMap hf c = integralMap hg c := Subtype.ext hc
  have sy : Simple p c y := s
  have sf := sy.map hf
  rw [ep,ec] at sf
  exact congrArg C.subtype (sf.unique (sy.map hg))

private theorem stage_range {f : L →+* T} {j : D →+* T} (hf : IsValuedEmbedding B C f)
    (hj : IsValuedEmbedding V C j) (hh : Henselian V)
    (e : ∀ a : K, f (algebraMap K L a) ∈ Set.range j)
    (x : (iSup (stage K B) : IntermediateField K L)) : f x ∈ Set.range j := by
  let F : IntermediateField K L := (j.fieldRange.comap f).toIntermediateField e
  suffices simpleRootsOver B F ⊆ F from stage_le this x.property
  rintro _ ⟨p,c,y,hp,hc,rfl,s⟩
  have sy : Simple p c y := s
  apply root_range hj hh (sy.map hf) _ hc
  intro n
  rw [coeff_map]
  exact hp n

private theorem closure_hens [IsAlgClosed L] (B : ValuationSubring L) : Henselian B := by
  let : IsAlgClosure L L := ⟨inferInstance,inferInstance⟩
  apply (henselian_iff_unique (L := L) B).mpr
  exact ⟨B,embedding_id B,fun _ h => (extends_iff_comap.mp h)⟩

open private mem_power_iff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

private theorem sep_hens [IsAlgClosure K L] (B : ValuationSubring L) :
    Henselian (indV B (separableClosure K L)) := by
  let S := separableClosure K L
  let : IsAlgClosure S L :=
    ⟨IsAlgClosure.isAlgClosed K,Algebra.IsAlgebraic.tower_top (K := K) S⟩
  apply (henselian_iff_unique (L := L) (indV B S)).mpr
  refine ⟨B,incl B S,fun U hu => ?_⟩
  apply SetLike.ext
  intro x
  let q := ringExpChar S
  have hq : 0 < q := by
    obtain (h | h) := expChar_is_prime_or_one S q
    · exact h.pos
    · simp [h]
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S q x
  have hn : q ^ n ≠ 0 := (pow_pos hq n).ne'
  rw [← mem_power_iff U _ hn, ← mem_power_iff B _ hn,← hy, ← hu.mem_iff]
  rfl


open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

private theorem stage_universal [IsAlgClosure K L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian C)
    {f : K →+* T} (hf : IsValuedEmbedding A C f) :
    let H := iSup (stage K B)
    ∃! g : H →+* T, IsValuedEmbedding (indV B H) C g ∧ g.comp (algebraMap K H) = f := by
  let H := iSup (stage K B)
  let P := AlgebraicClosure T
  let j := algebraMap T P
  obtain ⟨U,hj⟩ := exists_extension C j
  obtain ⟨d,hd,ed⟩ := extend_valued_embedding h (embedding_comp hf hj)
  have hr (x : H) : d x ∈ j.fieldRange :=
    stage_range hd hj hh (K := K) (fun a => ⟨f a,(ed a).symm⟩) x
  let g := j.rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((d.comp (algebraMap H L)).codRestrict j.fieldRange hr)
  have eg (x : H) : j (g x) = d x :=
    j.rangeRestrictFieldEquiv_apply_symm_apply ⟨_,hr x⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x y
    rw [show Divides C (g x) (g y) ↔ _ from hj _ _,eg,eg]
    exact ((incl B H) x y).trans (hd _ _)
  · ext a
    apply j.injective
    rw [RingHom.comp_apply,eg]
    exact ed a
  · rintro k ⟨hk,ek⟩
    have : IsAlgClosure H L :=
      ⟨IsAlgClosure.isAlgClosed K,Algebra.IsAlgebraic.tower_top (K := K) H⟩
    obtain ⟨b,hb,eb⟩ := extend_valued_embedding (incl B H) (embedding_comp hk hj)
    ext x
    apply j.injective
    rw [eg,← show b (x : L) = j (k x) from eb x]
    apply stage_agree hb hd (K := K) _ x
    intro a
    rw [ed]
    exact (eb (algebraMap K H a)).trans (congrArg j (DFunLike.congr_fun ek a))

theorem henselization_exists : Laws.henselization_exists.{u,v,w} := by
  intro K _ L _ _ _ A B h
  let H := iSup (stage K B)
  obtain ⟨M,hm⟩ := maximal_immediate h
  have sub : H ≤ M := stage_le (closed_of_hens (maximal_immediate_henselian h M hm))
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  refine ⟨H,⟨h, inferInstance,restrict_extension h H,stage_hens K (closure_hens B),
    fun _ _ _ hh _ hf => stage_universal h hh hf⟩,?_,?_,M,stage K B,hm,sub,rfl,fun _ => rfl,rfl⟩
  · apply (immediate_criterion h H).mpr
    exact fun x hx => (immediate_criterion h M).mp hm.1 x (sub hx)
  · exact (le_separableClosure_iff K L H).mp (stage_le (closed_of_hens (sep_hens B)))


theorem henselization_le {H N : IntermediateField K L} (hh : Henselian B)
    (h : IsHenselization.{u,v,w} A (indV B H))
    (hn : Henselian (indV B N)) : H ≤ N := by
  have ha : IsValuedEmbedding A B (algebraMap K L) := embedding_comp h.2.1 (incl B H)
  obtain ⟨g,⟨hg,eg⟩,_⟩ := h.extend_unique hn (restrict_extension ha N)
  have e : (algebraMap N L).comp g = algebraMap H L := by
    apply (h.extend_unique hh ha).unique
    · refine ⟨embedding_comp hg (incl B N),?_⟩
      rw [RingHom.comp_assoc,eg]
      rfl
    · exact ⟨incl B H,rfl⟩
  intro x hx
  have eq : (g ⟨x,hx⟩ : L) = x := DFunLike.congr_fun e (⟨x,hx⟩ : H)
  exact eq ▸ (g ⟨x,hx⟩).property

private theorem relative_le {F N : IntermediateField K L} {H : IntermediateField F L}
    (hh : Henselian B)
    (h : IsHenselization.{v,v,w} (indV B F) (indV B H))
    (hn : Henselian (indV B N)) (e : F ≤ N) :
    H.restrictScalars K ≤ N :=
  henselization_le (N := IntermediateField.extendScalars e) hh h hn

private theorem base_le (F : IntermediateField K L) (H : IntermediateField F L) :
    F ≤ H.restrictScalars K := fun x hx => H.algebraMap_mem (⟨x,hx⟩ : F)

theorem henselization_compositum : Laws.henselization_compositum.{u,v,w} := by
  intro K _ L _ _ _ A B H h M
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure M L := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := K) M⟩
  obtain ⟨J,hj,_⟩ := henselization_exists.{v,v,w} (incl B M)
  have hh := closure_hens B
  have low : M ⊔ H ≤ J.restrictScalars K :=
    sup_le (base_le M J) (henselization_le hh h.2 hj.2.2.2.1)
  have hs : Henselian (indV B (M ⊔ H)) := by
    let N := IntermediateField.extendScalars (show H ≤ M ⊔ H from le_sup_right)
    have : Algebra.IsAlgebraic H L := Algebra.IsAlgebraic.tower_top (K := K) H
    exact henselian_algebraic (L := N) h.2.2.2.1 (restrict_extension (incl B H) N)
  have high := relative_le hh hj.2 hs (show M ≤ M ⊔ H from le_sup_left)
  have eq : IntermediateField.extendScalars (show M ≤ M ⊔ H from le_sup_left) = J :=
    le_antisymm low high
  rw [eq]
  exact hj.2



theorem henselization_union : Laws.henselization_union.{u,v,w,t} := by
  intro K _ L _ _ B hh ι _ F hd H U h hu
  let G := fun i => (H i).restrictScalars K
  have mono (i j : ι) (e : F i ≤ F j) : G i ≤ G j :=
    relative_le hh (h i) (h j).2.2.1 (e.trans (base_le _ _))
  have dir : Directed (· ≤ ·) G := by
    intro i j
    obtain ⟨k,hi,hj⟩ := hd i j
    exact ⟨k,mono i k hi,mono j k hj⟩
  have hen : Henselian (indV B (iSup G)) := by
    apply hens_of_closed hh (union_closed dir ?_)
    intro i x hx
    exact le_iSup G i (closed_of_hens (F := G i) (B := B) (h i).2.2.1 hx)
  apply le_antisymm
  · exact relative_le hh hu hen (iSup_le fun i => (base_le (F i) (H i)).trans (le_iSup G i))
  · apply iSup_le
    intro i
    exact relative_le hh (h i) hu.2.2.1 ((le_iSup F i).trans (base_le _ U))

end JointFoundations.FND03.Valued

