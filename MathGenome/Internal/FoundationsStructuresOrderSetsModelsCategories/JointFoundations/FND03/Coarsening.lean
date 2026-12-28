import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coarsening
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AlgebraicValues
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C05_02
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace JointFoundations.FND03.Valued
open JointFoundations.FND07 C05_01 C05_02
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L]
variable {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}

theorem Composite.le (c : Composite A W U) : A ≤ W := fun x hx => ((c x).mp hx).1

private lemma resInv (W : ValuationSubring K) (x : K) (hx : residue W x ≠ 0) :
    x ∈ W ∧ x⁻¹ ∈ W ∧ residue W x⁻¹ = (residue W x)⁻¹ := by
  have a : x ∈ W := by by_contra h; exact hx (residue_nonintegral W _ h)
  have n : x ≠ 0 := by rintro rfl; exact hx (residue_arithmetic W).1
  have e := (residue_ne_zero_iff W x).mp hx
  have b : x⁻¹ ∈ W := by
    by_contra h
    apply ((residue_ne_zero_iff W _).mpr (by rw [value_inv, e, neg_zero]) : residue W x⁻¹ ≠ 0)
    exact residue_nonintegral W _ h
  refine ⟨a,b,eq_inv_of_mul_eq_one_left ?_⟩
  have t : residue W (x⁻¹*x) = residue W x⁻¹ * residue W x :=
    ((residue_arithmetic W).2.2 ⟨_,b⟩ ⟨_,a⟩).2.1
  rw [← t, inv_mul_cancel₀ n, (residue_arithmetic W).2.1]

theorem compose : Laws.compose.{u} := by
  intro K _ W U
  let A : ValuationSubring K := {
    carrier := {x | x ∈ W ∧ residue W x ∈ U}
    zero_mem' := ⟨W.zero_mem, by rw [(residue_arithmetic W).1]; exact U.zero_mem⟩
    one_mem' := ⟨W.one_mem, by rw [(residue_arithmetic W).2.1]; exact U.one_mem⟩
    add_mem' := by
      rintro x y ⟨hx,a⟩ ⟨hy,b⟩
      exact ⟨W.add_mem _ _ hx hy, (((residue_arithmetic W).2.2 ⟨_,hx⟩ ⟨_,hy⟩).1).symm ▸
        U.add_mem _ _ a b⟩
    mul_mem' := by
      rintro x y ⟨hx,a⟩ ⟨hy,b⟩
      exact ⟨W.mul_mem _ _ hx hy, (((residue_arithmetic W).2.2 ⟨_,hx⟩ ⟨_,hy⟩).2.1).symm ▸
        U.mul_mem _ _ a b⟩
    neg_mem' := by
      rintro x ⟨hx,a⟩
      exact ⟨W.neg_mem _ hx, (((residue_arithmetic W).2.2 ⟨_,hx⟩ ⟨_,hx⟩).2.2).symm ▸ U.neg_mem _ a⟩
    mem_or_inv_mem' := by
      intro x
      by_cases a : residue W x = 0
      · rcases W.mem_or_inv_mem x with h|h
        · exact Or.inl ⟨h, a.symm ▸ U.zero_mem⟩
        · have b : residue W x⁻¹ = 0 := by
            by_contra hn
            have t := (resInv W _ hn).2.2
            rw [inv_inv,a] at t
            exact hn (inv_eq_zero.mp t.symm)
          exact Or.inr ⟨h,b.symm ▸ U.zero_mem⟩
      obtain ⟨b,d,e⟩ := resInv W _ a
      exact (U.mem_or_inv_mem _).imp (fun h => ⟨b,h⟩) (fun h => ⟨d,e.symm ▸ h⟩)
  }
  exact ⟨A,fun _ => Iff.rfl,fun B h => ValuationSubring.ext _ _ h⟩

private lemma resLift (W : ValuationSubring K) (y : Residue W) :
    ∃ x : K, x ∈ W ∧ residue W x = y := by
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := W) y
  exact ⟨x,x.property,residue_integral W x⟩

theorem induce : Laws.induce.{u} := by
  intro K _ A W l
  let U : ValuationSubring (Residue W) := {
    toSubring := (A.toSubring.comap W.subtype).map (IsLocalRing.residue W)
    mem_or_inv_mem' := by
      intro y
      obtain ⟨x,hx,rfl⟩ := resLift W y
      by_cases a : residue W x = 0
      · exact Or.inl (a.symm ▸ Subring.zero_mem _)
      rcases A.mem_or_inv_mem x with h|h
      · exact Or.inl ⟨⟨_,hx⟩,h,(residue_integral W _).symm⟩
      · exact Or.inr ⟨⟨_,l h⟩,h,(residue_integral W _).symm.trans (resInv W _ a).2.2⟩
  }
  have c : Composite A W U := by
    intro x
    constructor
    · intro h
      exact ⟨l h,⟨_,l h⟩,h,(residue_integral W _).symm⟩
    rintro ⟨hx,y,hy,e⟩
    have t := (residue_eq_iff W ⟨_,hx⟩ y).mp (e.symm.trans (residue_integral W y).symm)
    have d : x - (y : K) ∈ A := by
      rcases A.mem_or_inv_mem (x-y) with h|h
      · exact h
      by_cases hn : x - (y : K) = 0
      · rw [hn]; exact A.zero_mem
      have j : residue W (x-y) ≠ 0 := by
        have m : x - (y : K) ∈ W := sub_mem hx y.property
        have z : residue W ((x-y)*(x-y)⁻¹) = residue W (x-y) * residue W (x-y)⁻¹ :=
          ((residue_arithmetic W).2.2 ⟨_,m⟩ ⟨_,l h⟩).2.1
        rw [mul_inv_cancel₀ hn,(residue_arithmetic W).2.1] at z
        exact left_ne_zero_of_mul_eq_one z.symm
      exact (t.ne' ((residue_ne_zero_iff W _).mp j)).elim
    exact (sub_add_cancel x (y : K)) ▸ A.add_mem _ _ d hy
  refine ⟨U,c,fun V h => ValuationSubring.ext _ _ ?_⟩
  intro y
  obtain ⟨x,hx,rfl⟩ := resLift W y
  exact (and_iff_right hx).symm.trans ((h x).symm.trans ((c x).trans (and_iff_right hx)))

private lemma projection (l : A ≤ W) :
    ∃ p : Gamma A →+ Gamma W, Function.Surjective p ∧ Monotone p ∧
      ∀ x : Kˣ, p (finiteValue A x) = finiteValue W x := by
  let p : Gamma A →+ Gamma W := AddMonoidHom.mk'
    (fun g => OrderDual.toDual (Additive.ofMul
      (Units.map (A.mapOfLE W l).toMonoidHom (OrderDual.ofDual g).toMul)))
    (fun x y => map_mul (Units.map (A.mapOfLE W l).toMonoidHom)
      (OrderDual.ofDual x).toMul (OrderDual.ofDual y).toMul)
  have e (x : Kˣ) : p (finiteValue A x) = finiteValue W x := Units.ext rfl
  refine ⟨p,?_,?_,e⟩
  · intro g
    obtain ⟨x,rfl⟩ := finiteValue_surjective W g
    exact ⟨_,e x⟩
  · intro g d h
    obtain ⟨x,rfl⟩ := finiteValue_surjective A g
    obtain ⟨y,rfl⟩ := finiteValue_surjective A d
    rw [e,e]
    exact A.monotone_mapOfLE W l (show A.valuation y ≤ A.valuation x from h)

private lemma fvMem (A : ValuationSubring K) (x : Kˣ) :
    (x : K) ∈ A ↔ 0 ≤ finiteValue A x := by
  rw [mem_iff_value_nonneg,value_unit]
  exact WithTop.coe_le_coe

private lemma fvZero (A : ValuationSubring K) (x : Kˣ) :
    finiteValue A x = 0 ↔ residue A x ≠ 0 := by
  rw [residue_ne_zero_iff,value_unit]
  exact WithTop.coe_eq_coe.symm

private lemma lowerRing (A : ValuationSubring K) (D : AddSubgroup (Gamma A)) :
    ∃ W : ValuationSubring K, A ≤ W ∧ ∀ x : Kˣ,
      (x : K) ∈ W ↔ ∃ d ∈ D, d ≤ finiteValue A x := by
  let R : Subring K := {
    carrier := {x | ∃ d ∈ D, (d : WithTop (Gamma A)) ≤ value A x}
    zero_mem' := ⟨0,D.zero_mem,by simp⟩
    one_mem' := ⟨0,D.zero_mem,by simp⟩
    add_mem' := by
      rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      rcases le_total a b with h|h
      · exact ⟨a,ha,(le_min hx ((WithTop.coe_le_coe.mpr h).trans hy)).trans (value_add_ge A _ _)⟩
      · exact ⟨b,hb,(le_min ((WithTop.coe_le_coe.mpr h).trans hx) hy).trans (value_add_ge A _ _)⟩
    mul_mem' := by
      rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      exact ⟨a+b,D.add_mem ha hb,by rw [value_mul,WithTop.coe_add]; exact add_le_add hx hy⟩
    neg_mem' := by
      rintro x ⟨a,ha,hx⟩
      exact ⟨a,ha,by rw [value_neg]; exact hx⟩
  }
  have l : A.toSubring ≤ R := fun x hx => ⟨0,D.zero_mem,(mem_iff_value_nonneg A x).mp hx⟩
  refine ⟨A.ofLE R l,l,fun x => ?_⟩
  change (∃ d ∈ D, (d : WithTop (Gamma A)) ≤ value A x) ↔ _
  simp only [value_unit,WithTop.coe_le_coe]

private lemma fvInv (A : ValuationSubring K) (x : Kˣ) :
    finiteValue A x⁻¹ = -finiteValue A x := map_inv (Units.map A.valuation.toMonoidHom) x

theorem coarsen : Laws.coarsen.{u} := by
  intro K _ A D hc
  obtain ⟨W,l,m⟩ := lowerRing A D
  obtain ⟨p,s,t,e⟩ := projection l
  have k : D = p.ker := by
    ext g
    obtain ⟨x,rfl⟩ := finiteValue_surjective A g
    rw [AddMonoidHom.mem_ker,e,le_antisymm_iff,← neg_nonneg,← fvInv,
      ← fvMem,← fvMem,m,m,fvInv]
    constructor
    · intro h
      exact ⟨⟨_,D.neg_mem h,le_rfl⟩,_,h,le_rfl⟩
    · rintro ⟨⟨a,ha,h⟩,b,hb,j⟩
      exact hc _ _ _ hb (D.neg_mem ha) j (le_neg.mpr h)
  subst D
  let q := QuotientAddGroup.quotientKerEquivOfSurjective p s
  refine ⟨W,l,q,?_,e⟩
  have r : TranslationOrder (fun a b : Gamma A => a ≤ b) :=
    ⟨le_refl,le_trans,le_antisymm,fun g _ _ h => add_le_add_left h g⟩
  have rq : TranslationOrder (fun a b => q a ≤ q b) :=
    ⟨fun _ => le_rfl,le_trans,fun h j => q.injective (le_antisymm h j),
      fun g a b h => by rw [map_add,map_add]; exact add_le_add_left h _⟩
  have eq := (quotientOrder _ _ r le_total hc).2.2.2.2 _ rq (fun _ _ h => t h)
  rw [← eq]
  exact fun _ _ => Iff.rfl

private lemma liftUnit (W : ValuationSubring K) (y : (Residue W)ˣ) :
    ∃ x : Kˣ, residue W x = y := by
  obtain ⟨x,h⟩ := residue_surj W y
  have n : x ≠ 0 := by
    rintro rfl
    exact y.ne_zero (h.symm.trans (residue_arithmetic W).1)
  exact ⟨Units.mk0 x n,h⟩

private lemma unitMul {x z : Kˣ} {y t : (Residue W)ˣ}
    (a : residue W x = y) (b : residue W z = t) :
    residue W (↑(x*z) : K) = (↑(y*t) : Residue W) := by
  have hx := (resInv W x (a.symm ▸ y.ne_zero : residue W x ≠ 0)).1
  have hz := (resInv W z (b.symm ▸ t.ne_zero : residue W z ≠ 0)).1
  exact ((residue_arithmetic W).2.2 ⟨_,hx⟩ ⟨_,hz⟩).2.1.trans (congrArg₂ (· * ·) a b)

private lemma compareUnits (c : Composite A W U) {x z : Kˣ} {y t : (Residue W)ˣ}
    (a : residue W x = y) (b : residue W z = t) :
    finiteValue A x ≤ finiteValue A z ↔ finiteValue U y ≤ finiteValue U t := by
  have r := resInv W _ (show residue W x ≠ 0 by rw [a]; exact y.ne_zero)
  have d : residue W ((z : K) / x) = (t : Residue W) / y := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    simpa using unitMul (t := y⁻¹) (z := x⁻¹) b (by simpa using r.2.2.trans (congrArg Inv.inv a))
  have n : residue W ((z : K) / x) ≠ 0 := by rw [d]; exact div_ne_zero t.ne_zero y.ne_zero
  rw [finiteValue_le_iff,finiteValue_le_iff,divides_iff_div_mem x.ne_zero,
    divides_iff_div_mem y.ne_zero,c,and_iff_right (resInv W _ n).1,d]

theorem compositionValues : Laws.compositionValues.{u} := by
  intro K _ A W U c
  obtain ⟨p,s,t,e⟩ := projection c.le
  have lift (g : Gamma U) :
      ∃ (x : Kˣ) (y : (Residue W)ˣ), residue W x = y ∧ finiteValue U y = g := by
    obtain ⟨y,rfl⟩ := finiteValue_surjective U g
    obtain ⟨x,h⟩ := liftUnit W y
    exact ⟨x,y,h,rfl⟩
  choose x y h k using lift
  let j := fun g => finiteValue A (x g)
  have spec (a : Kˣ) (b : (Residue W)ˣ) (r : residue W a = b) :
      j (finiteValue U b) = finiteValue A a :=
    le_antisymm ((compareUnits c (h _) r).mpr (k _).le)
      ((compareUnits c r (h _)).mpr (k _).ge)
  let i : Gamma U →+ Gamma A := AddMonoidHom.mk' j (by
    intro g d
    have z := spec _ _ (unitMul (h g) (h d))
    rw [finiteValue_mul,k,k,finiteValue_mul] at z
    exact z)
  refine ⟨p,i,s,t,?_,?_,kernelConvex _ _ p (fun _ _ => le_antisymm) (fun _ _ => @t _ _),e,spec⟩
  · intro a b hab
    have cmp (a b) : i a ≤ i b ↔ a ≤ b := by
      change finiteValue A (x a) ≤ finiteValue A (x b) ↔ _
      rw [compareUnits c (h a) (h b),k,k]
    exact lt_of_not_ge (mt (cmp b a).mp hab.not_ge)
  · ext g
    constructor
    · rintro ⟨a,rfl⟩
      change p (finiteValue A (x a)) = 0
      rw [e,fvZero,h]
      exact (y a).ne_zero
    · obtain ⟨a,rfl⟩ := finiteValue_surjective A g
      rw [AddMonoidHom.mem_ker,e,fvZero]
      intro n
      exact ⟨_,spec a (Units.mk0 _ n) rfl⟩

variable {B T : ValuationSubring L} {V : ValuationSubring (Residue T)} {f : K →+* L}

private lemma embMem (m : ∀ x, x ∈ A ↔ f x ∈ B) : IsValuedEmbedding A B f :=
  extends_iff_comap.mpr (SetLike.ext fun x => (m x).symm)

private lemma coarseLift (c : Composite A W U) (h : IsValuedEmbedding A B f) :
    ∃ T : ValuationSubring L, B ≤ T ∧ IsValuedEmbedding W T f := by
  obtain ⟨p,_,t,e⟩ := projection c.le
  obtain ⟨T,l,m⟩ := lowerRing B (p.ker.map (valueHom h))
  refine ⟨T,l,embMem fun x => ?_⟩
  by_cases n : x = 0
  · subst x
    simp [W.zero_mem,T.zero_mem]
  let y := Units.mk0 x n
  change (y : K) ∈ W ↔ (Units.map f.toMonoidHom y : Lˣ).val ∈ T
  rw [fvMem,← e,m,← valueMap_finiteValue h]
  constructor
  · intro a
    rcases le_total 0 (finiteValue A y) with b|b
    · exact ⟨_,⟨0,p.ker.zero_mem,rfl⟩,(valueMap_le_iff h _ _).mpr b⟩
    · exact ⟨_,⟨finiteValue A y,le_antisymm ((t b).trans_eq (map_zero p)) a,rfl⟩,le_rfl⟩
  · rintro ⟨_,⟨g,hg,rfl⟩,b⟩
    exact (show p g = 0 from hg) ▸ t ((valueMap_le_iff h g _).mp b)

private lemma refineLift (c : Composite A W U) (d : Composite B T V)
    (a : IsValuedEmbedding W T f) :
    IsValuedEmbedding A B f ↔ IsValuedEmbedding U V (residueMap a) := by
  constructor
  · intro h
    apply embMem
    intro y
    obtain ⟨x,hx,rfl⟩ := resLift W y
    rw [residueMap_residue]
    have e := h.mem_iff x
    rwa [c,d,and_iff_right hx,and_iff_right ((a.mem_iff x).mp hx)] at e
  · intro h
    apply embMem
    intro x
    rw [c,d,a.mem_iff,h.mem_iff,residueMap_residue]

private lemma vh (h : IsValuedEmbedding A B f) (x : Kˣ) :
    valueHom h (finiteValue A x) = finiteValue B (Units.map f.toMonoidHom x) :=
  valueMap_finiteValue h x

private lemma square (h : IsValuedEmbedding A B f) (a : IsValuedEmbedding W T f)
    {p : Gamma A →+ Gamma W} {q : Gamma B →+ Gamma T}
    (e : ∀ x, p (finiteValue A x) = finiteValue W x)
    (d : ∀ x, q (finiteValue B x) = finiteValue T x) (g : Gamma A) :
    q (valueHom h g) = valueHom a (p g) := by
  obtain ⟨x,rfl⟩ := finiteValue_surjective A g
  rw [vh,d,e,vh]

variable [Algebra K L]

private lemma saturation [Algebra.IsAlgebraic K L]
    (c : Composite A W U) (h : IsValuedEmbedding A B (algebraMap K L))
    (s : Stages W U (algebraMap K L)) (d : Composite B s.coarse s.induced) (x : Lˣ) :
    finiteValue s.coarse x = 0 ↔
        ∃ n : ℕ, 0 < n ∧ ∃ y : Kˣ, finiteValue W y = 0 ∧
          n • finiteValue B x = valueMap h (finiteValue A y) := by
  obtain ⟨p,_,_,e⟩ := projection c.le
  obtain ⟨q,_,_,j⟩ := projection d.le
  have eq (n : ℕ) (y : Kˣ) (a : n • finiteValue B x = valueMap h (finiteValue A y)) :
      n • finiteValue s.coarse x = valueHom s.first (finiteValue W y) := by
    change n • finiteValue B x = valueHom h (finiteValue A y) at a
    rw [← j,← map_nsmul,a,square h s.first e j,e]
  constructor
  · intro z
    obtain ⟨n,hn,g,b⟩ := value_torsion h (finiteValue B x)
    obtain ⟨y,rfl⟩ := finiteValue_surjective A g
    refine ⟨n,hn,y,?_,b⟩
    have r := eq n y b
    rw [z,nsmul_zero] at r
    exact (side_embeddings s.first).1 (r.symm.trans (map_zero (valueHom s.first)).symm)
  · rintro ⟨n,hn,y,z,b⟩
    have r := eq n y b
    rw [z,map_zero] at r
    exact (nsmul_right_inj hn.ne').mp (r.trans (smul_zero n).symm)

theorem prolongations : Laws.prolongations.{u,v} := by
  intro K _ L _ _ _ A W U c
  refine ⟨?_,?_,fun h s d => saturation c h s d⟩
  · intro B h
    obtain ⟨T,l,a⟩ := coarseLift c h
    obtain ⟨V,d,uniq⟩ := induce B T l
    let s : Stages W U (algebraMap K L) := ⟨T,a,V,(refineLift c d a).mp h⟩
    refine ⟨s,d,fun r b => ?_⟩
    have eq : r.coarse = T := by
      apply ValuationSubring.unitGroup_injective
      ext x
      have u (R : ValuationSubring L) : x ∈ R.unitGroup ↔ finiteValue R x = 0 :=
        ⟨fun hx => Units.ext hx,fun hx => congrArg
          (fun g : Gamma R => ((OrderDual.ofDual g).toMul : R.ValueGroup)) hx⟩
      rw [u,u]
      exact (saturation c h r b x).trans (saturation c h s d x).symm
    cases r with
    | mk R i Z k =>
      change R = T at eq
      subst R
      have z := uniq Z b
      subst Z
      rfl
  · intro s
    obtain ⟨B,d,uniq⟩ := compose s.coarse s.induced
    exact ⟨B,⟨(refineLift c d s.first).mpr s.second,d⟩,fun R b => uniq R b.2⟩

private lemma indexFactors {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
    (D : AddSubgroup G) (q : G →+ H) (j : J →+ G) (s : Function.Surjective q)
    (k : j.range = q.ker) :
    D.index = (D.map q).index * (D.comap j).index := by
  rw [← AddSubgroup.index_comap_of_surjective (D.map q) s,AddSubgroup.comap_map_eq,
    AddSubgroup.index_comap,k,mul_comm,← AddSubgroup.relIndex_sup_left q.ker D]
  exact (AddSubgroup.relIndex_mul_index le_sup_left).symm

theorem compositionIndex : Laws.compositionIndex.{u,v} := by
  intro K _ L _ _ _ A W U B h s c d
  obtain ⟨p,i,ps,_,_,ik,_,pe,ie⟩ := compositionValues c
  obtain ⟨q,j,qs,_,jm,jk,_,qe,je⟩ := compositionValues d
  have sq := square h s.first pe qe
  have inj : Function.Injective (valueHom s.first) := (side_embeddings s.first).1
  have im : (valueHom h).range.map q = (valueHom s.first).range := by
    ext g
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,(sq a).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := ps a
      exact ⟨_,⟨b,rfl⟩,sq b⟩
  have comm (g : Gamma U) : j (valueHom s.second g) = valueHom h (i g) := by
    obtain ⟨y,rfl⟩ := finiteValue_surjective U g
    obtain ⟨x,a⟩ := liftUnit W y
    rw [vh,ie x y a,vh]
    apply je
    exact (residueMap_residue s.first x).symm.trans (congrArg (residueMap s.first) a)
  have pre : (valueHom h).range.comap j = (valueHom s.second).range := by
    ext g
    constructor
    · rintro ⟨a,ha⟩
      change valueHom h a = j g at ha
      have z : a ∈ i.range := by
        rw [ik,AddMonoidHom.mem_ker]
        apply inj
        rw [← sq,ha,map_zero]
        exact (show j g ∈ q.ker by rw [← jk]; exact ⟨g,rfl⟩)
      obtain ⟨b,rfl⟩ := z
      exact ⟨b,jm.injective ((comm b).trans ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,(comm a).symm⟩
  have eq := indexFactors (valueHom h).range q j qs jk
  rw [im,pre] at eq
  exact eq

end JointFoundations.FND03.Valued
