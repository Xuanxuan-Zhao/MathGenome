import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CoverObstructionUnderAbsorption
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BridgePaths
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.WitnessAtCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorptionInPrimeSpaces

open UniversalAlgebra
open scoped BigOperators Classical

namespace TopicsUA.CSP

universe s u v w

private theorem sameColumn_iff_rows {X : Type v} {D : X → Type u}
    (T : Table D) (i : T.scope) (a b : D i.val) :
    T.sameColumnSpec i a b ↔
      ∃ r ∈ T.rows, ∃ q ∈ T.rows, r i = a ∧ q i = b ∧ ∀ j ≠ i, r j = q j := by
  constructor
  · rintro ⟨c, ⟨r, hr, ha, hrc⟩, q, hq, hb, hqc⟩
    exact ⟨r, hr, q, hq, ha, hb, fun j hj => (hrc ⟨j, hj⟩).trans (hqc ⟨j, hj⟩).symm⟩
  · rintro ⟨r, hr, q, hq, ha, hb, h⟩
    exact ⟨fun j => q j.val, ⟨r, hr, ha, fun j => h j.val j.property⟩, q, hq, hb, fun _ => rfl⟩

section Copy

variable {X : Type v} {Y : Type w} {D : X → Type u} {parent : Y → X}
  {T : Table D} {Q : Table (fun y => D (parent y))}
  {h : ∀ i : Q.scope, parent i.val ∈ T.scope}
  (hb : Function.Bijective (fun i : Q.scope => (⟨parent i.val, h i⟩ : T.scope)))
  (hr : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow parent h r ∈ Q.rows)

private noncomputable def copyRowEquiv :
    ScopeTuple D T.scope ≃ ScopeTuple (fun y => D (parent y)) Q.scope :=
  (Equiv.piCongrLeft (fun i : T.scope => D i.val) (Equiv.ofBijective _ hb)).symm

include hb hr in
private theorem copied_table_critical {S : UniversalAlgebra.Signature.{s}}
    (A : ∀ x, Algebra S (D x)) (hc : T.CriticalSpec A) :
    Q.CriticalSpec (fun y => A (parent y)) := by
  let e := copyRowEquiv hb
  have he (r : ScopeTuple D T.scope) : r ∈ T.rows ↔ e r ∈ Q.rows := hr r
  have liftClosure {R : Set (ScopeTuple (fun y => D (parent y)) Q.scope)}
      (hR : (Table.mk Q.scope R).CompatibleSpec (fun y => A (parent y))) :
      (Table.mk T.scope (e ⁻¹' R)).CompatibleSpec A :=
    fun σ a ha => hR σ (fun j => e (a j)) ha
  refine ⟨?_, ?_, ?_⟩
  · intro σ a ha
    choose b hab using fun j => e.surjective (a j)
    have hbmem : ∀ j, b j ∈ T.rows := fun j => (he _).mpr (hab j ▸ ha j)
    have hout := (he _).mp (hc.1 σ b hbmem)
    change (fun i : Q.scope => (A (parent i.val)).op σ (fun j => e (b j) i)) ∈ Q.rows at hout
    exact (funext hab : (fun j => e (b j)) = a) ▸ hout
  · intro hfull
    exact hc.2.1 (Set.eq_univ_of_forall fun r => (he r).mpr (hfull.symm ▸ Set.mem_univ _))
  · intro hweak
    apply hc.2.2
    ext r
    refine ⟨fun hm R hR => hR.1.le hm, fun hm => (he r).mpr ?_⟩
    rw [hweak]
    intro R hR
    apply hm (e ⁻¹' R)
    refine ⟨Set.ssubset_iff_exists.mpr ⟨fun q hq => hR.1.le ((he q).mp hq), ?_⟩,
      liftClosure hR.2⟩
    obtain ⟨q, hq, hnot⟩ := Set.exists_of_ssubset hR.1
    obtain ⟨r', rfl⟩ := e.surjective q
    exact ⟨r', hq, fun hm' => hnot ((he r').mp hm')⟩

include hb hr in
private theorem copied_table_sameColumn (i : Q.scope) (a b : D (parent i.val)) :
    Q.sameColumnSpec i a b ↔ T.sameColumnSpec ⟨parent i.val, h i⟩ a b := by
  rw [sameColumn_iff_rows, sameColumn_iff_rows]
  let e := copyRowEquiv hb
  have he (r : ScopeTuple D T.scope) : r ∈ T.rows ↔ e r ∈ Q.rows := hr r
  constructor
  · rintro ⟨r, hr', q, hq', ha, hbb, hcol⟩
    obtain ⟨r', rfl⟩ := e.surjective r
    obtain ⟨q', rfl⟩ := e.surjective q
    refine ⟨r', (he _).mpr hr', q', (he _).mpr hq', ha, hbb, ?_⟩
    intro j hj
    obtain ⟨j', rfl⟩ := hb.surjective j
    exact hcol j' (fun hj' => hj (congrArg (fun l : Q.scope => (⟨parent l.val, h l⟩ : T.scope)) hj'))
  · rintro ⟨r, hr', q, hq', ha, hbb, hcol⟩
    exact ⟨e r, (he _).mp hr', e q, (he _).mp hq', ha, hbb,
      fun j hj => hcol _ (fun hh => hj (hb.injective hh))⟩

end Copy

/-- A binary special WNU has no full-diagonal self-bridge. -/
private theorem no_binary_fullDiagonal {A : Type u} (f : (Fin 2 → A) → A)
    (hw : IsSpecialWNU f) (σ : Congruence (oneOperationAlgebra f))
    (R : Set ((A × A) × (A × A))) (hR : Bridges.IsBridge σ σ R)
    (hdiag : Bridges.HasFullDiagonal R) : False := by
  obtain ⟨hN, _, _, hpair, _, _⟩ := Bridges.normalizeRight hR
  let N := Bridges.commonRight R
  have hfull : Bridges.HasFullDiagonal N := hdiag.commonRight
  have hcross (a b : A) : ((a, a), (b, b)) ∈ N := by
    have hp : (a, b) ∈ Bridges.Spec.diagonal N := by
      rw [hfull]
      exact Set.mem_univ _
    exact hp
  obtain ⟨⟨a, b⟩, hab, hnot⟩ := Set.exists_of_ssubset hR.2.2.2.2.1
  let m (x y : A) := f ![x, y]
  have hone0 (x y : A) : oneException (0 : Fin 2) x y = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  have hone1 (x y : A) : oneException (1 : Fin 2) x y = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  have hcomm (x y : A) : m x y = m y x := by
    simpa only [m, hone0, hone1] using hw.1.2.2 x y 1 0
  have hidem (x : A) : m x x = x := by
    have he : (![x, x] : Fin 2 → A) = fun _ => x := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg f he).trans (hw.1.2.1.2 x)
  have hspecial (x y : A) : m x (m x y) = m x y := by
    simpa only [m, hone1] using hw.2 1 x y
  have hop (a b c d e g i j : A) (h₁ : ((a, b), (c, d)) ∈ N)
      (h₂ : ((e, g), (i, j)) ∈ N) :
      ((m a e, m b g), (m c i, m d j)) ∈ N := by
    have h := hN.2.2.1 () ![((a, b), (c, d)), ((e, g), (i, j))]
      (by intro t; fin_cases t; exact h₁; exact h₂)
    have he : (((oneOperationAlgebra f).prod (oneOperationAlgebra f)).prod
        ((oneOperationAlgebra f).prod (oneOperationAlgebra f))).op ()
        ![((a, b), (c, d)), ((e, g), (i, j))] =
        ((m a e, m b g), (m c i, m d j)) := by
      apply Prod.ext <;> apply Prod.ext
      all_goals
        change f _ = f _
        congr 1
        funext k
        fin_cases k <;> rfl
    rw [he] at h
    exact h
  have hmid : ((a, m a b), (m a b, b)) ∈ N := by
    simpa only [hidem, hcomm b a] using hop _ _ _ _ _ _ _ _ (hpair _ hab) (hcross a b)
  have ha : σ a (m a b) := by
    apply (hN.2.2.2.2.2.2 (a, m a b) (m a b, m a b) ?_).mpr (σ.toSetoid.refl' _)
    simpa only [hidem, hcomm (m a b) a, hcomm b a, hspecial] using
      hop _ _ _ _ _ _ _ _ (hcross a a) hmid
  have hb : σ (m a b) b := by
    apply (hN.2.2.2.2.2.2 (m a b, m a b) (m a b, b) ?_).mp (σ.toSetoid.refl' _)
    have hs := hspecial b a
    rw [hcomm b a] at hs
    simpa only [hidem, hcomm b a, hs] using
      hop _ _ _ _ _ _ _ _ (hcross b b) hmid
  exact hnot (σ.toSetoid.trans' ha hb)

/-- Apply an absorbing term to preimages of the arguments, taken in the cap at
every slot except the possible exception. -/
private theorem image_coordinate_absorbs
    {S : UniversalAlgebra.Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra S A} {N : Algebra S B} {L : Algebra S C}
    (out : Hom M N) (hout : Function.Surjective out) (coord : Hom M L)
    (cap : Set C) (hc : AbsorptionSpec.absorbs L cap) (hne : (coord ⁻¹' cap).Nonempty) :
    AbsorptionSpec.absorbs N (out '' (coord ⁻¹' cap)) := by
  obtain ⟨hclosed, _, k, t, hpos, hterm⟩ := hc
  refine ⟨out.isSubuniverse_image (coord.isSubuniverse_preimage hclosed), hne.image _,
    k, t, hpos, ?_⟩
  intro i a ha
  classical
  choose b hb using fun j => hout (a j)
  choose c hc hca using fun j : {j : Fin k // j ≠ i} => ha j.val j.property
  let args (j : Fin k) := if h : j = i then b j else c ⟨j, h⟩
  have hargs (j : Fin k) : out (args j) = a j := by
    by_cases h : j = i
    · simpa [args, h] using hb j
    · simpa [args, h] using hca ⟨j, h⟩
  refine ⟨t.eval M args, ?_, ?_⟩
  · change coord (t.eval M args) ∈ cap
    rw [coord.map_eval]
    exact hterm i _ (fun j hj => by simpa [args, hj] using hc ⟨j, hj⟩)
  · exact (out.map_eval args t).trans (congrArg (fun b => t.eval N b) (funext hargs))

private theorem sum_isWNU {p n : ℕ} (hn : 2 ≤ n) (hd : p ∣ n - 1) :
    IsWNU (fun a : Fin n → ZMod p => ∑ i, a i) := by
  have hn0 : ((n - 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (n - 1) p).mpr hd
  have hex (i : Fin n) (x y : ZMod p) : (∑ j, oneException i x y j) = y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i, oneException i x y j = x := by
      intro j hj
      simp [oneException, Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl h]
    simp only [oneException, ite_true, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hn0, zero_mul, add_zero]
  refine ⟨hn, ⟨by omega, ?_⟩, fun x y i j => (hex i x y).trans (hex j x y).symm⟩
  intro x
  simpa [oneException] using hex ⟨0, by omega⟩ x x

section CapProjection

variable {X : Type v} {D : X → Type u} [Finite X] {B : Type w} {n p : ℕ}
  {A : ∀ x, Algebra (oneOperationSignature n) (D x)} {M : Algebra (oneOperationSignature n) B}

private theorem fieldProjection_eq_of_caps [Fact p.Prime]
    (hn : 2 ≤ n) (hd : p ∣ n - 1)
    (out : Hom M (oneOperationAlgebra (fun t : Fin n → ZMod p => ∑ i, t i)))
    (coord : ∀ x, Hom M (A x)) (R : Set B) (hR : IsSubuniverse M R)
    (U V : ∀ x, Set (D x)) (hU : ∀ x, IsSubuniverse (A x) (U x))
    (hV : ∀ x, IsSubuniverse (A x) (V x)) (hVU : ∀ x, V x ⊆ U x)
    (habs : ∀ x, AbsorptionSpec.absorbs (hU x).algebra (Subtype.val ⁻¹' V x))
    (hne : ∃ b ∈ R, ∀ x, coord x b ∈ V x) :
    out '' {b ∈ R | ∀ x, coord x b ∈ U x} =
      out '' {b ∈ R | ∀ x, coord x b ∈ V x} := by
  classical
  let _ := Fintype.ofFinite X
  let stage (s : Finset X) : Set B :=
    {b ∈ R | ∀ x, coord x b ∈ (if x ∈ s then V x else U x)}
  have hclosed (s : Finset X) : IsSubuniverse M (stage s) := by
    intro σ a ha
    refine ⟨hR σ a (fun i => (ha i).1), ?_⟩
    intro x
    rw [(coord x).map_op]
    by_cases hx : x ∈ s
    · simpa only [ite_eq_left hx] using
        hV x σ (fun i => coord x (a i)) (fun i => by simpa [hx] using (ha i).2 x)
    · simpa only [ite_eq_right hx] using
        hU x σ (fun i => coord x (a i)) (fun i => by simpa [hx] using (ha i).2 x)
  obtain ⟨b₀, hb₀, hb₀V⟩ := hne
  have hb₀stage (s : Finset X) : b₀ ∈ stage s := by
    refine ⟨hb₀, fun x => ?_⟩
    by_cases hx : x ∈ s
    · simpa [hx] using hb₀V x
    · simpa [hx] using hVU x (hb₀V x)
  have hstep (s : Finset X) (x : X) (hx : x ∉ s) :
      out '' stage s = out '' stage (insert x s) := by
    let P := out '' stage s
    have hP := out.isSubuniverse_image (hclosed s)
    let target : Hom (hclosed s).algebra hP.algebra :=
      ⟨fun b => ⟨out b.val, ⟨b.val, b.property, rfl⟩⟩,
        fun σ a => Subtype.ext (out.map_op σ (fun i => (a i).val))⟩
    have htarget : Function.Surjective target := by
      rintro ⟨z, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    let capMap : Hom (hclosed s).algebra (hU x).algebra :=
      ⟨fun b => ⟨coord x b.val, by simpa [hx] using b.property.2 x⟩,
        fun σ a => Subtype.ext ((coord x).map_op σ (fun i => (a i).val))⟩
    have hpre : (capMap ⁻¹' (Subtype.val ⁻¹' V x)).Nonempty :=
      ⟨⟨b₀, hb₀stage s⟩, hb₀V x⟩
    have hab := image_coordinate_absorbs target htarget capMap _ (habs x) hpre
    have heq := PrimeSpaceAbsorption.no_proper_absorber (p := p)
      (fun t : Fin n → ZMod p => ∑ i, t i) (sum_isWNU hn hd)
      PrimeSpaceAbsorption.sum_preservesEqualDifferences hP _ hab
    apply Set.Subset.antisymm
    · intro z hz
      have hz' : (⟨z, hz⟩ : P) ∈ target '' (capMap ⁻¹' (Subtype.val ⁻¹' V x)) :=
        heq.symm ▸ Set.mem_univ _
      obtain ⟨b, hb, he⟩ := hz'
      refine ⟨b.val, ⟨b.property.1, fun y => ?_⟩, congrArg Subtype.val he⟩
      by_cases hy : y = x
      · subst y
        have hb' : coord x b.val ∈ V x := hb
        simpa only [Finset.mem_insert_self, ite_true] using hb'
      · simpa only [Finset.mem_insert, hy, false_or] using b.property.2 y
    · rintro z ⟨b, hb, rfl⟩
      refine ⟨b, ⟨hb.1, fun y => ?_⟩, rfl⟩
      by_cases hy : y = x
      · subst y
        have hy' : coord x b ∈ V x := by
          simpa only [Finset.mem_insert_self, ite_true] using hb.2 x
        simpa only [hx, ite_false] using hVU x hy'
      · simpa only [Finset.mem_insert, hy, false_or] using hb.2 y
  have induction_step (s : Finset X) : out '' stage ∅ = out '' stage s := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => exact ih.trans (hstep s x hx)
  simpa [stage] using induction_step Finset.univ

end CapProjection

open Strong.StepsSpec in
private theorem cap_data {X : Type v} {D : X → Type u} [∀ x, Finite (D x)]
    {n : ℕ} (f : DomainOperations D n) (U V : ∀ x, Set (D x))
    (h : (∀ x, isWeakStep (M := WalksSpec.domainAlgebras f x) () .BA (V x) (U x)) ∨
      (∀ x, isWeakStep (M := WalksSpec.domainAlgebras f x) () .C (V x) (U x))) :
    ∃ hU : ∀ x, IsSubuniverse (WalksSpec.domainAlgebras f x) (U x),
      (∀ x, IsSubuniverse (WalksSpec.domainAlgebras f x) (V x)) ∧
      (∀ x, V x ⊆ U x) ∧
      (∀ x, AbsorptionSpec.absorbs (hU x).algebra (Subtype.val ⁻¹' V x)) := by
  have equalCap (x : X) (he : V x = U x)
      (hB : nonemptySubalgebra (WalksSpec.domainAlgebras f x) (U x)) :
      ∃ hU : IsSubuniverse (WalksSpec.domainAlgebras f x) (U x),
        IsSubuniverse (WalksSpec.domainAlgebras f x) (V x) ∧ V x ⊆ U x ∧
          AbsorptionSpec.absorbs hU.algebra (Subtype.val ⁻¹' V x) := by
    have : Nonempty (U x) := hB.2.to_subtype
    have hfull : (Subtype.val ⁻¹' V x : Set (U x)) = Set.univ :=
      Set.eq_univ_of_forall (fun b => he.symm ▸ b.property)
    exact ⟨hB.1, he.symm ▸ hB.1, he.le, hfull.symm ▸ absorbs_univ hB.1.algebra⟩
  have hc (x : X) : ∃ hU : IsSubuniverse (WalksSpec.domainAlgebras f x) (U x),
      IsSubuniverse (WalksSpec.domainAlgebras f x) (V x) ∧ V x ⊆ U x ∧
        AbsorptionSpec.absorbs hU.algebra (Subtype.val ⁻¹' V x) := by
    rcases h with h | h
    · rcases h x with ⟨he, _, hB⟩ | ⟨_, ⟨⟨hV, _⟩, _⟩, hU, hle, hba⟩
      · exact equalCap x he hB
      · obtain ⟨hc, hne, t, ht⟩ := hba
        exact ⟨hU, hV, hle, hc, hne, 2, t, ht⟩
    · rcases h x with ⟨he, _, hB⟩ | ⟨_, ⟨⟨hV, hne⟩, _⟩, hU, hle, hcenter⟩
      · exact equalCap x he hB
      · have hC : IsOneOperationCenter (hU.algebra.op ()) (Subtype.val ⁻¹' V x) := hcenter
        obtain ⟨b, hb⟩ := hne
        exact ⟨hU, hV, hle, hC.absorbs ⟨⟨b, hle hb⟩, hb⟩⟩
  choose hU hV hle hab using hc
  exact ⟨hU, hV, hle, hab⟩

section SplitCoordinate

variable {X : Type v} {D : X → Type u} {n : ℕ}
  {f : DomainOperations D n} {J : TableInstance D} {k : J.Index}

private theorem row_update_mem {T : Table D} {i : T.scope}
    (hrect : T.RectangularAtSpec i) {a : ScopeTuple D T.scope} (ha : a ∈ T.rows)
    {b : D i.val} (hb : T.sameColumnSpec i b (a i)) :
    Function.update a i b ∈ T.rows := by
  classical
  have hcol : (fun j : {j : T.scope // j ≠ i} => a j.val) ∈ T.rowSpec i (a i) :=
    ⟨a, ha, rfl, fun _ => rfl⟩
  rw [← hrect hb] at hcol
  obtain ⟨r, hr, hi, hj⟩ := hcol
  have he : r = Function.update a i b := by
    funext j
    by_cases h : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hj ⟨j, h⟩
  exact he ▸ hr

private theorem copy_update_mem {Y : Type w} {parent : Y → X}
    {T : Table D} {Q : Table (fun y => D (parent y))}
    {h : ∀ i : Q.scope, parent i.val ∈ T.scope}
    (hb : Function.Injective (fun i : Q.scope => (⟨parent i.val, h i⟩ : T.scope)))
    (hr : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow parent h r ∈ Q.rows)
    (j : Q.scope) (hrect : Q.RectangularAtSpec j)
    (a : ScopeTuple D T.scope) (ha : a ∈ T.rows)
    (b : D (parent j.val))
    (hcol : Q.sameColumnSpec j b (a ⟨parent j.val, h j⟩)) :
    Function.update a ⟨parent j.val, h j⟩ b ∈ T.rows := by
  classical
  apply (hr _).mpr
  have hmem := row_update_mem hrect ((hr _).mp ha) hcol
  have he :
      ExpandedCoverSpec.copyRow parent h (Function.update a ⟨parent j.val, h j⟩ b) =
        Function.update (ExpandedCoverSpec.copyRow parent h a) j b := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [ExpandedCoverSpec.copyRow]
    · have hne : (⟨parent l.val, h l⟩ : T.scope) ≠ ⟨parent j.val, h j⟩ :=
        fun e => hl (hb e)
      simp [ExpandedCoverSpec.copyRow, Function.update_of_ne hl, Function.update_of_ne hne]
  rw [he]
  exact hmem

private theorem obstruction_of_prime_witness [Finite X] [∀ x, Finite (D x)]
    (i : (J.table k).scope) (U V : ∀ x, Set (D x)) {p : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hd : p ∣ n - 1)
    (hc : J.Compatible (WalksSpec.domainAlgebras f))
    (hsub : (J.table k).Subdirect)
    (hcrucial : J.CrucialTable (WalksSpec.domainAlgebras f) V k)
    (σ : Congruence (oneOperationAlgebra (f i.val)))
    (hrow : (J.table k).IsRowCongruence (WalksSpec.domainAlgebras f) i σ)
    (hsat : ∀ r ∈ (J.table k).rows, ∀ b, σ b (r i) → Function.update r i b ∈ (J.table k).rows)
    (Z : Set ((D i.val × D i.val) × ZMod p))
    (hZ : AbsorptionSpec.compatible
      ((oneOperationAlgebra (f i.val)).prod (oneOperationAlgebra (f i.val)))
      (oneOperationAlgebra (fun t : Fin n → ZMod p => ∑ j, t j)) Z)
    (hstrict : Bridges.Spec.congruenceGraph σ ⊂ Bridges.Spec.leftProjection Z)
    (hzero : ∀ a b t, ((a, b), t) ∈ Z → (σ a b ↔ t = 0))
    (hU : ∀ x, IsSubuniverse (WalksSpec.domainAlgebras f x) (U x))
    (hV : ∀ x, IsSubuniverse (WalksSpec.domainAlgebras f x) (V x))
    (hVU : ∀ x, V x ⊆ U x)
    (habs : ∀ x, AbsorptionSpec.absorbs (hU x).algebra (Subtype.val ⁻¹' V x)) :
    ¬ (J.cap U).Solvable := by
  classical
  let A := WalksSpec.domainAlgebras f
  let T := J.table k
  let F := oneOperationAlgebra (fun t : Fin n → ZMod p => ∑ j, t j)
  have diag (a : D i.val) : ((a, a), 0) ∈ Z := by
    have hdg : (a, a) ∈ Bridges.Spec.congruenceGraph σ := σ.toSetoid.refl' a
    obtain ⟨q, hq⟩ := Bridges.mem_leftProjection.mp (hstrict.le hdg)
    rwa [← (hzero _ _ _ hq).mp (σ.toSetoid.refl' a)]
  have update_op (a : Fin n → ScopeTuple D T.scope) (b : Fin n → D i.val) :
      Function.update (fun j => f j.val (fun l => a l j)) i (f i.val b) =
        (fun j : T.scope => f j.val (fun l => Function.update (a l) i (b l) j)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  let W : Set (ScopeTuple D T.scope) :=
    {r | ∃ b z, Function.update r i b ∈ T.rows ∧ ((r i, b), z) ∈ Z}
  have hW : T.StrictWeakening A W := by
    refine ⟨Set.ssubset_iff_exists.mpr ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      exact ⟨r i, 0, by simpa [Function.update_eq_self] using hr, diag _⟩
    · obtain ⟨⟨a, b⟩, hpair, hnot⟩ := Set.exists_of_ssubset hstrict
      obtain ⟨z, hz⟩ := Bridges.mem_leftProjection.mp hpair
      obtain ⟨r, hr, hri⟩ := T.subdirect_iff.mp hsub i b
      let q := Function.update r i a
      have hqi : q i = a := Function.update_self _ _ _
      have hback : Function.update q i b = r := by
        simp only [q, Function.update_idem, ← hri, Function.update_eq_self]
      refine ⟨q, ⟨b, z, hback.symm ▸ hr, hqi.symm ▸ hz⟩, fun hq => hnot ?_⟩
      apply (hrow a b).mpr
      exact (sameColumn_iff_rows T i a b).mpr
        ⟨q, hq, r, hr, hqi, hri, fun j hj => Function.update_of_ne hj _ _⟩
    · intro ω a ha
      change Fin n → ScopeTuple D T.scope at a
      choose b z hb hz using ha
      change Fin n → D i.val at b
      change Fin n → ZMod p at z
      refine ⟨f i.val b, F.op ω z, ?_, hZ ω (fun l => ((a l i, b l), z l)) hz⟩
      change Function.update (fun j : T.scope => f j.val (fun l => a l j)) i _ ∈ T.rows
      exact (update_op a b).symm ▸ hc k ω (fun l => Function.update (a l) i (b l)) hb
  let M : Algebra (oneOperationSignature n) ((J.Assignment × D i.val) × ZMod p) :=
    ((Algebra.pi A).prod (A i.val)).prod F
  let R : Set ((J.Assignment × D i.val) × ZMod p) :=
    {r | (∀ j : J.Index, j ≠ k → (J.table j).holdsSpec r.1.1) ∧
      Function.update (fun j : T.scope => r.1.1 j.val) i r.1.2 ∈ T.rows ∧
      ((r.1.1 i.val, r.1.2), r.2) ∈ Z}
  have hR : IsSubuniverse M R := by
    intro ω a ha
    refine ⟨fun j hj => hc j ω (fun l j' => (a l).1.1 j'.val) (fun l => (ha l).1 j hj),
      ?_, hZ ω (fun l => (((a l).1.1 i.val, (a l).1.2), (a l).2)) (fun l => (ha l).2.2)⟩
    change Function.update (fun j : T.scope => f j.val (fun l => (a l).1.1 j.val)) i
      (f i.val (fun l => (a l).1.2)) ∈ T.rows
    rw [update_op]
    exact hc k ω (fun l => Function.update (fun j : T.scope => (a l).1.1 j.val) i (a l).1.2)
      (fun l => (ha l).2.1)
  obtain ⟨a, ha, hav⟩ := ((J.replaceByWeakenings A k).cap_solvable_iff V).mp hcrucial.2.1
  obtain ⟨hother, hweak⟩ := (J.replaceByWeakenings_solutions_iff A k a).mp ha
  obtain ⟨b, z, hb, hz⟩ := hweak W hW
  let coord (x : X) : Hom M (A x) :=
    ⟨fun r => r.1.1 x, fun _ _ => rfl⟩
  let out : Hom M F := Hom.prodSnd _ _
  have hne : ∃ r ∈ R, ∀ x, (coord x).toFun r ∈ V x :=
    ⟨((a, b), z), ⟨hother, hb, hz⟩, hav⟩
  have he := fieldProjection_eq_of_caps (p := p) hn hd out coord R hR U V hU hV hVU habs hne
  intro hsol
  obtain ⟨a', ha', hau⟩ := (J.cap_solvable_iff U).mp hsol
  have h0 : (0 : ZMod p) ∈ out.toFun '' {r ∈ R | ∀ x, (coord x).toFun r ∈ U x} := by
    refine ⟨((a', a' i.val), 0), ⟨⟨fun j _ => ha' j, ?_, diag _⟩, hau⟩, rfl⟩
    have ht : (fun j : T.scope => a' j.val) ∈ T.rows := ha' k
    simpa only [Function.update_eq_self] using ht
  have h0' := (Set.ext_iff.mp he (0 : ZMod p)).mp h0
  obtain ⟨⟨⟨a'', b'⟩, z'⟩, ⟨⟨hothers, hsplit, hwit⟩, hcaps⟩, hz'⟩ := h0'
  have hs : σ (a'' i.val) b' := (hzero _ _ _ hwit).mpr hz'
  apply hcrucial.1
  refine (J.cap_solvable_iff V).mpr ⟨a'', ?_, hcaps⟩
  intro j
  by_cases hj : j = k
  · subst j
    let r : ScopeTuple D T.scope := fun l => a'' l.val
    change r ∈ T.rows
    have hr := hsat (Function.update r i b') hsplit (r i)
      (by simpa only [Function.update_self] using hs)
    simpa only [Function.update_idem, Function.update_eq_self] using hr
  · exact hothers j hj

end SplitCoordinate

namespace TableInstance

/-- A linked bridge-connected subinstance in the lower crucial instance obstructs
a solution at the upper caps. -/
theorem unsatisfiable_of_linked_bridgeConnected_subinstance :
    CoverObstructionUnderAbsorptionSpec.coverObstruction.{u, v, w} := by
  classical
  intro X D _ _ _ n f J U V A hwnu hcompat hcycle hcrucial hcaps hK
  obtain ⟨Y, incl, K, inclTable, hcopy, hlinked, hbridge, hnonsub⟩ := hK
  let _ : Finite Y := Finite.of_injective incl incl.injective
  let g : DomainOperations (fun y => D (incl y)) n := fun y => f (incl y)
  have hcov : IsExpandedCover J incl K := by
    intro k
    obtain ⟨h, hb, hr⟩ := hcopy k
    exact Or.inl ⟨fun _ _ he => Subtype.ext (incl.injective he), inclTable k, h,
      fun r hr' => (hr r).mp hr'⟩
  by_cases hex : ∃ k : K.Index, Nonempty (K.table k).scope
  · obtain ⟨k, ⟨j⟩⟩ := hex
    have hcyc := expandedCover_cycleConsistent (fun x => inferInstance) hcov hcycle
    have hcritical (l : K.Index) : (K.table l).Critical (WalksSpec.domainAlgebras g) := by
      obtain ⟨h, hb, hr⟩ := hcopy l
      exact copied_table_critical hb hr A
        (CrucialTable.critical J A V (inclTable l) (hcompat _) (hcrucial.2 _))
    obtain ⟨θ, R, hθ, hR, hdiag⟩ :=
      exists_fullDiagonal_rowSelfBridge_of_bridgeConnected g K
        ⟨hwnu.1, fun y => hwnu.2 (incl y)⟩ hcyc hbridge hcritical hlinked k j
    have hn : 3 ≤ n := by
      by_contra! hlo
      have he : n = 2 := by have := hwnu.1; omega
      subst n
      exact no_binary_fullDiagonal (g j.val) (hwnu.2 (incl j.val)) θ R hR hdiag
    obtain ⟨ω, hω, hirr⟩ := (hbridge.1 k).2 j
    have he : θ = ω := by
      apply Congruence.toSetoid_injective
      exact Setoid.ext fun a b => (hθ a b).trans (hω a b).symm
    have hh := Bridges.primeWitnessAtCover (g j.val) θ R hn (hwnu.2 (incl j.val))
      (he.symm ▸ hirr) hR hdiag
    obtain ⟨hstrict, p, hprime, hdiv, Z, hZ, hproj, hzero⟩ := hh
    let _ : Fact p.Prime := ⟨hprime⟩
    obtain ⟨h, hb, hr⟩ := hcopy k
    let i : (J.table (inclTable k)).scope := ⟨incl j.val, h j⟩
    have hrow : (J.table (inclTable k)).IsRowCongruence A i θ :=
      fun a b => (hθ a b).trans (copied_table_sameColumn hb hr j a b)
    have hrect := (Table.Rectangular.rectangularAt (hbridge.1 k).1 j)
    have hs : ∀ r ∈ (J.table (inclTable k)).rows, ∀ b, θ b (r i) →
        Function.update r i b ∈ (J.table (inclTable k)).rows :=
      fun r hr' b hbr => copy_update_mem hb.injective hr j hrect r hr' b ((hθ _ _).mp hbr)
    obtain ⟨hU, hV, hVU, habs⟩ := cap_data f U V hcaps
    exact obstruction_of_prime_witness i U V hwnu.1 hdiv hcompat (hcycle.1 _) (hcrucial.2 _)
      θ hrow hs Z hZ (by
        change Bridges.congruenceGraph θ ⊂ Bridges.leftProjection Z
        rw [hproj]
        exact hstrict.2.2) hzero hU hV hVU habs
  · intro hsol
    obtain ⟨a, ha, _⟩ := (J.cap_solvable_iff U).mp hsol
    have hlift := expandedCover_lift_solution hcov a ha
    apply hnonsub
    intro x b
    refine ⟨Function.update (fun y => a (incl y)) x b, ?_, Function.update_self _ _ _⟩
    intro k
    have hsame : (fun i : (K.table k).scope => Function.update (fun y => a (incl y)) x b i.val) =
        fun i : (K.table k).scope => a (incl i.val) :=
      funext (fun i => (hex ⟨k, ⟨i⟩⟩).elim)
    change _ ∈ (K.table k).rows
    rw [hsame]
    exact hlift k

end TableInstance

end TopicsUA.CSP
