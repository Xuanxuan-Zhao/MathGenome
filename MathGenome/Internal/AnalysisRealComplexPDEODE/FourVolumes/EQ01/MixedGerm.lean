import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MixedGerm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MixedReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D01_03

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer FourVolumes.EQ01.D01_03
open FourVolumes.EQ01.MixedReduction FourVolumes.EQ01.MixedReduction.Spec
open FourVolumes.EQ01.FirstRecurrence
open scoped Classical
namespace FourVolumes.EQ01.MixedGerm
variable {K : Type} [RCLike K]
variable {d N : ℕ} {q : Fin N → ℕ} {x : Xs K d} {F : MixedRhs d q K} {g : MixedData d q K}

abbrev pt (x : Xs K d) : ST K d := fun i => i.elim 0 x

lemma germIff {D : Type} [Fintype D] {a : D → K} {f k : (D → K) → K}
    (hf : AnalyticAt K f a) (hk : AnalyticAt K k a) :
    f =ᶠ[𝓝 a] k ↔ taylor a f = taylor a k := by
  refine ⟨taylorCongr, fun e => ?_⟩
  apply (translateEv a (fun y => f y = k y)).mpr
  have h := analyticExpands hf
  rw [e] at h
  filter_upwards [h, analyticExpands hk] with z hz gz
  exact hz.2.unique gz.2

lemma ptEq (x : Xs K d) : pt x = emb K d x := (emb_apply x).symm

lemma traceTaylor {f : ST K d → K} (hf : AnalyticAt K f (pt x)) :
    slice 0 (taylor (pt x) f) = taylor x (fun y => f (pt y)) := by
  ext a
  induction a using coeffInduction generalizing f with
  | hz =>
    have e : idx 0 (0 : A d) = 0 := by ext i; cases i <;> rfl
    change coeff (idx 0 (0 : A d)) (taylor (pt x) f) = _
    rw [e, coeff_zero_eq_constantCoeff, coeffTaylorZero, coeff_zero_eq_constantCoeff, coeffTaylorZero]
  | hs a i ih =>
    apply coeffStep i
    have ha : AnalyticAt K (fun y => f (pt y)) x := by
      simp_rw [ptEq] at hf ⊢
      exact hf.comp ((emb K d).analyticAt _)
    have he : partialAt i (fun y => f (pt y)) =ᶠ[𝓝 x]
        fun y => partialAt (some i) f (pt y) := by
      have ht : Tendsto (emb K d) (𝓝 x) (𝓝 (pt x)) := by
        rw [ptEq]
        exact (emb K d).continuous.tendsto _
      have es : emb K d (basisDir K i) = basisDir K (some i) := by
        ext k
        cases k <;> simp [emb_apply, basisDir, Pi.single_apply]
      filter_upwards [ht.eventually hf.eventually_analyticAt] with y hy
      simp_rw [ptEq]
      change fderiv K (f ∘ emb K d) y (basisDir K i) = _
      rw [fderiv_comp y hy.differentiableAt (emb K d).differentiableAt,
        ContinuousLinearMap.comp_apply, (emb K d).hasFDerivAt.fderiv, es]
      rfl
    rw [← sliceDiff, ← taylorDiff hf, ih (analyticPartial hf _), ← taylorDiff ha,
      taylorCongr he]

lemma constSlice (v : SeriesOver K d) : constantCoeff (slice 0 v) = constantCoeff v := by
  have e : idx 0 (0 : A d) = 0 := by ext i; cases i <;> rfl
  rw [← coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff]
  exact congrArg (fun a => coeff a v) e


lemma centeredTaylor {f : ST K d → K} {a : ST K d} (hf : AnalyticAt K f a) :
    taylor a (fun y => f y - f a) = taylor a f - C (f a) := by
  simp only [sub_eq_add_neg]
  change taylor a (f + fun _ => -f a) = _
  rw [taylorAdd hf (analyticAt_const (v := -f a)), taylorConst, map_neg]

lemma coordTaylor (a : ST K d) (j : Option (Fin d)) :
    taylor a (fun y => y j - a j) = X j := by
  let L : ST K d →L[K] K := ContinuousLinearMap.proj j
  change taylor a (fun y => L y - L a) = _
  rw [centeredTaylor (L.analyticAt a)]
  ext b
  induction b using coeffInduction with
  | hz => simp [coeff_zero_eq_constantCoeff, coeffTaylorZero]
  | hs b i _ =>
    apply coeffStep i
    have h : partialAt i L = fun _ => (Pi.single i (1 : K) : ST K d) j := by
      ext; simp [partialAt, L, Pi.single_apply]
    rw [diff, map_sub, pderiv_C, sub_zero]
    change coeff b (diff i (taylor a L)) = _
    rw [← taylorDiff (L.analyticAt _), h, taylorConst, diff, pderiv_X]
    by_cases e : j = i <;> simp [e]

def pack {I : Type} (J : I → ST K d → K) (y : ST K d) :=
  Sum.elim y (fun i => J i y)

lemma rhsIff {I : Type} [Fintype I] {J : I → ST K d → K} {v : I → SeriesOver K d} {z : I → K}
    {f : ST K d → K} {G : (Option (Fin d) ⊕ I → K) → K}
    (hf : AnalyticAt K f (pt x)) (hG : AnalyticAt K G (arguments 0 x z))
    (hj : ∀ i, AnalyticAt K (J i) (pt x))
    (ht : ∀ i, taylor (pt x) (J i) = v i) (hz : ∀ i, constantCoeff (v i) = z i) :
    f =ᶠ[𝓝 (pt x)] G ∘ pack J ↔ taylor (pt x) f = formalRhs G x z v := by
  have hp : AnalyticAt K (pack J) (pt x) := by
    apply AnalyticAt.pi (f := fun i y => pack J y i)
    rintro (i|i)
    · exact (ContinuousLinearMap.proj i : ST K d →L[K] K).analyticAt _
    exact hj i
  have e (i) : J i (pt x) = z i := by rw [← coeffTaylorZero (pt x) (J i), ht, hz]
  have he : pack J (pt x) = arguments 0 x z := by
    funext i
    cases i with
    | inl => rfl
    | inr i => exact e i
  have hg : AnalyticAt K G (pack J (pt x)) := he.symm ▸ hG
  rw [germIff hf (hg.comp hp), taylorSubst hp hg, he]
  unfold formalRhs compose
  suffices (fun j => taylor (pt x) (inc (pt x) (pack J) j)) =
      Sum.elim (fun i => X i) (fun j => v j - C (z j)) by rw [this]
  funext i
  rcases i with i|i
  · exact coordTaylor _ i
  change taylor (pt x) (fun y => J i y - J i (pt x)) = v i - C (z i)
  rw [centeredTaylor (hj i), ht, e]


lemma normal {f : ST K d → K} (hf : AnalyticAt K f (pt x)) (n : ℕ) :
    AnalyticAt K ((partialAt none)^[n] f) (pt x) ∧
    taylor (pt x) ((partialAt none)^[n] f) = (diff none)^[n] (taylor (pt x) f) := by
  induction n with
  | zero => exact ⟨hf,rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨analyticPartial ih.1 _, by rw [taylorDiff ih.1, ih.2]⟩

lemma jetTaylor {f : ST K d → K} (hf : AnalyticAt K f (pt x)) (a : Option (Fin d) →₀ ℕ) :
    taylor (pt x) (mixedPartial a f) = mixedDiff a (taylor (pt x) f) := by
  unfold mixedPartial mixedDiff
  induction a.toMultiset.toList with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, taylorDiff (analyticFold hf l), ih]

lemma traceIff {f : ST K d → K} {k : Xs K d → K}
    (hf : AnalyticAt K f (pt x)) (hk : AnalyticAt K k x) :
    (∀ᶠ y in 𝓝 x, f (pt y) = k y) ↔ slice 0 (taylor (pt x) f) = taylor x k := by
  rw [traceTaylor hf]
  apply germIff _ hk
  simp_rw [ptEq] at hf ⊢
  exact hf.comp ((emb K d).analyticAt _)


lemma mixedIff (h : MixedAnalytic q x F g) {u : Field K d N}
    (au : AnalyticAt K u (pt x)) :
    MixedSolution q x F g u ↔ MixedFormal q x F g (vectorTaylor (pt x) u) := by
  let U := vectorTaylor (pt x) u
  let J := fun r : MixedJet d q => mixedPartial (jetIndex r) (fun w => u w r.1)
  let V := fun r : MixedJet d q => mixedDiff (jetIndex r) (U r.1)
  have tr (j) (l : Fin (q j)) :
      (∀ᶠ y in 𝓝 x, (partialAt none)^[l.val] (fun w => u w j) (pt y) = g j l y) ↔
      slice 0 ((diff none)^[l.val] (U j)) = taylor x (g j l) := by
    rw [traceIff (normal (compAna au j) _).1 (h.2.1 j l), (normal (compAna au j) _).2]
  have eq (hz : ∀ r, constantCoeff (V r) = mixedInitial q g x r) (i) :
      (∀ᶠ y in 𝓝 (pt x), (partialAt none)^[q i] (fun w => u w i) y =
        F (arguments (y none) (fun j => y (some j)) (fun r => J r y)) i) ↔
      (diff none)^[q i] (U i) = formalRhs (fun y => F y i) x (mixedInitial q g x) V := by
    have he (y : ST K d) : arguments (y none) (fun j => y (some j)) (fun r => J r y) =
        pack J y := by
      funext k
      rcases k with (_|_)|_ <;> rfl
    simp_rw [he]
    have hh := rhsIff (normal (compAna au i) (q i)).1 (compAna h.2.2 i)
      (J := J) (fun r => analyticFold (compAna au r.1) _)
      (fun r => jetTaylor (compAna au r.1) (jetIndex r)) hz
    rw [(normal (compAna au i) (q i)).2] at hh
    exact hh
  constructor
  · rintro ⟨_,ht,he⟩
    have t (j) (l : Fin (q j)) := (tr j l).mp (ht.mono fun _ hy => hy j l)
    have hz (r : MixedJet d q) : constantCoeff (V r) = mixedInitial q g x r := by
      unfold V
      rw [jetEq, ← constSlice, traceSpatial (h.2.1 _ _) (t _ _) _, coeffTaylorZero]
      rfl
    exact ⟨t,hz,fun i => (eq hz i).mp (he.mono fun _ hy => hy i)⟩
  · rintro ⟨t,hz,he⟩
    exact ⟨au, eventually_all.mpr fun j => eventually_all.mpr fun l => (tr j l).mpr (t j l),
      eventually_all.mpr fun i => (eq hz i).mpr (he i)⟩


variable {M : ℕ} (e : Lower d q ≃ Fin M)

def sel (j : Fin N) (l : Fin (q j)) (a : A d) (h : a.degree + l.val ≤ q j) :
    FirstJet d M :=
  if t : a.degree + l.val < q j then .inl (e ⟨j,l,a,t⟩) else
    let s := splitIndex a (by intro ha; subst a; simp at t)
    let i := s.choose
    let b := s.choose_spec.choose
    .inr (e ⟨j,l,b,by
      have hb : a = b + Finsupp.single i 1 := s.choose_spec.choose_spec
      rw [hb, map_add, Finsupp.degree_single] at h
      omega⟩, i)

def lookup (v : FamilyOver K d q) : FirstJet d M → SeriesOver K d :=
  Sum.elim (fun i => v (e.symm i)) (fun p => diff (some p.2) (v (e.symm p.1)))

lemma lookupSel (v : FamilyOver K d q) (j : Fin N) (l : Fin (q j)) (a : A d)
    (h : a.degree + l.val ≤ q j) :
    lookup e v (sel e j l a h) = readJet v j l a h := by
  unfold sel readJet
  split <;> simp [lookup]

def pick (r : MixedJet d q) : FirstJet d M :=
  sel e r.1 r.2.val.1 (alpha r) (by rw [Finsupp.degree_eq_sum]; exact r.2.property)

lemma lookupPick (v : FamilyOver K d q) (r : MixedJet d q) :
    lookup e v (pick e r) = jets v r := lookupSel e v _ _ _ _

def init (g : MixedData d q K) : FirstData d M K :=
  fun y i => data g (e.symm i) y

def project (z : Option (Fin d) ⊕ FirstJet d M → K) :=
  Sum.elim (fun i => z (.inl i)) (fun r => z (.inr (pick e r)))

def augAt (F : MixedRhs d q K) (z : Option (Fin d) ⊕ FirstJet d M → K)
    (r : Lower d q) : K :=
  if t : r.2.1.val + 1 < q r.1 then
    z (.inr (sel e r.1 ⟨_,t⟩ r.2.2.val (by have := r.2.2.property; dsimp; omega)))
  else F (project e z) r.1


def aug (F : MixedRhs d q K) : FirstRhs d M K := fun z i => augAt e F z (e.symm i)

lemma dataAna (h : MixedAnalytic q x F g) (r : Lower d q) :
    AnalyticAt K (data g r) x := analyticFold (h.2.1 _ _) _

lemma initialPick (h : MixedAnalytic q x F g) (r : MixedJet d q) :
    firstInitial (init e g) x (pick e r) = mixedInitial q g x r := by
  rw [← seedConst h, ← lookupPick e]
  generalize pick e r = p
  rcases p with i|⟨i,j⟩
  · change data g (e.symm i) x = constantCoeff (seed x g (e.symm i))
    rw [← constSlice, seedTrace h, coeffTaylorZero]
  · change partialAt j (data g (e.symm i)) x =
      constantCoeff (diff (some j) (seed x g (e.symm i)))
    rw [← constSlice, sliceDiff, seedTrace h, ← taylorDiff (dataAna h _), coeffTaylorZero]

lemma augAna (h : MixedAnalytic q x F g) : FirstAnalytic x (aug e F) (init e g) := by
  let a := arguments 0 x (firstInitial (init e g) x)
  have ap : AnalyticAt K (project e) a := by
    apply AnalyticAt.pi (f := fun i y => project e y i)
    rintro (i|i)
    · exact compAna (analyticAt_id (z := a)) (.inl i)
    · exact compAna (analyticAt_id (z := a)) (.inr (pick e i))
  have ea : project e a = arguments 0 x (mixedInitial q g x) := by
    funext i
    cases i with
    | inl => rfl
    | inr r => exact initialPick e h r
  have af : AnalyticAt K F (project e a) := by rw [ea]; exact h.2.2
  constructor
  · exact AnalyticAt.pi (f := fun i => data g (e.symm i)) (fun i => dataAna h _)
  apply AnalyticAt.pi (f := fun i z => aug e F z i)
  intro i
  unfold aug augAt
  split
  · exact compAna (analyticAt_id (z := a)) _
  · exact compAna (af.comp ap) _


def entry (w : Field K d M) : FirstJet d M → ST K d → K :=
  Sum.elim (fun i y => w y i) (fun p => partialAt (some p.2) (fun y => w y p.1))

def coeffs (x : Xs K d) (w : Field K d M) : FamilyOver K d q :=
  fun r => vectorTaylor (pt x) w (e r)

lemma entryAna {w : Field K d M} (a : AnalyticAt K w (pt x)) (p : FirstJet d M) :
    AnalyticAt K (entry w p) (pt x) := by
  rcases p with i|⟨i,j⟩
  · exact compAna a i
  exact analyticPartial (compAna a i) (some j)

lemma entryTaylor {w : Field K d M} (a : AnalyticAt K w (pt x)) (p : FirstJet d M) :
    taylor (pt x) (entry w p) = lookup e (coeffs e x w) p := by
  rcases p with i|⟨i,j⟩
  · simp [lookup, coeffs, entry, vectorTaylor]
  · simp [lookup, coeffs, entry, vectorTaylor, taylorDiff (compAna a i)]


lemma toReduced (h : MixedAnalytic q x F g) {w : Field K d M}
    (hw : FirstSolution x (aug e F) (init e g) w) :
    Reduced x F g (coeffs e x w) := by
  obtain ⟨a,tr,eq⟩ := hw
  change AnalyticAt K w (pt x) at a
  have t (r) : slice 0 (coeffs e x w r) = taylor x (data g r) := by
    apply (traceIff (compAna a (e r)) (dataAna h r)).mp
    filter_upwards [tr] with y hy
    have ht := congrFun hy (e r)
    unfold init at ht
    rw [Equiv.symm_apply_apply] at ht
    exact ht
  have c (r) : constantCoeff (jets (coeffs e x w) r) = mixedInitial q g x r := by
    rw [← seedConst h, ← coeff_zero_eq_constantCoeff]
    exact readAgree (fun s => traceAgree ((t s).trans (seedTrace h s).symm))
      _ _ _ _ 0 (by simp)
  refine ⟨t,c,?_⟩
  intro r
  have ev : partialAt none (fun y => w y (e r)) =ᶠ[𝓝 (pt x)]
      fun y => aug e F (pack (entry w) y) (e r) := by
    filter_upwards [eq] with y hy
    specialize hy (e r)
    have ey : (fun i : Option (Fin d) => i.elim (y none) (fun k => y (some k))) = y := by
      ext i
      cases i <;> rfl
    rw [arguments, ey] at hy
    have ep : pack (entry w) y = Sum.elim y (Sum.elim (w y)
        (fun p : Fin M × Fin d => partialAt (some p.2) (fun z => w z p.1) y)) := by
      funext i
      rcases i with _|(_|_) <;> rfl
    rw [ep]
    exact hy
  simp only [aug, Equiv.symm_apply_apply] at ev
  unfold augAt at ev
  change diff none (taylor (pt x) (fun y => w y (e r))) = _
  rw [← taylorDiff (compAna a (e r))]
  unfold rhs
  split
  · rename_i ht
    simp only [ht] at ev
    rw [taylorCongr ev]
    exact (entryTaylor e a _).trans (lookupSel e _ _ _ _ _)
  · rename_i ht
    simp only [ht] at ev
    apply (rhsIff (analyticPartial (compAna a (e r)) none) (compAna h.2.2 r.1)
      (J := fun s => entry w (pick e s)) (fun s => entryAna a _)
      (fun s => (entryTaylor e a _).trans (lookupPick e _ s)) c).mp
    exact ev


lemma lowerFinite (d : ℕ) (q : Fin N → ℕ) : Finite (Lower d q) := by
  have b (j : Fin N) (l : Fin (q j)) :
      Finite {a : A d // a.degree + l.val < q j} := by
    apply Set.finite_coe_iff.mpr
    exact (Finsupp.finite_of_degree_lt (σ := Fin d) (q j)).subset
      (fun a (ha : a.degree + l.val < q j) => show a.degree < q j by omega)
  unfold Lower
  infer_instance

theorem mixedGermOver (K : Type) [RCLike K] :
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → K)
    (F : MixedRhs d q K) (g : MixedData d q K),
    MixedAnalytic q x F g →
    ∃ u, MixedSolution q x F g u ∧
      ∀ v, MixedSolution q x F g v →
        SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u := by
  intro d N q x F g h
  have := lowerFinite d q
  let := Fintype.ofFinite (Lower d q)
  let e := Fintype.equivFin (Lower d q)
  obtain ⟨w,hw,_⟩ := firstOrderOver x _ _ (augAna e h)
  have red := toReduced e h hw
  have sol := (reductionOver K q x F g h).2.2.2 _ red
  let k := fun j => e ⟨j,⟨0,h.1 j⟩,0,by simp [h.1]⟩
  let u : Field K d N := fun y j => w y (k j)
  have au : AnalyticAt K u (pt x) :=
    AnalyticAt.pi (f := fun j y => w y (k j)) (fun j => compAna hw.1 _)
  have fm : MixedFormal q x F g (vectorTaylor (pt x) u) := sol.1
  refine ⟨u,(mixedIff h au).mpr fm,?_⟩
  intro v hv
  have av : AnalyticAt K v (pt x) := hv.1
  have ev := (reductionOver K q x F g h).1.unique ((mixedIff h av).mp hv) fm
  have eg : ∀ᶠ y in 𝓝 (pt x), ∀ j, v y j = u y j :=
    eventually_all.mpr fun j => (germIff (compAna av j) (compAna au j)).mpr (congrFun ev j)
  exact eg.mono fun _ hy => funext hy

theorem mixedGerm : Spec.mixedGermType := mixedGermOver ℝ

theorem holomorphicMixedGerm : Spec.holomorphicMixedGermType := mixedGermOver ℂ

end FourVolumes.EQ01.MixedGerm

