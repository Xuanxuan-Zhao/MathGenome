import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CentralTypes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Comparison
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.CentralTypes
open IndexGeometry.AN10.Star Projections
open private under under' mkUnder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
open private cutProj diffUnder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Comparison
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {p q z : Operator H}

set_option backward.isDefEq.respectTransparency false

private def spanJoin (S : Set (Operator H)) : Operator H :=
  (Submodule.span ℂ {y : H | ∃ e ∈ S, ∃ x, e x = y}).topologicalClosure.starProjection

private lemma fixes {S : Set (Operator H)} (he : p ∈ S) : spanJoin S * p = p := by
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, he, x, rfl⟩)

private lemma agree {S : Set (Operator H)} {a b : Operator H}
    (h : ∀ e ∈ S, a * e = b * e) : a * spanJoin S = b * spanJoin S := by
  let V := Submodule.span ℂ {y : H | ∃ e ∈ S, ∃ x, e x = y}
  have hs : V ≤ (a - b).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, x, rfl⟩
    exact sub_eq_zero.mpr (DFunLike.congr_fun (h e he) x)
  have hc := V.topologicalClosure_minimal hs (a - b).isClosed_ker
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (hc (V.topologicalClosure.starProjection_apply_mem x))

private lemma joinComm {S : Set (Operator H)} (N : StarSubalgebra ℂ (Operator H))
    (h : ∀ e ∈ S, ∀ b ∈ N, e * b = b * e) :
    spanJoin S ∈ commutant H N := by
  have inv (b : Operator H) (hb : b ∈ N) :
      spanJoin S * b * spanJoin S = b * spanJoin S := by
    apply agree
    intro e he
    rw [mul_assoc, ← h e he b hb, ← mul_assoc, fixes he]
  intro b hb
  have hs := congrArg star (inv _ (N.star_mem' hb))
  have self : star (spanJoin S) = spanJoin S := (isSelfAdjoint_starProjection _).star_eq
  rw [star_mul, star_mul, star_mul, star_star, self, ← mul_assoc] at hs
  exact hs.symm.trans (inv b hb)

private lemma joinCentral (hm : C05.Spec.isVonNeumann H M) {S : Set (Operator H)}
    (h : ∀ e ∈ S, isProjection H M e ∧ e ∈ commutant H M) :
    isProjection H M (spanJoin S) ∧ spanJoin S ∈ commutant H M := by
  refine ⟨⟨?_, (isSelfAdjoint_starProjection _).star_eq,
    Submodule.isIdempotentElem_starProjection _⟩, joinComm M (fun e he => (h e he).2)⟩
  obtain ⟨N, hN, _⟩ := C05.commutant_vonNeumann H M (fun _ ha => star_mem ha)
  change spanJoin S ∈ (M : Set (Operator H))
  rw [(C05.isVonNeumann_iff_bicommutant H M).mp hm, ← hN]
  intro b hb
  symm
  refine joinComm N ?_ b hb
  intro e he a ha
  have ha' : a ∈ Set.centralizer (M : Set (Operator H)) :=
    hN ▸ (show a ∈ (N : Set _) from ha)
  exact Set.mem_centralizer_iff.mp ha' e (h e he).1.1

private lemma cutUnder (hz : isProjection H M z) (hc : z ∈ commutant H M)
    (hp : isProjection H M p) : subprojection H M (z * p) p := by
  apply mkUnder hp (cutProj hz hc hp)
  rw [← mul_assoc, ← hc p hp.1, mul_assoc, hp.2.2]

private lemma complement (hz : isProjection H M z) (hc : z ∈ commutant H M) :
    isProjection H M (1 - z) ∧ 1 - z ∈ commutant H M := by
  have one : isProjection H M 1 := ⟨M.one_mem,star_one _,one_mul _⟩
  refine ⟨(diffUnder (mkUnder one hz (one_mul _))).1, ?_⟩
  intro a ha
  rw [sub_mul,mul_sub,one_mul,mul_one,hc a ha]

private lemma transfer (P : Operator H → Prop)
    (her : ∀ a b, subprojection H M b a → P a → P b)
    (inv : ∀ a b, equivalent H M a b → (P a ↔ P b))
    (hm : C05.Spec.isVonNeumann H M)
    (hp : isProjection H M p) (hq : isProjection H M q) (good : P q)
    (hne : p * centralSupport H M q ≠ 0) :
    ∃ r, subprojection H M r p ∧ r ≠ 0 ∧ P r := by
  obtain ⟨e,he,hc,⟨r,hr,eqr⟩,⟨s,hs,eqs⟩⟩ := C06.comparison H M hm p q hp hq
  by_cases h : e * p = 0
  · obtain ⟨hd,dc⟩ := complement he hc
    have dp : (1 - e) * p = p := by rw [sub_mul,one_mul,h,sub_zero]
    rw [dp] at hs
    refine ⟨s, hs, ?_, (inv _ _ eqs).mp (her _ _ (cutUnder hd dc hq) good)⟩
    intro sz
    obtain ⟨_,_,v,_,hi,hf⟩ := eqs
    have hv := mul_star_self_eq_zero.mp (hf.trans sz)
    have dq : (1 - e) * q = 0 := by rw [← hi,hv,star_zero,zero_mul]
    have dz : (1 - e) * centralSupport H M q = 0 * centralSupport H M q := by
      apply eq_on_centralSupport
      intro a ha
      rw [← mul_assoc,dc a ha,mul_assoc,dq,mul_zero,zero_mul]
    apply hne
    rw [← dp,dc p hp.1,mul_assoc,dz,zero_mul,mul_zero]
  · have rq : subprojection H M r q :=
      ⟨hr.1,hq,hr.2.2.trans (cutUnder he hc hq).2.2⟩
    exact ⟨_,cutUnder he hc hp,h,(inv _ _ eqr).mpr (her _ _ rq good)⟩

private theorem buildRegion (hm : C05.Spec.isVonNeumann H M) (P : Operator H → Prop)
    (proj : ∀ q, P q → isProjection H M q)
    (her : ∀ a b, subprojection H M b a → P a → P b)
    (inv : ∀ a b, equivalent H M a b → (P a ↔ P b)) :
    Spec.region H M P := by
  let S := {x | ∃ q, P q ∧ centralSupport H M q = x}
  have supp (q) (hq : P q) := centralSupport_least H M hm q (proj q hq)
  obtain ⟨hz,hc⟩ := joinCentral hm (S := S) (by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨(supp q hq).1.2.1,(supp q hq).2.1⟩)
  have upper (q) (hq : P q) : subprojection H M (centralSupport H M q) (spanJoin S) :=
    mkUnder hz (supp q hq).1.2.1 (fixes (S := S) ⟨q,hq,rfl⟩)
  refine ⟨spanJoin S,hz,hc,upper,?_,?_,?_⟩
  · intro e he hub
    apply mkUnder he hz
    have eq : e * spanJoin S = 1 * spanJoin S := by
      apply agree
      rintro _ ⟨q,hq,rfl⟩
      rw [under (hub q hq),one_mul]
    rwa [one_mul] at eq
  · intro p hp hn
    by_contra fail
    have eq : p * spanJoin S = 0 * spanJoin S := by
      apply agree
      rintro _ ⟨q,hq,rfl⟩
      rw [zero_mul]
      by_contra ne
      exact fail (transfer P her inv hm hp.1 (proj q hq) hq ne)
    rw [under' hp,zero_mul] at eq
    exact hn eq
  · intro e he _ dense
    apply mkUnder hz he
    obtain ⟨hd,dc⟩ := complement hz hc
    have rem := cutUnder hd dc he
    by_contra ne
    obtain ⟨r,hr,rn,good⟩ := dense _ rem (by
      rw [sub_mul,one_mul]
      exact sub_ne_zero.mpr (Ne.symm ne))
    have zr : spanJoin S * r = r :=
      under (M := M) ⟨(proj r good),hz, (supp r good).1.2.2.trans (upper r good).2.2⟩
    have dr : (1 - spanJoin S) * r = r := by
      apply under (M := M)
      exact ⟨hr.1,hd,hr.2.2.trans (mkUnder hd rem.1 (by rw [← mul_assoc,hd.2.2])).2.2⟩
    rw [sub_mul,one_mul,zr,sub_self] at dr
    exact rn dr.symm

theorem centralRegions : Spec.centralRegions.{u} := by
  intro H _ _ _ M hm
  obtain ⟨_,_,_,_,fi,fh,ai,ah,_⟩ := C06.projectionLaws H M
  exact ⟨buildRegion hm _ (fun _ h => h.1) ah ai,
    buildRegion hm _ (fun _ h => h.1) fh fi⟩

end IndexGeometry.AN10.CentralTypes
