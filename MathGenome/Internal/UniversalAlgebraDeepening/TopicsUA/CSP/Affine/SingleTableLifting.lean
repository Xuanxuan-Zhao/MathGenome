import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.SingleTableLifting
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace TopicsUA.CSP.Affine

open UniversalAlgebra
open scoped BigOperators

open private sum_op sum_const_point from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables

universe u v

variable {m : ℕ} {V : Type v} {D : V → Type u}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

/-- A lift on the only constraint extends by choosing preimages at unused variables. -/
theorem mem_liftingSet_iff_quotientImage
    (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    (hk : ∀ j : I.Index, j = k) (b : F.space.Point) :
    b ∈ F.liftingSet I ↔
      (fun i : (I.table k).scope => F.parametrization b i.val) ∈
        (fun r : ScopeTuple D (I.table k).scope =>
          fun i : (I.table k).scope => (F.quotients i.val).map (r i)) '' (I.table k).rows := by
  classical
  constructor
  · rintro ⟨a, ha, hq⟩
    exact ⟨fun i => a i.val, ha k, funext fun i => hq i.val⟩
  · rintro ⟨r, hr, hq⟩
    let a : I.Assignment := fun x =>
      if hx : x ∈ (I.table k).scope then r ⟨x, hx⟩
      else (F.quotients x).map_surjective (F.parametrization b x) |>.choose
    refine ⟨a, ?_, ?_⟩
    · have he : (fun i : (I.table k).scope => a i.val) = r := by
        funext i
        simp [a, i.property]
      intro j
      rw [hk j]
      change (fun i : (I.table k).scope => a i.val) ∈ (I.table k).rows
      rwa [he]
    · intro x
      by_cases hx : x ∈ (I.table k).scope
      · simpa [a, hx] using congrFun hq ⟨x, hx⟩
      · simpa [a, hx] using
          (F.quotients x).map_surjective (F.parametrization b x) |>.choose_spec

private theorem separate_affine {P : PrimeSpace} (E : AffineSubset P)
    {y : P.Point} (hy : y ∉ E.points) :
    ∃ (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p),
      (∀ x ∈ E.points, f (x p) = f (E.base p)) ∧
        f (y p) ≠ f (E.base p) := by
  classical
  change ¬ ∀ p : P.primes, y p - E.base p ∈ E.direction p at hy
  obtain ⟨p, hp⟩ := not_forall.mp hy
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  refine ⟨p, f, ?_, ?_⟩
  · intro x hx
    have h : f (x p - E.base p) ∈ (E.direction p).map f :=
      Submodule.mem_map_of_mem (hx p)
    rw [hker, Submodule.mem_bot, map_sub, sub_eq_zero] at h
    exact h
  · simpa only [map_sub, sub_ne_zero] using hf

private theorem block_fiber_compatible (P : PrimeLinearSpace m) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (base : P.Point) :
    IsSubuniverse P.algebra {x | f (x p) = f (base p)} := by
  intro s a ha
  change (Fin m → P.Point) at a
  change ∀ j, f (a j p) = f (base p) at ha
  change f ((P.algebra.op s a) p) = f (base p)
  rw [sum_op P s a, Finset.sum_apply, map_sum]
  simp_rw [ha]
  have h := congrArg (fun x : P.Point => f (x p)) (sum_const_point P base)
  simpa only [Finset.sum_apply, map_sum] using h

/-- Centering a homomorphism of the designated sums at zero gives an additive map. -/
private def centered {P Q : PrimeLinearSpace m} (g : Hom P.algebra Q.algebra) :
    P.Point →+ Q.Point where
  toFun x := g x - g 0
  map_zero' := sub_self _
  map_add' x y := by
    have hm := P.validArity.1
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    let s : (OperationIdentitiesSpec.signature m).Symbol := ()
    let a : Fin m → P.Point := fun k =>
      Pi.single (M := fun _ => P.Point) i x k + Pi.single (M := fun _ => P.Point) j y k
    have ha : (∑ k, a k) = x + y := by
      simp only [a, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
    have h : g (x + y) = ∑ k, g (a k) :=
      (congrArg g ((sum_op P s a).trans ha)).symm.trans
        ((g.map_op s a).trans (sum_op Q s _))
    change g (x + y) - g 0 = (g x - g 0) + (g y - g 0)
    have hsum : g (x + y) - g 0 = ∑ k, (g (a k) - g 0) := by
      rw [h, Finset.sum_sub_distrib, sum_const_point]
    rw [hsum]
    have hij : i ≠ j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
    have hterms (k : Fin m) :
        g (a k) - g 0 = Pi.single (M := fun _ => Q.Point) i (g x - g 0) k +
          Pi.single (M := fun _ => Q.Point) j (g y - g 0) k := by
      by_cases hi : k = i
      · subst k
        simp [a, Pi.single_eq_of_ne hij]
      by_cases hj : k = j
      · subst k
        simp [a, Pi.single_eq_of_ne hij.symm]
      · simp [a, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
    simp only [hterms, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]

private theorem additive_single_eq_zero {P Q : PrimeSpace} (p : Q.primes)
    (H : P.Point →+ Q.Scalar p) (q : P.primes) (hq : q.val ≠ p.val) (x : P.Block q) :
    H (Pi.single q x) = 0 := by
  classical
  have hkill : q.val • (Pi.single q x : P.Point) = 0 := by
    funext r i
    change q.val • Pi.single q x r i = 0
    by_cases h : r = q
    · subst r
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff q.val q.val).mpr (dvd_refl _), zero_mul]
    · simp [Pi.single_eq_of_ne h]
  have hcast : (q.val : Q.Scalar p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff q.val p.val).mp hz
    exact hq ((P.isPrime q.val q.property).eq_one_or_self_of_dvd p.val hdiv |>.resolve_left
      (Q.isPrime p.val p.property).ne_one).symm
  have h := congrArg H hkill
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hcast

/-- A nonconstant scalar fiber of a sum homomorphism uses just the matching prime. -/
private theorem scalar_fiber_equation {P Q : PrimeLinearSpace m}
    (g : Hom P.algebra Q.algebra) (q : Q.primes)
    (f : Q.Block q →ₗ[Q.Scalar q] Q.Scalar q) (a b : P.Point)
    (hne : f ((g b) q) ≠ f ((g a) q)) :
    ∃ (p : P.primes) (l : P.Block p →ₗ[P.Scalar p] P.Scalar p) (_ : l ≠ 0),
      ∀ x : P.Point, l (x p) = l (a p) ↔ f ((g x) q) = f ((g a) q) := by
  classical
  let H : P.Point →+ Q.Scalar q :=
    f.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ q).comp (centered g))
  have hH (x : P.Point) : H x = f ((g x) q) - f ((g 0) q) := by
    change f ((g x) q - (g 0) q) = _
    rw [map_sub]
  have hneH : H b ≠ H a := by
    intro h
    apply hne
    exact sub_left_injective (by simpa only [hH] using h)
  have decompose (x : P.Point) : H x = ∑ p : P.primes, H (Pi.single p (x p)) := by
    rw [← map_sum]
    congr 1
    funext p
    rw [Finset.sum_apply]
    exact (Fintype.sum_pi_single p x).symm
  obtain ⟨p, w, hw⟩ : ∃ (p : P.primes) (w : P.Block p), H (Pi.single p w) ≠ 0 := by
    by_contra! hall
    apply hneH
    rw [decompose b, decompose a]
    simp only [hall, Finset.sum_const_zero]
  have hp : p.val = q.val := by
    by_contra h
    exact hw (additive_single_eq_zero q H p h w)
  have hfactor (x : P.Point) : H x = H (Pi.single p (x p)) := by
    rw [decompose x]
    refine Finset.sum_eq_single p (fun r _ hr => ?_) (fun hn => (hn (Finset.mem_univ p)).elim)
    exact additive_single_eq_zero q H r (fun h => hr (Subtype.ext (h.trans hp.symm))) _
  let e := ZMod.ringEquivCongr hp.symm
  let includeBlock : P.Block p →+ P.Point :=
    ⟨⟨Pi.single p, Pi.single_zero _⟩, Pi.single_add _⟩
  let l : P.Block p →ₗ[P.Scalar p] P.Scalar p :=
    (e.toAddMonoidHom.comp (H.comp includeBlock)).toZModLinearMap p.val
  have hl (x : P.Block p) : l x = e (H (Pi.single p x)) := rfl
  refine ⟨p, l, ?_, fun x => ?_⟩
  · intro h
    have h' := LinearMap.congr_fun h w
    rw [hl, LinearMap.zero_apply, ← map_zero e] at h'
    exact hw (e.injective h')
  · calc
      l (x p) = l (a p) ↔ H x = H a := by
        rw [hl, hl, ← hfactor, ← hfactor, e.injective.eq_iff]
      _ ↔ _ := by rw [hH, hH, sub_left_inj]

private theorem block_fiber_codimension {P : PrimeSpace} (p : P.primes)
    (l : P.Block p →ₗ[P.Scalar p] P.Scalar p) (hl : l ≠ 0) (a : P.Point) :
    IsAffineOfCodimension ((Equation.linear p l hl (l (a p))).points) 1 := by
  classical
  let E : AffineSubset P := ⟨a, Function.update (fun _ => ⊤) p l.ker⟩
  refine ⟨E, ?_, ?_⟩
  · ext x
    change (∀ r, x r - a r ∈ E.direction r) ↔ l (x p) = l (a p)
    constructor
    · intro hx
      simpa [E, LinearMap.mem_ker, map_sub, sub_eq_zero] using hx p
    · intro hx r
      by_cases hr : r = p
      · subst r
        simp [E, LinearMap.mem_ker, map_sub, hx]
      · simp [E, Function.update_of_ne hr]
  · unfold AffineSubset.codimension
    rw [Finset.sum_eq_single p]
    · have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
      rw [Module.finrank_fin_fun] at h
      change P.dimension p - Module.finrank (P.Scalar p) (E.direction p) = 1
      have hd : E.direction p = l.ker := by simp [E]
      rw [hd]
      omega
    · intro r _ hr
      change P.dimension r - Module.finrank (P.Scalar r) (E.direction r) = 0
      have hd : E.direction r = ⊤ := by simp [E, Function.update_of_ne hr]
      rw [hd, finrank_top, Module.finrank_fin_fun, Nat.sub_self]
    · simp

/-- Minimal deficiency forces the pullback of a separating quotient equation to
coincide with the single constraint. -/
theorem singleTableLifting [∀ x, Finite (D x)]
    (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    (hk : ∀ j : I.Index, j = k) (hI : I.Compatible A) (hmin : F.MinimallyDeficient I) :
    F.liftingSet I = ∅ ∨
      ∃ e : Equation F.space.toPrimeSpace,
        e.points = F.liftingSet I ∧ IsAffineOfCodimension (F.liftingSet I) 1 := by
  classical
  by_cases hempty : F.liftingSet I = ∅
  · exact Or.inl hempty
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hmin.1
  let T := I.table k
  let P (i : T.scope) := (F.quotients i.val).space
  let QMap : Hom (Algebra.pi fun i : T.scope => A i.val)
      (Algebra.pi fun i : T.scope => (P i).algebra) :=
    ⟨fun r i => (F.quotients i.val).map (r i),
      fun s r => funext fun i => (F.quotients i.val).map.map_op s (fun j => r j i)⟩
  obtain ⟨Q⟩ := product_presentation P F.space.validArity.1
  let qmap := Q.coordinateIso.toHom.comp QMap
  let restrict : Hom (Algebra.pi fun x => (F.quotients x).space.algebraSpec)
      (Algebra.pi fun i : T.scope => (P i).algebra) :=
    ⟨fun t i => t i.val, fun _ _ => rfl⟩
  let g : Hom F.space.algebra Q.space.algebra :=
    Q.coordinateIso.toHom.comp (restrict.comp F.parametrization)
  have hlift (x : F.space.Point) :
      x ∈ F.liftingSet I ↔ g x ∈ qmap '' T.rows := by
    rw [mem_liftingSet_iff_quotientImage F I k hk]
    constructor
    · rintro ⟨r, hr, he⟩
      exact ⟨r, hr, congrArg Q.coordinateIso he⟩
    · rintro ⟨r, hr, he⟩
      exact ⟨r, hr, Q.coordinateIso.toEquiv.injective he⟩
  have hR : IsSubuniverse Q.space.algebra (qmap '' T.rows) :=
    qmap.isSubuniverse_image (hI k)
  obtain ⟨E, hE⟩ := preserved_isAffine Q.space _ hR ⟨g a, (hlift a).mp ha⟩
  obtain ⟨p, f, hvalid, hfail⟩ := separate_affine E (y := g b) (by
    rw [hE]
    exact fun h => hb ((hlift b).mpr h))
  have haeq : f ((g a) p) = f (E.base p) :=
    hvalid _ (hE ▸ (hlift a).mp ha)
  let R : Set (ScopeTuple D T.scope) := {r | f ((qmap r) p) = f (E.base p)}
  have hsub : T.rows ⊆ R :=
    fun r hr => hvalid (qmap r) (hE ▸ Set.mem_image_of_mem qmap hr)
  have hcomp : (Table.mk T.scope R).Compatible A :=
    qmap.isSubuniverse_preimage (block_fiber_compatible Q.space p f E.base)
  have hrows : T.rows = R := by
    by_contra hne
    have hstrict : T.StrictWeakening A R :=
      ⟨lt_of_le_of_ne hsub hne, hcomp⟩
    have hrestore : b ∈ F.liftingSet (I.replaceByWeakenings A k) := by
      rw [hmin.2 k]
      trivial
    obtain ⟨c, hc, hq⟩ := hrestore
    have hr := (I.replaceByWeakenings_solutions_iff A k c).mp hc |>.2 R hstrict
    have he : qmap (fun i : T.scope => c i.val) = g b :=
      congrArg Q.coordinateIso (funext fun i : T.scope => hq i.val)
    apply hfail
    change f ((qmap (fun i : T.scope => c i.val)) p) = f (E.base p) at hr
    rwa [he] at hr
  have hfiber (x : F.space.Point) :
      x ∈ F.liftingSet I ↔ f ((g x) p) = f ((g a) p) := by
    rw [haeq, hlift x, hrows]
    constructor
    · rintro ⟨r, hr, he⟩
      exact he ▸ hr
    · intro hx
      let r : ScopeTuple D T.scope := fun i =>
        ((F.quotients i.val).map_surjective (F.parametrization x i.val)).choose
      have he : qmap r = g x := congrArg Q.coordinateIso (funext fun i : T.scope =>
        ((F.quotients i.val).map_surjective (F.parametrization x i.val)).choose_spec)
      refine ⟨r, ?_, he⟩
      change f ((qmap r) p) = f (E.base p)
      rwa [he]
  obtain ⟨q, l, hl, he⟩ := scalar_fiber_equation g p f a b (haeq ▸ hfail)
  let e : Equation F.space.toPrimeSpace := .linear q l hl (l (a q))
  have heq : e.points = F.liftingSet I := Set.ext fun x => (he x).trans (hfiber x).symm
  exact Or.inr ⟨e, heq, heq ▸ block_fiber_codimension q l hl a⟩

end TopicsUA.CSP.Affine
