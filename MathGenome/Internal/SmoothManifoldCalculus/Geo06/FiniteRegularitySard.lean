import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularitySard
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldChartNullSets
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UnitInterval

/-!
The proof of the Hausdorff-measure estimate below is adapted from
Project-Navi/takens-formalization at d05c1c0b20d916385059c8fbb9fd643bbaff0abf,
`TakensFormal/ForMathlib/SardMoreira`. The original notices appear at the
corresponding sections. The adaptations consolidate the imports and scopes
into this module and apply the estimate to the real coordinate models.
-/

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Auxiliary theorems about continuous linear maps

Invertibility is eventually preserved in the limit, and estimates for differences of inverses and of
applications.

Mostly about `ContinuousLinearMap.IsInvertible` and `ContinuousLinearMap.inverse`.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/ToMathlib/ContinuousLinearMap.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; granular imports.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open Filter Function Asymptotics Topology

namespace ContinuousLinearMap

namespace IsInvertible

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {α : Type*} {l : Filter α}

/-- If a family of continuous linear maps converges to an invertible continuous linear map,
then the maps are eventually invertible as well. -/
protected theorem eventually [CompleteSpace E]
    {f₀ : E →L[𝕜] F} {f : α → E →L[𝕜] F} (hf₀ : f₀.IsInvertible) (hf : Tendsto f l (𝓝 f₀)) :
    ∀ᶠ x in l, (f x).IsInvertible :=
  hf.eventually <| ContinuousLinearEquiv.isOpen.mem_nhds hf₀

end IsInvertible

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {α : Type*} {l : Filter α}

/-- Consider two families of continuous linear maps, `f a` and `g a`.

Suppose that both of them are eventually invertible along a filter `l`,
and the norms of their inverses are bounded.
Then $$f^{-1}_a - g^{-1}_a = O(f_a - g_a)$$. -/
theorem isBigO_inverse_sub_inverse
    {l : Filter α} {f g : α → E →L[𝕜] F}
    (hf_inv : ∀ᶠ a in l, (f a).IsInvertible)
    (hf_bdd : IsBoundedUnder (· ≤ ·) l (fun a ↦ ‖(f a).inverse‖))
    (hg_inv : ∀ᶠ a in l, (g a).IsInvertible)
    (hg_bdd : IsBoundedUnder (· ≤ ·) l (fun a ↦ ‖(g a).inverse‖)) :
    (fun a ↦ (f a).inverse - (g a).inverse) =O[l] (fun a ↦ f a - g a) := calc
  _ =ᶠ[l] fun a ↦ (f a).inverse ∘L (g a - f a) ∘L (g a).inverse := by
    filter_upwards [hf_inv, hg_inv] with a hfa hga
    simp [hfa, hga, ← comp_assoc]
  _ =O[l] fun a ↦ ‖(f a).inverse‖ * ‖g a - f a‖ * ‖(g a).inverse‖ := .of_norm_le fun a ↦ by
    grw [opNorm_comp_le, opNorm_comp_le, mul_assoc]
  _ =O[l] (fun a ↦ f a - g a) := by
    simpa [norm_sub_rev] using (hf_bdd.isBigO_one ℝ).norm_left.mul
      (isBigO_refl (fun a ↦ ‖g a - f a‖) _) |>.mul (hg_bdd.isBigO_one ℝ).norm_left

theorem apply_sub_apply_isBigO {α 𝕜 𝕝 E F G : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕝]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕝 F]
    [NormedAddCommGroup G]
    {σ : 𝕜 →+* 𝕝} [RingHomIsometric σ]
    {f₁ f₂ : α → E →SL[σ] F} {g₁ g₂ : α → E} {B : α → G} {l : Filter α}
    (hf_bdd : l.IsBoundedUnder (· ≤ ·) (‖f₁ ·‖))
    (hf_sub : (fun a ↦ f₁ a - f₂ a) =O[l] B)
    (hg_bdd : l.IsBoundedUnder (· ≤ ·) (‖g₂ ·‖))
    (hg_sub : (fun a ↦ g₁ a - g₂ a) =O[l] B) :
    (fun a ↦ f₁ a (g₁ a) - f₂ a (g₂ a)) =O[l] B := calc
  _ = (fun a ↦ (f₁ a (g₁ a) - f₁ a (g₂ a)) + (f₁ a (g₂ a) - f₂ a (g₂ a))) := by simp
  _ =O[l] B := by
    refine .add ?_ ?_
    · simp only [← map_sub]
      refine .trans (.of_norm_le fun _ ↦ le_opNorm _ _) ?_
      simpa using hf_bdd.isBigO_one ℝ |>.norm_left |>.mul hg_sub.norm_norm
    · simp only [← _root_.sub_apply]
      refine .trans (.of_norm_le fun _ ↦ le_opNorm _ _) ?_
      simpa using hf_sub.norm_norm.mul (hg_bdd.isBigO_one ℝ).norm_left

end ContinuousLinearMap

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Derivatives of local inverses and Faà di Bruno estimates

Iterated derivatives of the inverse of a local homeomorphism and big-O estimates for compositions
along ordered finpartitions.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/ContDiff.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; granular imports.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped unitInterval Topology NNReal Classical
open Function Asymptotics Filter Set

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {s : Set E}

section NWithTopENat
variable {n : WithTop ℕ∞} {k : ℕ} {a : E}

theorem ContDiffOn.continuousAt_iteratedFDerivWithin (hf : ContDiffOn 𝕜 n f s)
    (hs : UniqueDiffOn 𝕜 s) (ha : s ∈ 𝓝 a) (hk : k ≤ n) :
    ContinuousAt (iteratedFDerivWithin 𝕜 k f s) a :=
  (hf.continuousOn_iteratedFDerivWithin hk hs).continuousAt ha

theorem ContDiffAt.eventually_isInvertible_fderiv [CompleteSpace E] (hf : ContDiffAt 𝕜 n f a)
    (ha : (fderiv 𝕜 f a).IsInvertible) (hn : n ≠ 0) :
    ∀ᶠ x in 𝓝 a, (fderiv 𝕜 f x).IsInvertible :=
  ha.eventually <| hf.continuousAt_fderiv hn

end NWithTopENat

namespace OrderedFinpartition

variable {n : ℕ} (c : OrderedFinpartition n)

@[simp]
theorem sum_partSize : ∑ i, c.partSize i = n := calc
  ∑ i, c.partSize i = Fintype.card (Σ i, Fin (c.partSize i)) := by simp
  _ = n := by rw [Fintype.card_congr c.equivSigma, Fintype.card_fin]

@[simp]
theorem length_eq_zero : c.length = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ nonpos_iff_eq_zero.mp <| h ▸ c.length_le⟩
  rw [← c.sum_partSize, Finset.sum_eq_zero]
  simp [(c.partSize_pos _).ne', h]

@[simp] theorem length_pos_iff : 0 < c.length ↔ 0 < n := by simp [pos_iff_ne_zero]

theorem length_eq_iff : c.length = n ↔ c = atomic n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have H₀ := c.sum_partSize
  cases c with | _ length partSize partSize_pos emb emb_strictMono parts_strictMono disjoint cover
  dsimp at *
  subst h
  obtain rfl : partSize = fun _ ↦ 1 := by
    suffices ∀ i ∈ Finset.univ, 1 = partSize i by simpa [eq_comm, funext_iff] using this
    rw [← Finset.sum_eq_sum_iff_of_le]
    · simp [H₀]
    · exact fun i _ ↦ partSize_pos i
  obtain rfl : emb = fun i _ ↦ i := by
    suffices ∀ i, emb i 0 = i by
      ext i j : 2
      convert this i
    rw [← funext_iff, ← StrictMono.range_inj_of_wellFoundedLT, Surjective.range_eq,
      Surjective.range_eq]
    exacts [surjective_id, Finite.surjective_of_injective parts_strictMono.injective,
      parts_strictMono, strictMono_id]
  rfl

theorem length_lt_iff : c.length < n ↔ c ≠ atomic n := by
  rw [c.length_le.lt_iff_ne]
  exact c.length_eq_iff.not

theorem compContinuousLinearMap_compAlongOrderedFinpartition_left
    {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (f : F [×c.length]→L[𝕜] G) (g : ∀ i, E [×c.partSize i]→L[𝕜] F) (h : H →L[𝕜] E) :
    (c.compAlongOrderedFinpartition f g).compContinuousLinearMap (fun _ ↦ h) =
      c.compAlongOrderedFinpartition f fun i ↦ (g i).compContinuousLinearMap fun _ ↦ h := by
  ext
  simp [applyOrderedFinpartition_apply, Function.comp_def]

variable
    {α : Type*} {l : Filter α} {p₁ p₂ : α → F [×c.length]→L[𝕜] G}
    {q₁ q₂ : α → ∀ m, E [×c.partSize m]→L[𝕜] F} {B : α → ℝ} {i : ℕ}

theorem compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_isBigO
    (hp_bdd : l.IsBoundedUnder (· ≤ ·) (‖p₁ ·‖))
    (hpB : (fun x ↦ p₁ x - p₂ x) =O[l] B)
    (hq₁_bdd : ∀ m, l.IsBoundedUnder (· ≤ ·) (‖q₁ · m‖))
    (hq₂_bdd : ∀ m, l.IsBoundedUnder (· ≤ ·) (‖q₂ · m‖))
    (hqB : ∀ m, (fun x ↦ q₁ x m - q₂ x m) =O[l] B) :
    (fun x ↦ (c.compAlongOrderedFinpartition (p₁ x) fun m ↦ q₁ x m) -
        c.compAlongOrderedFinpartition (p₂ x) fun m ↦ q₂ x m) =O[l] B := by
  refine .trans (.of_norm_le fun _ ↦
    c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le ..) ?_
  refine .add ?_ ?_
  · have hq : (fun x ↦ q₁ x - q₂ x) =O[l] B := isBigO_pi.2 hqB
    have h₁ : (fun x ↦ q₁ x) =O[l] (fun _ ↦ (1 : ℝ)) :=
      isBigO_pi.2 fun m ↦ (isBigO_one_iff ℝ).2 (hq₁_bdd m)
    have h₂ : (fun x ↦ q₂ x) =O[l] (fun _ ↦ (1 : ℝ)) :=
      isBigO_pi.2 fun m ↦ (isBigO_one_iff ℝ).2 (hq₂_bdd m)
    have H := ((h₁.prod_left h₂).norm_left.pow (c.length - 1)).mul hq.norm_left
    simpa [mul_assoc] using ((isBigO_one_iff ℝ).2 hp_bdd).norm_left.mul <|
      H.const_mul_left c.length
  · have H₂ : ∀ i, (q₂ · i) =O[l] (1 : α → ℝ) := fun i ↦ (hq₂_bdd i).isBigO_one ℝ
    simpa using hpB.norm_left.mul <| .finsetProd fun i _ ↦ (H₂ i).norm_left

end OrderedFinpartition

namespace FormalMultilinearSeries

/-- The formal Taylor series of a left inverse of a map with Taylor series `p` at `x`,
defined by recursion on the degree. -/
noncomputable def taylorLeftInv (p : FormalMultilinearSeries 𝕜 E F) (x : E) :
    FormalMultilinearSeries 𝕜 F E := fun n ↦
  FormalMultilinearSeries.id 𝕜 E x n -
    ∑ c : {c : OrderedFinpartition n // c.length < n},
      c.val.compAlongOrderedFinpartition (taylorLeftInv p x c.val.length)
        (fun m ↦ p (c.val.partSize m)) |>.compContinuousLinearMap fun _ ↦
          continuousMultilinearCurryFin1 𝕜 E F (p 1) |>.inverse

@[simp]
theorem taylorLeftInv_coeff_zero (p : FormalMultilinearSeries 𝕜 E F) (x : E) :
    p.taylorLeftInv x 0 = .uncurry0 𝕜 F x := by
  have : IsEmpty {c : OrderedFinpartition 0 // c.length < 0} := by constructor; simp
  rw [taylorLeftInv, Fintype.sum_empty]
  ext
  simp

end FormalMultilinearSeries

variable {n : WithTop ℕ∞}

@[simp]
theorem ftaylorSeries_id (x : E) : ftaylorSeries 𝕜 id x = .id 𝕜 E x := by
  unfold ftaylorSeries
  ext (_ | _ | n) v <;> simp [iteratedFDeriv_succ_apply_right, FormalMultilinearSeries.id]

theorem ContinuousLinearMap.IsInvertible.hasFDerivAt {f : E → F} {x : E}
    (h : (fderiv 𝕜 f x).IsInvertible) : HasFDerivAt f (h.choose : E →L[𝕜] F) x := by
  rw [h.choose_spec]
  exact differentiableAt_of_isInvertible_fderiv h |>.hasFDerivAt

theorem OpenPartialHomeomorph.hasFDerivAt_symm_inverse (f : OpenPartialHomeomorph E F) {y : F}
    (hy : y ∈ f.target) (hf' : (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    HasFDerivAt f.symm (fderiv 𝕜 f (f.symm y)).inverse y := by
  rw [ContinuousLinearMap.inverse, dite_eq_left hf']
  exact hf'.hasFDerivAt.of_local_left_inverse (f.symm.continuousAt hy)
    <| f.eventually_right_inverse hy

theorem OpenPartialHomeomorph.fderiv_symm (f : OpenPartialHomeomorph E F) {y : F}
    (hy : y ∈ f.target) (hf' : (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    fderiv 𝕜 f.symm y = (fderiv 𝕜 f (f.symm y)).inverse :=
  f.hasFDerivAt_symm_inverse hy hf' |>.fderiv

theorem OpenPartialHomeomorph.bijective_fderiv_symm (f : OpenPartialHomeomorph E F) {y : F}
    (hy : y ∈ f.target) (hf' : (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    Bijective (fderiv 𝕜 f.symm y) := by
  rw [f.fderiv_symm hy hf']
  exact hf'.inverse.bijective

theorem OpenPartialHomeomorph.surjective_fderiv_symm (f : OpenPartialHomeomorph E F) {y : F}
    (hy : y ∈ f.target) (hf' : (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    Surjective (fderiv 𝕜 f.symm y) :=
  f.bijective_fderiv_symm hy hf' |>.surjective

theorem OpenPartialHomeomorph.injective_fderiv_symm (f : OpenPartialHomeomorph E F) {y : F}
    (hy : y ∈ f.target) (hf' : (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    Injective (fderiv 𝕜 f.symm y) :=
  f.bijective_fderiv_symm hy hf' |>.injective

theorem OpenPartialHomeomorph.contDiffAt_symm' [CompleteSpace E] (f : OpenPartialHomeomorph E F)
    {a : F} (ha : a ∈ f.target) (hf' : (fderiv 𝕜 f (f.symm a)).IsInvertible)
    (hf : ContDiffAt 𝕜 n f (f.symm a)) : ContDiffAt 𝕜 n f.symm a := by
  exact f.contDiffAt_symm ha hf'.hasFDerivAt hf

theorem iteratedFDeriv_one_eq (f : E → F) (x : E) :
    iteratedFDeriv 𝕜 1 f x = (continuousMultilinearCurryFin1 𝕜 E F).symm (fderiv 𝕜 f x) := by
  ext; simp

theorem OpenPartialHomeomorph.iteratedFDeriv_symm_eq_rec [CompleteSpace E]
    (f : OpenPartialHomeomorph E F) {y : F} (hy : y ∈ f.target) (hf : ContDiffAt 𝕜 n f (f.symm y))
    {i : ℕ} (hi : i ≤ n) (hf' : 0 < i → (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    iteratedFDeriv 𝕜 i f.symm y =
      (FormalMultilinearSeries.id 𝕜 E (f.symm y) i -
        ∑ c ≠ OrderedFinpartition.atomic i,
          c.compAlongOrderedFinpartition (iteratedFDeriv 𝕜 c.length f.symm y)
            (fun m ↦ iteratedFDeriv 𝕜 (c.partSize m) f (f.symm y))).compContinuousLinearMap
      fun _ ↦ fderiv 𝕜 f.symm y := by
  rcases i.eq_zero_or_pos with rfl | hi₀
  · ext
    simp
  · specialize hf' hi₀
    rcases hf' with ⟨f', hf'⟩
    replace hf' : HasFDerivAt f (f' : E →L[𝕜] F) (f.symm y) :=
      hf' ▸ (hf.of_le hi |>.differentiableAt <| mod_cast hi₀.ne').hasFDerivAt
    have H₁ : f.source ∈ 𝓝 (f.symm y) := f.open_source.mem_nhds <| f.mapsTo_symm hy
    have H₂ : ContDiffAt 𝕜 n f.symm (f (f.symm y)) := by
      rw [f.rightInvOn hy]
      exact f.contDiffAt_symm hy hf' hf
    have H₃ := calc
      (ftaylorSeries 𝕜 f.symm y).taylorComp (ftaylorSeries 𝕜 f (f.symm y)) i
      _ =  iteratedFDeriv 𝕜 i (f.symm ∘ f) (f.symm y) := by
        rw [iteratedFDeriv_comp H₂ hf hi, f.rightInvOn hy]
      _ = iteratedFDeriv 𝕜 i id (f.symm y) := by
        refine (EventuallyEq.iteratedFDeriv _ ?_ _).self_of_nhds
        filter_upwards [H₁] using f.leftInvOn
      _ = FormalMultilinearSeries.id 𝕜 E (f.symm y) i := by
        rw [← ftaylorSeries_id, ftaylorSeries]
    simp only [← H₃, FormalMultilinearSeries.taylorComp,
      FormalMultilinearSeries.compAlongOrderedFinpartition]
    rw [Fintype.sum_eq_add_sum_compl (OrderedFinpartition.atomic i), Finset.compl_singleton]
    ext v
    simp +unfoldPartialApp [OrderedFinpartition.applyOrderedFinpartition, ftaylorSeries,
      (f.hasFDerivAt_symm hy hf').fderiv]
    change _ = iteratedFDeriv 𝕜 i f.symm y fun m ↦
      iteratedFDeriv 𝕜 1 f (f.symm y) ((fun i ↦ f'.symm (v i)) ∘ fun _ ↦ m)
    refine congrArg _ (funext fun m ↦ ?_)
    rw [iteratedFDeriv_one_apply, hf'.fderiv]
    simp

theorem OpenPartialHomeomorph.iteratedFDeriv_symm_eq_taylorLeftInv [CompleteSpace E]
    (f : OpenPartialHomeomorph E F) {y : F} (hy : y ∈ f.target) (hf : ContDiffAt 𝕜 n f (f.symm y))
    {i : ℕ} (hi : i ≤ n) (hf' : 0 < i → (fderiv 𝕜 f (f.symm y)).IsInvertible) :
    iteratedFDeriv 𝕜 i f.symm y =
      (ftaylorSeries 𝕜 f (f.symm y)).taylorLeftInv (f.symm y) i := by
  fun_induction FormalMultilinearSeries.taylorLeftInv with | case1 i ih => ?_
  have H (c : OrderedFinpartition i) :
      c ∈ Finset.univ.erase (OrderedFinpartition.atomic i) ↔ c.length < i := by
    simp [OrderedFinpartition.length_lt_iff]
  rw [f.iteratedFDeriv_symm_eq_rec hy hf hi hf', Finset.sum_subtype (F := inferInstance) _ H]
  congr 3 with c : 1
  rw [ih]
  · simp [ftaylorSeries]
  · exact le_trans (mod_cast c.2.le) hi
  · exact fun hc ↦ hf' <| hc.trans c.2
  · simp [ftaylorSeries, iteratedFDeriv_one_eq, f.fderiv_symm hy (hf' c.pos)]

namespace FormalMultilinearSeries

variable
    {α : Type*} {l : Filter α} {p₁ p₂ : α → FormalMultilinearSeries 𝕜 F G}
    {q₁ q₂ : α → FormalMultilinearSeries 𝕜 E F} {B : α → ℝ} {i n : ℕ}

theorem compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_isBigO
    (hp_bdd : ∀ k ≤ n, l.IsBoundedUnder (· ≤ ·) (‖p₁ · k‖))
    (hpB : ∀ k ≤ n, (fun x ↦ p₁ x k - p₂ x k) =O[l] B)
    (hq₁_bdd : ∀ k ≤ n, l.IsBoundedUnder (· ≤ ·) (‖q₁ · k‖))
    (hq₂_bdd : ∀ k ≤ n, l.IsBoundedUnder (· ≤ ·) (‖q₂ · k‖))
    (hqB : ∀ k ≤ n, (fun x ↦ q₁ x k - q₂ x k) =O[l] B)
    (c : OrderedFinpartition n) :
    (fun x ↦ (p₁ x).compAlongOrderedFinpartition (q₁ x) c -
      (p₂ x).compAlongOrderedFinpartition (q₂ x) c) =O[l] B := by
  apply c.compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_isBigO
  exacts [hp_bdd _ c.length_le, hpB _ c.length_le, fun _ ↦ hq₁_bdd _ (c.partSize_le _),
    fun _ ↦ hq₂_bdd _ (c.partSize_le _), fun _ ↦ hqB _ (c.partSize_le _)]

end FormalMultilinearSeries

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Auxiliary theorems about continuous multilinear maps

Algebraic identities and big-O estimates for products and compositions of continuous multilinear
maps.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/ContinuousMultilinearMap.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; granular imports.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped Asymptotics BigOperators

namespace ContinuousMultilinearMap

section AddMonoid

variable {ι R : Type*} {E : ι → Type*} {F G : Type*}
    [Semiring R] [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    [AddCommMonoid G] [Module R G] [TopologicalSpace G]

theorem prod_add_prod [ContinuousAdd F] [ContinuousAdd G] (f₁ f₂ : ContinuousMultilinearMap R E F)
    (g₁ g₂ : ContinuousMultilinearMap R E G) :
    f₁.prod g₁ + f₂.prod g₂ = (f₁ + f₂).prod (g₁ + g₂) :=
  rfl

theorem compContinuousLinearMap_sum_left {E' : ι → Type*} [∀ i, AddCommMonoid (E' i)]
    [∀ i, Module R (E' i)] [∀ i, TopologicalSpace (E' i)] [ContinuousAdd F]
    {ι' : Type*} (s : Finset ι')
    (f : ι' → ContinuousMultilinearMap R E F) (g : ∀ i, E' i →L[R] E i) :
    (∑ i ∈ s, f i).compContinuousLinearMap g = ∑ i ∈ s, (f i).compContinuousLinearMap g := by
  ext; simp

end AddMonoid

section AddCommGroup

variable {ι R : Type*} {E : ι → Type*} {F G : Type*}
    [Ring R] [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommGroup F] [Module R F] [TopologicalSpace F]
    [AddCommGroup G] [Module R G] [TopologicalSpace G]

theorem prod_sub_prod [IsTopologicalAddGroup F] [IsTopologicalAddGroup G]
     (f₁ f₂ : ContinuousMultilinearMap R E F) (g₁ g₂ : ContinuousMultilinearMap R E G) :
    f₁.prod g₁ - f₂.prod g₂ = (f₁ - f₂).prod (g₁ - g₂) :=
  rfl

@[simp]
theorem compContinuousLinearMap_neg_left {E' : ι → Type*} [∀ i, AddCommGroup (E' i)]
    [∀ i, Module R (E' i)] [∀ i, TopologicalSpace (E' i)] [IsTopologicalAddGroup F]
    (f : ContinuousMultilinearMap R E F) (g : ∀ i, E' i →L[R] E i) :
    (-f).compContinuousLinearMap g = -f.compContinuousLinearMap g := by
  ext; simp

theorem compContinuousLinearMap_sub {E' : ι → Type*} [∀ i, AddCommGroup (E' i)]
    [∀ i, Module R (E' i)] [∀ i, TopologicalSpace (E' i)] [IsTopologicalAddGroup F]
    (f g : ContinuousMultilinearMap R E F) (h : ∀ i, E' i →L[R] E i) :
    (f - g).compContinuousLinearMap h =
      f.compContinuousLinearMap h - g.compContinuousLinearMap h := by
  ext; simp

end AddCommGroup

variable {ι α 𝕜 : Type*} {E F : ι → Type*} {G H : Type*}
  [NontriviallyNormedField 𝕜] [Fintype ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H]

theorem const_apply_sub_const_apply_isBigO (f : ContinuousMultilinearMap 𝕜 E G)
    {g₁ g₂ : α → ∀ i, E i} {B : α → H} {l : Filter α}
    (hg₁ : ∀ i, l.IsBoundedUnder (· ≤ ·) (‖g₁ · i‖))
    (hg₂ : ∀ i, l.IsBoundedUnder (· ≤ ·) (‖g₂ · i‖))
    (hsub : ∀ i, (fun a ↦ g₁ a i - g₂ a i) =O[l] B) :
    (fun a ↦ f (g₁ a) - f (g₂ a)) =O[l] B := by
  refine .trans (.of_norm_le fun _ ↦ norm_image_sub_le _ _ _) ?_
  have hsub' : (fun a ↦ g₁ a - g₂ a) =O[l] B := Asymptotics.isBigO_pi.2 hsub
  have h₁ : (fun a ↦ g₁ a) =O[l] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_pi.2 fun i ↦ (Asymptotics.isBigO_one_iff ℝ).2 (hg₁ i)
  have h₂ : (fun a ↦ g₂ a) =O[l] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_pi.2 fun i ↦ (Asymptotics.isBigO_one_iff ℝ).2 (hg₂ i)
  simpa using h₁.prod_left h₂ |>.norm_left |>.pow (Fintype.card ι - 1)
    |>.const_mul_left (‖f‖ * Fintype.card ι) |>.mul hsub'.norm_norm

@[simp]
theorem compContinuousLinearMapContinuousMultilinear_apply (f : ∀ i, E i →L[𝕜] F i) :
    compContinuousLinearMapContinuousMultilinear 𝕜 E F G f = compContinuousLinearMapL f :=
  rfl

theorem compContinuousLinearMap_sub_compContinuousLinearMap_isBigO
    {f₁ f₂ : α → ContinuousMultilinearMap 𝕜 F G} {g₁ g₂ : α → ∀ i, E i →L[𝕜] F i}
    {l : Filter α} {B : α → H}
    (hf₂_bdd : l.IsBoundedUnder (· ≤ ·) (‖f₂ ·‖))
    (hf_sub : (fun a ↦ f₁ a - f₂ a) =O[l] B)
    (hg₁_bdd : ∀ i, l.IsBoundedUnder (· ≤ ·) (‖g₁ · i‖))
    (hg₂_bdd : ∀ i, l.IsBoundedUnder (· ≤ ·) (‖g₂ · i‖))
    (hg_sub : ∀ i, (fun a ↦ g₁ a i - g₂ a i) =O[l] B) :
    (fun a ↦ (f₁ a).compContinuousLinearMap (g₁ a) -
      (f₂ a).compContinuousLinearMap (g₂ a)) =O[l] B := by
  simp only [← compContinuousLinearMapL_apply, ← compContinuousLinearMapContinuousMultilinear_apply]
  apply ContinuousLinearMap.apply_sub_apply_isBigO
  · simp only [compContinuousLinearMapContinuousMultilinear_apply]
    refine .mono_le ?_ (.of_forall fun _ ↦ norm_compContinuousLinearMapL_le _ _)
    simp only [← Asymptotics.isBigO_one_iff ℝ] at hg₁_bdd
    simpa using Asymptotics.IsBigO.finsetProd fun i (_ : i ∈ Finset.univ) ↦ (hg₁_bdd i).norm_left
  · apply const_apply_sub_const_apply_isBigO
    · exact hg₁_bdd
    · exact hg₂_bdd
    · exact hg_sub
  · exact hf₂_bdd
  · exact hf_sub

end ContinuousMultilinearMap

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Pointwise Hölder regularity of local inverses

If a local homeomorphism `f` is `C^{k+(α)}` at `f.symm a` in the sense of Mathlib's
`ContDiffPointwiseHolderAt` and has invertible derivative there, then `f.symm` is `C^{k+(α)}`
at `a`.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/ContDiffMoreiraHolder.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1. The predicate
`ContDiffMoreiraHolderAt` and its basic API were upstreamed to Mathlib as
`ContDiffPointwiseHolderAt` (`Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise`); this file keeps
only the theorem about local inverses, which Mathlib lacks.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped unitInterval Topology NNReal
open Asymptotics Filter Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f` has derivative `f'` at `x` and `f'` is antilipschitz, then `x' - x = O(f x' - f x)` as
`x' → x`. This replaces a Mathlib lemma that was removed after the upstream pin. -/
theorem HasFDerivAt.isBigO_sub_rev_of_antilipschitz {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) {C : ℝ≥0} (hC : AntilipschitzWith C f') :
    (fun x' ↦ x' - x) =O[𝓝 x] fun x' ↦ f x' - f x := by
  have A : (fun z ↦ z - x) =O[𝓝 x] fun z ↦ f' (z - x) :=
    isBigO_iff.mpr ⟨C, Eventually.of_forall fun z ↦ hC.le_mul_norm (map_zero f') (z - x)⟩
  have B : (fun z ↦ f z - f x) ~[𝓝 x] fun z ↦ f' (z - x) := hf.isLittleO.trans_isBigO A
  exact A.trans B.isBigO_symm

theorem OpenPartialHomeomorph.contDiffPointwiseHolderAt_symm [CompleteSpace E] {k : ℕ} {α : I}
    (f : OpenPartialHomeomorph E F) {a : F} (ha : a ∈ f.target)
    (hf' : (fderiv ℝ f (f.symm a)).IsInvertible)
    (hf : ContDiffPointwiseHolderAt k α f (f.symm a)) :
    ContDiffPointwiseHolderAt k α f.symm a where
  contDiffAt := contDiffAt_symm' f ha hf' hf.contDiffAt
  isBigO := by
    have hrpow : (‖· - a‖) =O[𝓝 a] (‖· - a‖ ^ (α : ℝ)) :=
      (IsBigO.id_rpow_of_le_one α.2.2).comp_tendsto <| tendsto_norm_sub_self_nhdsGE _
    rcases eq_or_ne k 0 with rfl | hk₀
    · calc
        _ =O[𝓝 a] fun x ↦ f.symm x - f.symm a := by
          refine isBigO_of_le _ fun x ↦ ?_
          simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
            LinearIsometryEquiv.norm_map, le_refl]
        _ =O[𝓝 a] fun x ↦ ‖f (f.symm x) - f (f.symm a)‖ := by
          simpa [Function.comp_def] using (hf'.hasFDerivAt.isBigO_sub_rev_of_antilipschitz
            hf'.choose.antilipschitz).comp_tendsto (f.continuousAt_symm ha)
        _ =ᶠ[𝓝 a] fun x ↦ ‖x - a‖ := by
          filter_upwards [f.eventually_right_inverse ha] with x hx
          simp [hx, ha]
        _ =O[𝓝 a] fun x ↦ ‖x - a‖ ^ (α : ℝ) := hrpow
    · have hinv : ∀ᶠ x in 𝓝 (f.symm a), (fderiv ℝ f x).IsInvertible :=
        (hf.contDiffAt.continuousAt_fderiv <| mod_cast hk₀).eventually <|
           ContinuousLinearEquiv.isOpen.mem_nhds hf'
      have hinv' : ∀ᶠ x in 𝓝 a, (fderiv ℝ f (f.symm x)).IsInvertible :=
        f.continuousAt_symm ha |>.eventually hinv
      have hfderiv_isBigO :
          (fun x ↦ fderiv ℝ f.symm x - fderiv ℝ f.symm a) =O[𝓝 a]
            fun x ↦ fderiv ℝ f (f.symm x) - fderiv ℝ f (f.symm a) := by
        refine EventuallyEq.trans_isBigO ?_
          (ContinuousLinearMap.isBigO_inverse_sub_inverse hinv' ?_ ?_ ?_)
        · filter_upwards [f.continuousAt_symm ha hinv, f.open_target.mem_nhds ha] with x hfx hx
          rw [f.fderiv_symm hx hfx, f.fderiv_symm ha hf']
        · refine f.contDiffAt_symm' ha hf' hf.contDiffAt |>.continuousAt_fderiv (mod_cast hk₀)
            |>.norm |>.isBoundedUnder_le |>.mono_le ?_
          filter_upwards [hinv', f.open_target.mem_nhds ha] with x hfx hx
          simp [f.fderiv_symm hx hfx]
        · simp [hinv.self_of_nhds]
        · apply isBoundedUnder_const
      have hsymm_isBigO : (f.symm · - f.symm a) =O[𝓝 a] (· - a) := by
        simpa using f.hasFDerivAt_symm ha hf'.hasFDerivAt |>.isBigO_sub
      have hsymm_rpow_isBigO : (‖f.symm · - f.symm a‖ ^ (α : ℝ)) =O[𝓝 a] (‖· - a‖ ^ (α : ℝ)) :=
        hsymm_isBigO.norm_norm.rpow α.2.1 (by simp [EventuallyLE])
      obtain rfl | hk₁ : k = 1 ∨ 1 < k := by grind
      · calc
          _ =O[𝓝 a] fun x ↦ fderiv ℝ f.symm x - fderiv ℝ f.symm a :=
            .of_norm_left <| by simp [iteratedFDeriv_one_eq, ← map_sub, isBigO_refl]
          _ =O[𝓝 a] fun x ↦ fderiv ℝ f (f.symm x) - fderiv ℝ f (f.symm a) := hfderiv_isBigO
          _ =O[𝓝 a] fun x ↦ ‖f.symm x - f.symm a‖ ^ (α : ℝ) := by
            simpa [iteratedFDeriv_one_eq, ← map_sub, Function.comp_def]
              using hf.isBigO.comp_tendsto (f.continuousAt_symm ha) |>.norm_left
          _ =O[𝓝 a] fun x ↦ ‖x - a‖ ^ (α : ℝ) := hsymm_rpow_isBigO
      · calc
          (fun x ↦ iteratedFDeriv ℝ k f.symm x - iteratedFDeriv ℝ k f.symm a)
            =ᶠ[𝓝 a] fun x ↦
              (FormalMultilinearSeries.id ℝ E (f.symm x) k -
                ∑ c ≠ OrderedFinpartition.atomic k,
                  c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f.symm x)
                    (fun m ↦ iteratedFDeriv ℝ (c.partSize m) f (f.symm x))).compContinuousLinearMap
                      (fun _ ↦ fderiv ℝ f.symm x) -
              (FormalMultilinearSeries.id ℝ E (f.symm a) k -
                ∑ c ≠ OrderedFinpartition.atomic k,
                  c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f.symm a)
                    (fun m ↦ iteratedFDeriv ℝ (c.partSize m) f (f.symm a))).compContinuousLinearMap
                      (fun _ ↦ fderiv ℝ f.symm a) := by
            rw [← f.symm.symm_map_nhds_eq ha, f.symm_symm, eventuallyEq_map]
            filter_upwards [hf.contDiffAt.eventually (by simp),
              f.open_source.mem_nhds (f.mapsTo_symm ha), hinv]
              with x hx hfx hinv
            simp only [Function.comp_apply]
            rw [f.iteratedFDeriv_symm_eq_rec ha hf.contDiffAt le_rfl (fun _ ↦ hf'),
              f.iteratedFDeriv_symm_eq_rec (f.mapsTo hfx) (by simpa [hfx]) le_rfl (by simp [*])]
          _ = fun x ↦
            -∑ c ≠ OrderedFinpartition.atomic k,
              ((c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f.symm x)
                (fun m ↦ iteratedFDeriv ℝ (c.partSize m) f (f.symm x))).compContinuousLinearMap
                  (fun _ ↦ fderiv ℝ f.symm x) -
                (c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f.symm a)
                  (fun m ↦ iteratedFDeriv ℝ (c.partSize m) f (f.symm a))).compContinuousLinearMap
                    (fun _ ↦ fderiv ℝ f.symm a)) := by
            simp only [hk₁, FormalMultilinearSeries.id_apply_of_one_lt, zero_sub, neg_sub_neg,
              Finset.sum_sub_distrib, ContinuousMultilinearMap.compContinuousLinearMap_neg_left,
              ContinuousMultilinearMap.compContinuousLinearMap_sum_left, neg_sub]
          _ =O[𝓝 a] fun x ↦ ‖x - a‖ ^ (α : ℝ) := .neg_left <| .fun_sum fun c hc ↦ ?_
        simp only [OrderedFinpartition.compContinuousLinearMap_compAlongOrderedFinpartition_left]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ← c.length_lt_iff] at hc
        apply c.compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_isBigO
        · exact f.contDiffAt_symm' ha hf' hf.contDiffAt
            |>.continuousAt_iteratedFDeriv (mod_cast hc.le) |>.norm |>.isBoundedUnder_le
        · refine .trans (.norm_right ?_) hrpow
          exact f.contDiffAt_symm' ha hf' hf.contDiffAt
            |>.differentiableAt_iteratedFDeriv (mod_cast hc) |>.isBigO_sub
        · intro m
          refine (ContinuousAt.tendsto <| .norm ?_).isBoundedUnder_le
          simp only [← ContinuousMultilinearMap.compContinuousLinearMapL_apply]
          refine .clm_apply ?_ ?_
          · refine map_continuous
              (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ _ _ _)
              |>.continuousAt.comp ?_
            refine continuousAt_pi.2 fun _ ↦ ?_
            exact f.contDiffAt_symm' ha hf' hf.contDiffAt |>.continuousAt_fderiv (mod_cast hk₀)
          · refine hf.contDiffAt.continuousAt_iteratedFDeriv (mod_cast c.partSize_le _) |>.comp ?_
            exact f.continuousAt_symm ha
        · exact fun _ ↦ isBoundedUnder_const
        · intro m
          apply ContinuousMultilinearMap.compContinuousLinearMap_sub_compContinuousLinearMap_isBigO
          · apply isBoundedUnder_const
          · exact (hf.of_order_le (c.partSize_le m) |>.isBigO |>.comp_tendsto <|
              f.continuousAt_symm ha) |>.trans hsymm_rpow_isBigO
          · intro i
            exact f.contDiffAt_symm' ha hf' hf.contDiffAt |>.continuousAt_fderiv (mod_cast hk₀)
              |>.norm |>.isBoundedUnder_le
          · exact fun _ ↦ isBoundedUnder_const
          · refine fun i ↦ hfderiv_isBigO.trans (.trans (.trans ?_ hsymm_isBigO.norm_right) hrpow)
            exact hf.contDiffAt.fderiv_right (mod_cast hk₁) |>.differentiableAt one_ne_zero
              |>.isBigO_sub |>.comp_tendsto <| f.continuousAt_symm ha

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Rank of a map whose first component is a projection

The rank of `x ↦ (x.1, f x)` on `E × F` is `dim E` plus the rank of `f` restricted to `F`.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/LinearAlgebra.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; granular imports.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open Function
open Module (finrank)

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  [AddCommGroup H] [Module ℝ H]


namespace LinearMap

theorem rank_prod_fst (f : E × F →ₗ[ℝ] G) :
    rank (prod (fst ℝ E F) f) = (Module.rank ℝ E).lift + (f ∘ₗ inr ℝ E F).rank.lift := by
  -- The range of the product map is isomorphic
  -- to the direct sum of the ranges of the first projection and the function f.
  have h_range : range (prod (fst ℝ E F) f) ≃ₗ[ℝ] E × range (f ∘ₗ (inr ℝ E F)) := by
    refine LinearEquiv.ofBijective ?_ ⟨?_, ?_⟩;
    · refine prod (fst ℝ _ _ ∘ₗ Submodule.subtype _)
        (codRestrict _ ((snd _ _ _ - f ∘ₗ inl _ _ _ ∘ₗ fst _ _ _) ∘ₗ Submodule.subtype _) ?_)
      rintro ⟨_, ⟨x, y⟩, rfl⟩
      simp [← map_sub]
    · rintro ⟨_, ⟨x, y⟩, rfl⟩ ⟨_, ⟨x', y'⟩, rfl⟩ h
      obtain rfl : x = x' := by simpa using congr($h |>.1)
      simp_all [← Subtype.val_inj]
    · rintro ⟨x, _, y, rfl⟩
      refine ⟨⟨_, (x, y), rfl⟩, ?_⟩
      simp [← Subtype.val_inj, ← map_sub]
  simpa using h_range.lift_rank_eq

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem finrank_range_prod_fst (f : E × F →ₗ[ℝ] G) :
    finrank ℝ (range <| prod (fst ℝ E F) f) =
      Module.finrank ℝ E + finrank ℝ (range <| f ∘ₗ inr ℝ E F) := by
  rw [Module.finrank, ← LinearMap.rank, rank_prod_fst, Cardinal.toNat_add] <;>
    simp [finrank, Module.rank_lt_aleph0]

theorem finrank_range_prod_fst_iff_comp_inr_eq_zero (f : E × F →ₗ[ℝ] G) :
    finrank ℝ (range (prod (fst ℝ E F) f)) = finrank ℝ E ↔ f ∘ₗ inr ℝ E F = 0 := by
  simp [finrank_range_prod_fst, range_eq_bot]

end LinearMap

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Implicit function theorem with complemented kernel and range

A constructor of implicit function data for a map whose derivative has complemented kernel and
range, and the resulting local chart.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/ImplicitFunction.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; `ContDiffMoreiraHolderAt` is
Mathlib's `ContDiffPointwiseHolderAt`.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

noncomputable section

open scoped Topology unitInterval

namespace HasStrictFDerivAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Implicit function data for a map with strict derivative `f'` whose kernel and range are
closed complemented subspaces. -/
@[irreducible, simps +simpRhs pt]
def implicitFunctionDataOfComplementedKerRange (f : E → F) (f' : E →L[𝕜] F) {a : E}
    (hf : HasStrictFDerivAt f f' a) (hker : f'.ker.ClosedComplemented)
    (hrange : f'.range.ClosedComplemented) :
    have := hrange.isClosed.completeSpace_coe
    ImplicitFunctionData 𝕜 E f'.range f'.ker := by
  haveI := hrange.isClosed.completeSpace_coe
  have hrange_apply (x) : hrange.choose (f' x) = ⟨f' x, by simp⟩ :=
    hrange.choose_spec ⟨f' x, by simp⟩
  have hker_eq : (hrange.choose ∘L f').ker = f'.ker := by
    ext x
    simp_all
  have hrange_eq : (hrange.choose ∘L f').range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    use x
    simp_all
  let φ := implicitFunctionDataOfComplemented (hrange.choose ∘ f) (hrange.choose ∘L f')
    (hrange.choose.hasStrictFDerivAt.comp a hf) hrange_eq (by rwa [hker_eq])
  refine
    { __ := φ,
      rightFun := hker.choose
      rightDeriv := hker.choose
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hker)
      hasStrictFDerivAt_rightFun := hker.choose.hasStrictFDerivAt
      isCompl_ker := ?_ }
  simpa only [φ, implicitFunctionDataOfComplemented, hker_eq]
    using LinearMap.isCompl_of_proj hker.choose_spec

/-- The local homeomorphism given by `implicitFunctionDataOfComplementedKerRange`. -/
def implicitToOpenPartialHomeomorphOfComplementedKerRange (f : E → F) (f' : E →L[𝕜] F) {a : E}
    (hf : HasStrictFDerivAt f f' a) (hker : f'.ker.ClosedComplemented)
    (hrange : f'.range.ClosedComplemented) :
    OpenPartialHomeomorph E (f'.range × f'.ker) :=
  have := hrange.isClosed.completeSpace_coe
  (hf.implicitFunctionDataOfComplementedKerRange f f' hker hrange).toOpenPartialHomeomorph

@[simp]
theorem mem_implicitToOpenPartialHomeomorphOfComplementedKerRange_source
    {f : E → F} {f' : E →L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hker : f'.ker.ClosedComplemented)
    (hrange : f'.range.ClosedComplemented) :
    a ∈ (hf.implicitToOpenPartialHomeomorphOfComplementedKerRange f f' hker hrange).source := by
  have := hrange.isClosed.completeSpace_coe
  have h := (hf.implicitFunctionDataOfComplementedKerRange f f' hker hrange)
    |>.pt_mem_toOpenPartialHomeomorph_source
  rw [implicitFunctionDataOfComplementedKerRange_pt] at h
  exact h

theorem implicitToOpenPartialHomeomorphOfComplementedKerRange_apply {f : E → F} {f' : E →L[𝕜] F}
    {a : E} (hf : HasStrictFDerivAt f f' a) (hker : f'.ker.ClosedComplemented)
    (hrange : f'.range.ClosedComplemented) (x : E) :
    implicitToOpenPartialHomeomorphOfComplementedKerRange f f' hf hker hrange x =
      (hrange.choose (f x), hker.choose x) := by
  -- `simp [implicitToOpenPartialHomeomorphOfComplementedKerRange,
  --  implicitFunctionDataOfComplementedKerRange]` works but it's much slower
  simp only [implicitToOpenPartialHomeomorphOfComplementedKerRange,
    implicitFunctionDataOfComplementedKerRange, implicitFunctionDataOfComplemented,
    Function.comp_apply, ImplicitFunctionData.toOpenPartialHomeomorph_apply]

theorem coe_implicitToOpenPartialHomeomorphOfComplementedKerRange {f : E → F} {f' : E →L[𝕜] F}
    {a : E} (hf : HasStrictFDerivAt f f' a) (hker : f'.ker.ClosedComplemented)
    (hrange : f'.range.ClosedComplemented) :
    implicitToOpenPartialHomeomorphOfComplementedKerRange f f' hf hker hrange =
      fun x ↦ (hrange.choose (f x), hker.choose x) :=
  funext <| implicitToOpenPartialHomeomorphOfComplementedKerRange_apply hf hker hrange

@[simp]
theorem implicitToOpenPartialHomeomorphOfComplementedKerRange_apply_fst {f : E → F} {f' : E →L[𝕜] F}
    {a : E} (hf : HasStrictFDerivAt f f' a) (hker : f'.ker.ClosedComplemented)
    (hrange : f'.range.ClosedComplemented) (x : E) :
    (implicitToOpenPartialHomeomorphOfComplementedKerRange f f' hf hker hrange x).fst =
      hrange.choose (f x) := by
  simp [implicitToOpenPartialHomeomorphOfComplementedKerRange_apply]

end HasStrictFDerivAt

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Semicontinuity of the measure of balls

The measure of `ball x r` is lower semicontinuous in `(x, r)`; consequences on compact sets.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/MeasureBallSemicontinuous.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; a deprecated import is
replaced; `IsCompact.exists_isMinOn_measure_ball`, `IsCompact.exists_pos_forall_lt_measure_ball`
and `exists_pos_forall_lt_measure_ball` drop an unused `OpensMeasurableSpace` argument.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open MeasureTheory Topology Filter Set Metric
open scoped NNReal

theorem MeasureTheory.tendsto_measure_biUnion_lt {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [DenselyOrdered ι] [FirstCountableTopology ι] {s : ι → Set α} {a : ι}
    (hm : ∀ i j, i ≤ j → j < a → s i ⊆ s j) :
    Tendsto (μ ∘ s) (𝓝[<] a) (𝓝 (μ (⋃ i < a, s i))) := by
  have : (atTop : Filter (Iio a)).IsCountablyGenerated := by
    rw [← comap_coe_Iio_nhdsLT]
    infer_instance
  rw [← map_coe_Iio_atTop, tendsto_map'_iff]
  have hU : (⋃ i < a, s i) = ⋃ i : Iio a, s i := by
    ext x
    simp
  rw [hU]
  exact tendsto_measure_iUnion_atTop fun i j hle ↦ hm i j hle j.2

theorem continuousWithinAt_Iio_measure_ball {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} {x : X} {r : ℝ} :
    ContinuousWithinAt (μ <| ball x ·) (Iio r) r := by
  rw [ContinuousWithinAt, ← biUnion_lt_ball]
  exact tendsto_measure_biUnion_lt fun i j hle _ ↦ by gcongr

theorem continuousWithinAt_Iic_measure_ball {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} {x : X} {r : ℝ} :
    ContinuousWithinAt (μ <| ball x ·) (Iic r) r :=
  continuousWithinAt_Iio_iff_Iic.mp continuousWithinAt_Iio_measure_ball

theorem lowerSemicontinuous_measure_ball_toUpper_symm {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} :
    LowerSemicontinuous fun xr : X × WithUpper ℝ ↦ μ (ball xr.1 (WithUpper.toUpper.symm xr.2)) := by
  simp only [Semicontinuous, Prod.forall, WithUpper.toUpper.surjective.forall,
    SemicontinuousAt, Equiv.symm_apply_apply]
  intro x r m hm
  obtain ⟨r₁, hr₁, hmr₁⟩ : ∃ r₁ < r, m < μ (ball x r₁) :=
    (eventually_mem_nhdsWithin.and
      (continuousWithinAt_Iio_measure_ball.eventually_const_lt hm)).exists
  obtain ⟨r₂, hr₁r₂, hr₂r⟩ : ∃ r₂, r₁ < r₂ ∧ r₂ < r := exists_between hr₁
  have H : ∀ᶠ xr : X × WithUpper ℝ in 𝓝 (x, WithUpper.toUpper r),
      xr.1 ∈ ball x (r₂ - r₁) ∧ r₂ < WithUpper.toUpper.symm xr.2 :=
    prod_mem_nhds (ball_mem_nhds _ (sub_pos.2 hr₁r₂)) (eventually_gt_nhds hr₂r)
  refine H.mono ?_
  simp only [Prod.forall, WithUpper.toUpper.surjective.forall, Equiv.symm_apply_apply, mem_ball]
  rintro y r' ⟨hy, hr'⟩
  refine hmr₁.trans_le <| measure_mono <| ball_subset_ball' ?_
  rw [dist_comm]
  linarith

theorem lowerSemicontinuous_measure_ball {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} :
    LowerSemicontinuous fun xr : X × ℝ ↦ μ (ball xr.1 xr.2) :=
  lowerSemicontinuous_measure_ball_toUpper_symm.comp <|
    continuous_id.prodMap WithUpper.continuous_toUpper

@[fun_prop]
theorem Measurable.measure_ball {α X : Type*} {_ : MeasurableSpace α}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {f : α → X} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ μ (ball (f a) (g a))) :=
  lowerSemicontinuous_measure_ball.measurable.comp (hf.prodMk hg)

theorem IsCompact.exists_isMinOn_measure_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) (r : ℝ) : ∃ x ∈ s, IsMinOn (μ <| ball · r) s x :=
  ((lowerSemicontinuous_measure_ball.comp
    (continuous_id.prodMk continuous_const)).lowerSemicontinuousOn _).exists_isMinOn hne hs

theorem IsCompact.exists_pos_forall_lt_measure_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] {s : Set X}
    (hs : IsCompact s) {r : ℝ} (hr : 0 < r) : ∃ m > (0 : ℝ≥0), ∀ x ∈ s, m < μ (ball x r) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · use 1
    simp
  · rcases hs.exists_isMinOn_measure_ball μ hne r with ⟨x, hxs, hx⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp (Metric.measure_ball_pos μ x hr) with ⟨m, hm₀, hmx⟩
    exact ⟨m, mod_cast hm₀, fun y hy ↦ hmx.trans_le <| hx hy⟩

theorem exists_pos_forall_lt_measure_ball {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {r : ℝ} (hr : 0 < r) : ∃ m > (0 : ℝ≥0), ∀ x, m < μ (ball x r) := by
  simpa using isCompact_univ.exists_pos_forall_lt_measure_ball μ hr

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Pullbacks of measures

Finiteness properties of `Measure.comap` and null-measurability for sums of measures.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/MeasureComap.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; docstrings added.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped ENNReal NNReal Set.Notation Pointwise
open MeasureTheory Filter Set Function Metric Topology

namespace MeasureTheory.Measure

theorem _root_.MeasureTheory.nullMeasurableSet_sum {ι α : Type*} {_ : MeasurableSpace α}
    [Countable ι] {μ : ι → Measure α} {s : Set α} :
    NullMeasurableSet s (.sum μ) ↔ ∀ i, NullMeasurableSet s (μ i) := by
  refine ⟨fun hs i ↦ hs.mono <| Measure.le_sum _ _, fun h ↦ ?_⟩
  set t := ⋂ i, toMeasurable (μ i) s
  have hst : s ⊆ t := subset_iInter fun i ↦ subset_toMeasurable (μ i) s
  have ht : MeasurableSet t := MeasurableSet.iInter fun i ↦ measurableSet_toMeasurable _ _
  have hnull : Measure.sum μ (t \ s) = 0 := by
    rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero]
    intro i
    exact measure_mono_null (sdiff_subset_sdiff_left (iInter_subset _ i))
      (ae_eq_set.1 (h i).toMeasurable_ae_eq).1
  refine ht.nullMeasurableSet.congr (ae_eq_set.2 ⟨hnull, ?_⟩)
  simp [sdiff_eq_empty.2 hst]

instance {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β} (μ : Measure β) (f : α → β)
    [IsFiniteMeasure μ] : IsFiniteMeasure (μ.comap f) where
  measure_univ_lt_top :=
    (Measure.comap_apply_le _ _ nullMeasurableSet_univ).trans_lt (measure_lt_top _ _)

theorem comap_sum_countable {ι α β : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} [Countable ι] {f : α → β} {μ : ι → Measure β}
    (hf : ∀ i t, MeasurableSet t → NullMeasurableSet (f '' t) (μ i)) :
    (Measure.sum μ).comap f = .sum fun i ↦ (μ i).comap f := by
  by_cases hfi : Injective f
  · ext1 s hs
    simp +contextual [Measure.sum_apply_of_countable, comap_apply₀, hs.nullMeasurableSet,
      nullMeasurableSet_sum, hfi, hf]
  · simp [comap_undef, hfi]

/-- Finite spanning sets of a measure pulled back along a map. -/
protected def FiniteSpanningSetsIn.comap {α β : Type*}
    {_ : MeasurableSpace α} {_ : MeasurableSpace β} {μ : Measure β} {T : Set (Set β)}
    (sets : μ.FiniteSpanningSetsIn T) {S : Set (Set α)} {f : α → β} (hf : MapsTo (f ⁻¹' ·) T S)
    (hmeas : ∀ n, MeasurableSet (f ⁻¹' (sets.set n))) :
    (μ.comap f).FiniteSpanningSetsIn S where
  set n := f ⁻¹' (sets.set n)
  set_mem n := hf <| sets.set_mem n
  finite n := (Measure.comap_apply_le _ _ (hmeas n).nullMeasurableSet).trans_lt <|
    (measure_mono (image_preimage_subset _ _)).trans_lt <| sets.finite n
  spanning := by simp [← preimage_iUnion, sets.spanning]

protected theorem _root_.MeasureTheory.SigmaFinite.comap
    {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β} (μ : Measure β) {f : α → β}
    (hf : Measurable f) [SigmaFinite μ] : SigmaFinite (μ.comap f) :=
  ⟨⟨μ.toFiniteSpanningSetsIn.comap (mapsTo_univ _ _) fun n ↦
    hf <| μ.toFiniteSpanningSetsIn.set_mem n⟩⟩

instance {α : Type*} {_ : MeasurableSpace α} {p : α → Prop} {μ : Measure α} [SigmaFinite μ] :
    SigmaFinite (μ.comap (↑) : Measure (Subtype p)) :=
  .comap μ measurable_subtype_coe

instance {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β} (μ : Measure β) [SFinite μ]
    (f : α → β) : SFinite (μ.comap f) := by
  by_cases hf : ∀ t, MeasurableSet t → NullMeasurableSet (f '' t) μ
  · rw [← sum_sfiniteSeq μ, Measure.comap_sum_countable]
    · infer_instance
    · exact fun n t ht ↦ (hf t ht).mono (sfiniteSeq_le _ _)
  · rw [Measure.comap_undef]
    · infer_instance
    · exact mt And.right hf

end MeasureTheory.Measure

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Scalar multiplication by nonnegative reals

Norms and distances of `a • x` for `a : ℝ≥0`.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/NormedSpace.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; no mathematical changes.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

namespace NNReal

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

protected theorem norm_smul (a : ℝ≥0) (x : E) : ‖a • x‖ = a * ‖x‖ := by
  simp [NNReal.smul_def, norm_smul]

protected theorem nnnorm_smul (a : ℝ≥0) (x : E) : ‖a • x‖₊ = a * ‖x‖₊ := by
  simp [NNReal.smul_def, nnnorm_smul]

protected theorem enorm_smul (a : ℝ≥0) (x : E) : ‖a • x‖ₑ = a * ‖x‖ₑ := by
  simp [enorm_eq_nnnorm, NNReal.nnnorm_smul]

protected theorem dist_smul (a : ℝ≥0) (x y : E) : dist (a • x) (a • y) = a * dist x y := by
  simp [NNReal.smul_def, dist_smul₀]

protected theorem nndist_smul (a : ℝ≥0) (x y : E) : nndist (a • x) (a • y) = a * nndist x y := by
  simp [NNReal.smul_def, nndist_smul₀]

protected theorem edist_smul (a : ℝ≥0) (x y : E) : edist (a • x) (a • y) = a * edist x y := by
  simp only [edist_nndist, NNReal.nndist_smul, ENNReal.coe_mul]

end NNReal

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Eventually in neighbourhoods within an open set

For an open set `U`, a property holds eventually near points of `U` close to `x` iff it holds
eventually within `U` near `x`.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/Topology.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; no mathematical changes.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open Filter
open scoped Topology

theorem eventually_nhdsWithin_nhds {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {p : X → Prop} {x : X} :
    (∀ᶠ y in 𝓝[U] x, ∀ᶠ z in 𝓝 y, p z) ↔ ∀ᶠ y in 𝓝[U] x, p y := by
  conv_rhs => rw [← eventually_eventually_nhdsWithin]
  refine eventually_congr <| eventually_mem_nhdsWithin.mono fun y hy ↦ ?_
  rw [hU.nhdsWithin_eq hy]

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Semicontinuity through the lower and upper topologies

A function is upper (lower) semicontinuous iff it is continuous into the lower (upper) topology.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/UpperLowerSemicontinuous.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; no mathematical changes.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open Set Filter Function TopologicalSpace

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [LinearOrder Y] {f : X → Y} {s : Set X} {x : X}

theorem continuousWithinAt_toLower_comp_iff :
    ContinuousWithinAt (WithLower.toLower ∘ f) s x ↔ UpperSemicontinuousWithinAt f s x :=
  IsLower.tendsto_nhds_iff_lt

theorem continuousWithinAt_toUpper_comp_iff :
    ContinuousWithinAt (WithUpper.toUpper ∘ f) s x ↔ LowerSemicontinuousWithinAt f s x :=
  IsUpper.tendsto_nhds_iff_lt

theorem continuousAt_toLower_comp_iff :
    ContinuousAt (WithLower.toLower ∘ f) x ↔ UpperSemicontinuousAt f x :=
  IsLower.tendsto_nhds_iff_lt

theorem continuousAt_toUpper_comp_iff :
    ContinuousAt (WithUpper.toUpper ∘ f) x ↔ LowerSemicontinuousAt f x :=
  IsUpper.tendsto_nhds_iff_lt

theorem continuousOn_toLower_comp_iff :
    ContinuousOn (WithLower.toLower ∘ f) s ↔ UpperSemicontinuousOn f s :=
  forall₂_congr fun _ _ ↦ continuousWithinAt_toLower_comp_iff

theorem continuousOn_toUpper_comp_iff :
    ContinuousOn (WithUpper.toUpper ∘ f) s ↔ LowerSemicontinuousOn f s :=
  forall₂_congr fun _ _ ↦ continuousWithinAt_toUpper_comp_iff

theorem continuous_toLower_comp_iff : Continuous (WithLower.toLower ∘ f) ↔ UpperSemicontinuous f :=
  continuous_iff_continuousAt.trans <| forall_congr' fun _ ↦ continuousAt_toLower_comp_iff

theorem continuous_toUpper_comp_iff : Continuous (WithUpper.toUpper ∘ f) ↔ LowerSemicontinuous f :=
  continuous_iff_continuousAt.trans <| forall_congr' fun _ ↦ continuousAt_toUpper_comp_iff

end Topology

-- Mathlib has this lemma, but the proof is less elegant there. TODO: upstream the proof
theorem LowerSemicontinuousOn.exists_isMinOn' {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    {f : X → α} {s : Set X} (hf : LowerSemicontinuousOn f s) (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ x ∈ s, IsMinOn f s x := by
  rw [← Topology.continuousOn_toUpper_comp_iff] at hf
  exact hs.exists_isMinOn (f := Topology.WithUpper.toUpper ∘ f) hne hf

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Lebesgue density and measures of radial sets

Absolute continuity estimates, densities of sets along rays, and measurability of Lebesgue density
sets.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/LebesgueDensity.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; a deprecated import is
replaced; the local `addHaar_nnreal_smul` is dropped in favor of Mathlib's
`MeasureTheory.Measure.addHaar_nnreal_smul`, which has the same statement.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped ENNReal NNReal Set.Notation Pointwise
open MeasureTheory Filter Set Function Metric Topology

theorem absolutelyContinuous_volumeIoiPow_left (n : ℕ) :
    .volumeIoiPow n ≪ .comap Subtype.val volume := by
  apply MeasureTheory.withDensity_absolutelyContinuous

protected theorem MeasureTheory.Measure.AbsolutelyContinuous.comap {α β : Type*}
    {_ : MeasurableSpace α} {_ : MeasurableSpace β} {μ ν : Measure β} (h : μ ≪ ν) (f : α → β)
    (hfν : ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) ν) :
    μ.comap f ≪ ν.comap f := by
  by_cases hf : Injective f ∧ ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) ν
  · refine .mk fun s hsm hs ↦ ?_
    rw [Measure.comap_apply₀ _ _ hf.1] at *
    · exact h hs
    · exact hfν
    · exact hsm.nullMeasurableSet
    · exact fun t ht ↦ (hf.2 t ht).mono_ac h
    · exact hsm.nullMeasurableSet
  · rw [Measure.comap, dite_eq_right]
    · exact .zero _
    · contrapose! hf
      exact ⟨hf.1, hfν⟩

theorem MeasurableEmbedding.quasiMeasurePreserving_iff_comap {α β : Type*}
    {_ : MeasurableSpace α} {_ : MeasurableSpace β} {e : α → β} (he : MeasurableEmbedding e)
    {μ : Measure α} {ν : Measure β} :
    Measure.QuasiMeasurePreserving e μ ν ↔ μ ≪ .comap e ν := by
  constructor <;> intro h
  · rw [← he.comap_map μ]
    exact h.2.comap _ fun s hs ↦ (he.measurableSet_image.mpr hs).nullMeasurableSet
  · use he.measurable
    refine (h.map he.measurable).trans ?_
    rw [he.map_comap]
    exact ν.restrict_le_self.absolutelyContinuous

theorem MeasureTheory.Measure.QuasiMeasurePreserving.subtypeVal_volumeIoiPow (n : ℕ) :
    Measure.QuasiMeasurePreserving Subtype.val (.volumeIoiPow n) volume := by
  rw [MeasurableEmbedding.quasiMeasurePreserving_iff_comap]
  exacts [absolutelyContinuous_volumeIoiPow_left n, .subtype_coe measurableSet_Ioi]

theorem absolutelyContinuous_volumeIoiPow_right (n : ℕ) :
    .comap Subtype.val volume ≪ .volumeIoiPow n := by
  refine MeasureTheory.withDensity_absolutelyContinuous' ?_ <| .of_forall ?_
  · fun_prop
  · rintro ⟨x, hx : 0 < x⟩
    positivity

/-- If a finite measure `μ` is absolutely continuous with respect to a σ-finite measure `ν`,
then `μ s → 0` as `ν s → 0`. More precisely, for any `ε ≠ 0` there exists `δ > 0`
such that all sets of `ν` measure less than `δ` have a `μ` measure less than `ε`.
 -/
theorem MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_forall_lt_imp_lt_of_isFiniteMeasure
    {α : Type*} {_ : MeasurableSpace α} {μ ν : Measure α} [IsFiniteMeasure μ]
    [μ.HaveLebesgueDecomposition ν]
    (h : μ ≪ ν) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, δ > 0 ∧ ∀ s, ν s < δ → μ s < ε := by
  obtain ⟨φ, hφm, rfl⟩ : ∃ φ : α → ℝ≥0∞, Measurable φ ∧ μ = ν.withDensity φ := by
    refine ⟨μ.rnDeriv ν, by fun_prop, ?_⟩
    symm
    refine Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mp h
  have hφ : ∫⁻ x, φ x ∂ν ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ]
    apply measure_ne_top
  rcases exists_pos_setLIntegral_lt_of_measure_lt hφ hε with ⟨δ, hδ₀, hδ⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hδ₀ with ⟨δ', hδ'₀, hδ'⟩
  refine ⟨δ', mod_cast hδ'₀, fun s hs ↦ ?_⟩
  calc
    ν.withDensity φ s ≤ ν.withDensity φ (toMeasurable ν s) := by gcongr; apply subset_toMeasurable
    _ = ∫⁻ a in toMeasurable ν s, φ a ∂ν := withDensity_apply _ (measurableSet_toMeasurable _ _)
    _ < ε := by
      apply hδ
      rw [measure_toMeasurable]
      exact hs.trans hδ'

/--
The previous lemma is not true unless we assume that `ν` is a finite measure.
Indeed, for `ν = volume` on `ℝ`, `μ = ν.withDensity (Real.nnabs ·)`,
we can choose `s = Set.Icc a (a + δ / 2)` for a large `a`,
and get an arbitriraly large value of `μ s`.
-/
theorem exists_absolutelyContinuous_forall_pos_exists_lt_gt :
    ∃ μ ν : Measure ℝ, μ ≪ ν ∧ ∀ C δ : ℝ≥0, δ ≠ 0 →
      ∃ s, MeasurableSet s ∧ ν s < δ ∧ μ s > C := by
  -- Define the measures μ and ν as described.
  use MeasureTheory.volume.withDensity (‖·‖ₑ), MeasureTheory.volume
  constructor
  · exact withDensity_absolutelyContinuous volume fun x ↦ ↑(Real.nnabs x);
  · intro C δ hδ
    -- Choose $a > 0$ large enough such that $a * δ / 2 > C$.
    obtain ⟨a, ha₀, ha⟩ : ∃ a : ℝ≥0, a > 0 ∧ a * δ / 2 > C := by
      rcases exists_pos_lt_mul (show 0 < (δ / 2 : ℝ) by positivity) C with ⟨a, ha₀, ha⟩
      lift a to ℝ≥0 using ha₀.le
      exact ⟨a, ha₀, by norm_cast at ha; rwa [mul_div_assoc]⟩
    refine ⟨ Set.Icc a ( a + δ / 2 ), measurableSet_Icc, ?_, ?_ ⟩
    · rw [Real.volume_Icc, add_sub_cancel_left]
      norm_cast
      rw [ENNReal.ofReal_coe_nnreal]
      norm_cast
      exact NNReal.half_lt_self hδ
    · calc
        (C : ℝ≥0∞) < a * δ / 2 := by
          rw [gt_iff_lt, ← ENNReal.coe_lt_coe, ENNReal.coe_div (by simp)] at ha
          exact mod_cast ha
        _ = a * volume (Icc (a : ℝ) (a + δ / 2)) := by
          simp [ENNReal.ofReal_div_of_pos, mul_div_assoc]
        _ ≤ _ := by
          rw [withDensity_apply _ measurableSet_Icc, ← setLIntegral_const]
          refine setLIntegral_mono measurable_enorm ?_
          rintro x ⟨hx, -⟩
          simpa [← NNReal.coe_le_coe] using hx.trans (le_abs_self x)

/-- If a finite measure `μ` is absolutely continuous with respect to a σ-finite measure `ν`,
then `μ s → 0` as `ν s → 0`. More precisely, for any `ε ≠ 0` there exists `δ > 0`
such that all sets of `ν` measure less than `δ` have a `μ` measure less than `ε`.
 -/
theorem MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_forall_subset_lt_imp_lt
    {α : Type*} {_ : MeasurableSpace α} {μ ν : Measure α} [SigmaFinite ν]
    (h : μ ≪ ν) {t : Set α} (ht : μ t ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, δ > 0 ∧ ∀ s ⊆ t, ν s < δ → μ s < ε := by
  have := Fact.mk ht.lt_top
  have : μ.restrict t ≪ ν := .trans μ.restrict_le_self.absolutelyContinuous h
  rcases this.exists_pos_forall_lt_imp_lt_of_isFiniteMeasure hε with ⟨δ, hδ₀, hδ⟩
  refine ⟨δ, hδ₀, fun s hst hs ↦ ?_⟩
  simpa only [Measure.restrict_eq_self _ hst] using hδ s hs

theorem MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_forall_lt_imp_lt
    {α : Type*} {_ : MeasurableSpace α} {μ ν : Measure α} [SFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hrnDeriv : ∃ C : ℝ≥0, μ.rnDeriv ν ≤ᶠ[μ.cofinite] fun _ ↦ C)  :
    ∃ δ : ℝ≥0, δ > 0 ∧ ∀ s, ν s < δ → μ s < ε := by
  rcases hrnDeriv with ⟨C, hC⟩
  simp only [Filter.EventuallyLE, Measure.eventually_cofinite, not_le] at hC
  rcases h.exists_pos_forall_subset_lt_imp_lt hC.ne (ENNReal.half_pos hε).ne' with ⟨δ', hδ'₀, hδ'⟩
  obtain ⟨δ, hδ₀, hδδ', hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ δ' ∧ C * δ ≤ ε / 2 := by
    have : min 1 (ε / 2 / C) ≠ ⊤ := by simp
    refine ⟨min δ' (min 1 (ε / 2 / C)).toNNReal, ?_, min_le_left _ _, ?_⟩
    · apply lt_min hδ'₀
      apply ENNReal.toNNReal_pos
      · simp [hε]
      · exact this
    · push_cast [ENNReal.coe_toNNReal this]
      grw [min_le_right, min_le_right, ENNReal.mul_div_le]
  refine ⟨δ, hδ₀, fun s hs ↦ ?_⟩
  calc
    μ s = μ (s ∩ {x | C < μ.rnDeriv ν x}) + μ (s \ {x | C < μ.rnDeriv ν x}) := by
      rw [measure_inter_add_sdiff]
      apply measurableSet_lt <;> fun_prop
    _ < ε / 2 + C * δ := by
      have : μ (s \ {x | ↑C < μ.rnDeriv ν x}) ≤ ↑C * ↑δ := by
        grw [← setLIntegral_rnDeriv h, ← hs, ← setLIntegral_const]
        refine (setLIntegral_mono measurable_const ?_).trans (lintegral_mono_set sdiff_subset)
        simp
      refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ this
      · refine ne_top_of_le_ne_top (by finiteness) this
      · apply hδ' _ inter_subset_right
        grw [inter_subset_left, ← hδδ']
        assumption
    _ ≤ ε := by
      grw [hδε, ENNReal.add_halves]

-- TODO: write a readable docstring
-- TODO: move some code to lemmas
theorem exists_pos_forall_measure_le_toSphere_ge_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {_ : MeasurableSpace E} [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s, μ s ≤ δ →
      μ.toSphere {x | volume {t : ℝ | 0 ≤ t ∧ t • x.1 ∈ s} ≥ ε} < ε := by
  nontriviality E using exists_gt, pos_iff_ne_zero.mpr hε
  set d := Module.finrank ℝ E
  obtain ⟨δ, hδ₀, hδ⟩ : ∃ δ > (0 : ℝ≥0), ∀ s, Measure.volumeIoiPow (d - 1) s < δ →
      volume.comap Subtype.val s < ↑ε := by
    refine absolutelyContinuous_volumeIoiPow_right _ |>.exists_pos_forall_lt_imp_lt hε ⟨1, ?_⟩
    rw [Measure.volumeIoiPow]
    set μ : Measure (Ioi (0 : ℝ)) := .comap Subtype.val volume
    calc
      μ.rnDeriv (μ.withDensity fun r ↦ ENNReal.ofReal (↑r ^ (d - 1)))
        =ᶠ[μ.cofinite] (fun x ↦ (ENNReal.ofReal (↑x ^ (d - 1)))⁻¹ * μ.rnDeriv μ x) := by
        apply EventuallyEq.filter_mono _ μ.cofinite_le_ae
        apply μ.rnDeriv_withDensity_right μ
        · fun_prop
        · refine .of_forall fun ⟨x, (hx : 0 < x)⟩ ↦ ?_
          positivity
        · simp
      _ =ᶠ[μ.cofinite] (fun x ↦ (ENNReal.ofReal (↑x ^ (d - 1)))⁻¹) := by
        apply EventuallyEq.filter_mono _ μ.cofinite_le_ae
        filter_upwards [μ.rnDeriv_self] with x hx
        simp [hx]
      _ ≤ᶠ[μ.cofinite] fun _ ↦ (1 : ℝ≥0) := by
        have : Ioi (0 : ℝ) ↓∩ Ici 1 ∈ μ.cofinite := by
          simp only [Measure.mem_cofinite, μ]
          refine (Measure.comap_apply_le _ _ <| by measurability).trans_lt ?_
          simp
        filter_upwards [this]
        simp +contextual [one_le_pow₀]
  replace hδ : ∀ s ⊆ Ici (0 : ℝ),
      Measure.volumeIoiPow (d - 1) (Ioi (0 : ℝ) ↓∩ s) < ↑δ → volume s < ε := by
    intro s hs hsδ
    refine lt_of_le_of_lt ?_ (hδ (Ioi (0 : ℝ) ↓∩ s) hsδ)
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_preimage, Subtype.range_val]
    apply measure_mono_ae
    filter_upwards [Ioi_ae_eq_Ici.symm.le] with a ha hsa using ⟨hsa, ha (hs hsa)⟩
  set T : Set E → Set (Metric.sphere (0 : E) 1) := fun s ↦
    {x | Measure.volumeIoiPow (Module.finrank ℝ E - 1)
      {t : Ioi (0 : ℝ) | ((homeomorphUnitSphereProd E).symm (x, t)).1 ∈ s} ≥ δ}
  have hT : ∀ s,
      μ.toSphere {x | volume {t : ℝ | 0 ≤ t ∧ t • x.1 ∈ s} ≥ ε} ≤ μ.toSphere (T s)  := by
    refine fun s ↦ measure_mono fun x hx ↦ ?_
    simp only [T]
    rw [mem_ofPred_eq] at hx ⊢
    contrapose! hx
    apply hδ
    · exact fun _ ↦ And.left
    · convert hx
      ext t
      simp [t.2.out.le]
  obtain ⟨ε', hε'₀, hε'⟩ : ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' < ε :=
    mod_cast ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hε)
  norm_cast at hε
  refine ⟨ε' * δ, by positivity, fun s hμs ↦ ?_⟩
  wlog hsm : MeasurableSet s generalizing s
  · refine lt_of_le_of_lt ?_ (this (toMeasurable μ s) ?_ ?_)
    · refine measure_mono fun x hx ↦ ?_
      rw [mem_ofPred_eq] at hx ⊢
      exact le_trans hx <| measure_mono fun t ⟨ht₀, ht⟩ ↦ ⟨ht₀, subset_toMeasurable _ _ ht⟩
    · rwa [measure_toMeasurable]
    · measurability
  refine (hT s).trans_lt ?_
  contrapose! hμs
  push_cast
  calc
    (ε' * δ : ℝ≥0∞) < μ.toSphere (T s) * δ := by
      gcongr
      · simp
      · exact hε'.trans_le hμs
    _ ≤ μ.comap (↑) ({(0 : E)}ᶜ ↓∩ s) := by
      have := μ.measurePreserving_homeomorphUnitSphereProd
      rw [← Homeomorph.toMeasurableEquiv_coe] at this
      rw [← this.symm.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _),
        Measure.prod_apply, mul_comm, ← setLIntegral_const]
      · refine (setLIntegral_mono ?_ ?_).trans (setLIntegral_le_lintegral _ _)
        · apply measurable_measure_prodMk_left
          refine MeasurableEquiv.measurable _ ?_
          exact hsm.preimage measurable_subtype_coe
        · intro x hx
          change _ ≤ Measure.volumeIoiPow (Module.finrank ℝ E - 1)
            {t : Ioi (0 : ℝ) | ((homeomorphUnitSphereProd E).symm (x, t)).1 ∈ s}
          exact hx
      · refine MeasurableEquiv.measurable _ ?_
        exact hsm.preimage measurable_subtype_coe
    _ ≤ μ s := by
      rw [(MeasurableEmbedding.subtype_coe <| by measurability).comap_preimage]
      exact measure_mono inter_subset_left

theorem exists_pos_forall_measure_le_exists_mem_sphere_dist_lt_volume_smul_mem_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {_ : MeasurableSpace E} [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s, μ s ≤ δ → ∀ x ∈ Metric.sphere (0 : E) 1,
      ∃ y ∈ Metric.sphere (0 : E) 1,
        dist y x < ε ∧ volume {t : ℝ | 0 ≤ t ∧ t • y ∈ s} < ε := by
  rcases exists_pos_forall_lt_measure_ball μ.toSphere (r := ε) (by positivity) with ⟨δ, hδ₀, hδ⟩
  rcases exists_pos_forall_measure_le_toSphere_ge_le μ (ε := min δ ε) (by positivity)
    with ⟨η, hη₀, hη⟩
  refine ⟨η, hη₀, fun s hs x hx ↦ ?_⟩
  specialize hη s hs
  contrapose! hη
  calc
    min (δ : ℝ≥0∞) ε ≤ δ := min_le_left _ _
    _ ≤ μ.toSphere (ball ⟨x, hx⟩ ε) := hδ _ |>.le
    _ ≤ μ.toSphere {y : sphere (0 : E) 1 | volume {t : ℝ | 0 ≤ t ∧ t • y.1 ∈ s} ≥ min ↑δ ↑ε} := by
      gcongr μ.toSphere ?_
      intro y hy
      rw [mem_ofPred_eq]
      exact (min_le_right _ _).trans <| hη _ y.2 hy

theorem exists_pos_forall_measure_le_exists_mem_sphere_dist_lt_volume_lineMap_mem_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ {_ : MeasurableSpace E} [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure],
        ∀ r ≠ 0, ∀ a s, μ s ≤ δ * μ (Metric.ball a r) → ∀ x ∈ Metric.sphere a r,
          ∃ y ∈ Metric.sphere a r,
            dist y x < ε * r ∧ volume {t : ℝ | 0 ≤ t ∧ AffineMap.lineMap a y t ∈ s} < ε := by
  borelize E
  rcases exists_pos_forall_measure_le_exists_mem_sphere_dist_lt_volume_smul_mem_lt (E := E)
    .addHaar hε with ⟨δ, hδ₀, hδ⟩
  set μB : ℝ≥0∞ := (Measure.addHaar (Metric.ball (0 : E) 1)) with hμB
  have hμB₀ : μB ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hμBtop : μB ≠ ∞ := measure_ball_lt_top.ne
  have hμB₀' : 0 < μB.toNNReal := ENNReal.toNNReal_pos hμB₀ hμBtop
  have hμB' : μB.toNNReal = μB := ENNReal.coe_toNNReal hμBtop
  refine ⟨δ / μB.toNNReal, by positivity, ?_⟩
  rintro _ ⟨rfl⟩ μ hμ r hr₀ a s hs x hx
  rcases hr₀.lt_or_gt with hlt | hgt
  · simp [Metric.sphere_eq_empty_of_neg hlt] at hx
  lift r to ℝ≥0 using hgt.le
  norm_cast at hgt
  obtain ⟨c, hc₀, rfl⟩ : ∃ c : ℝ≥0, 0 < c ∧ μ = c • .addHaar :=
    ⟨μ.addHaarScalarFactor .addHaar, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..,
      μ.isAddLeftInvariant_eq_smul _⟩
  set d := Module.finrank ℝ E
  specialize hδ (r⁻¹ • (-a +ᵥ s)) ?_ (r⁻¹ • (-a + x)) ?_
  · rw [← ENNReal.mul_le_mul_iff_right (a := c) (by positivity) ENNReal.coe_ne_top]
    calc
      c * Measure.addHaar (r⁻¹ • (-a +ᵥ s)) = r⁻¹ ^ d * ⇑(c • Measure.addHaar) s := by
        simp (disch := positivity) [d, mul_left_comm]
      _ ≤ (r : ℝ≥0∞)⁻¹ ^ d * ((δ / μB) * ⇑(c • Measure.addHaar) (ball a ↑r)) := by
        grw [hs]
        simp (disch := positivity) [ENNReal.coe_div, hμB']
      _ = (r : ℝ≥0∞)⁻¹ ^ d * (δ / μB * (c * (r ^ d * μB))) := by
        simp only [Measure.smul_apply, Measure.nnreal_smul_coe_apply]
        simp [Measure.addHaar.addHaar_ball_of_pos _ (r := r) hgt, d, ← hμB]
      _ = c * (r / r) ^ d * (μB / μB) * δ := by
        simp only [div_eq_mul_inv, mul_pow]
        ac_rfl
      _ ≤ c * δ := by
        grw [ENNReal.div_self_le_one, ENNReal.div_self_le_one]
        simp
  · simp_all [← sub_eq_neg_add, NNReal.smul_def, norm_smul]
  · rcases hδ with ⟨y, hy₁, hyx, hyε⟩
    simp only [mem_sphere_iff_norm, sub_zero] at hy₁
    refine ⟨a + r • y, by simp [hy₁, NNReal.smul_def, norm_smul], ?_, ?_⟩
    · calc
        dist (a + r • y) x = dist y (r⁻¹ • (-a + x)) * r := by
          rw [mul_comm, ← NNReal.dist_smul, ← dist_add_left (-a)]
          simp (disch := positivity)
        _ < ε * r := by
          gcongr
    · simpa (disch := positivity) [AffineMap.lineMap_apply_module', mem_inv_smul_set_iff₀,
        mem_neg_vadd_set_iff, add_comm, smul_comm r] using hyε

/-- If $s_b$ is a family of sets such that $\{(a, b) \mid a \in s_b\}$ is a measurable set,
then for any s-finite measure $\mu$, the function $b \mapsto \mu(s_b)$ is measurable.

This is a version of `measurable_measure_prod_mk_right`. -/
theorem Measurable.measure_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (s : β → Set α) (hs : MeasurableSet {p : α × β | p.1 ∈ s p.2}) :
    Measurable fun b ↦ μ (s b) :=
  measurable_measure_prodMk_right hs

theorem Metric.biInter_lt_rat_closedBall {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    closedBall x r = ⋂ (q : ℚ) (_ : r < q), closedBall x q := by
  ext
  simpa only [mem_iInter₂, mem_closedBall] using le_iff_forall_lt_rat_imp_le

theorem eventually_measure_closedBall_lt_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (x : X) :
    ∀ᶠ r in 𝓝 0, μ (closedBall x r) < ⊤ := by
  rcases (μ.finiteAt_nhds x).exists_mem_basis nhds_basis_closedBall with ⟨ε, ε₀, hε⟩
  exact (eventually_lt_nhds ε₀).mono fun r hr ↦ lt_of_le_of_lt (by gcongr) hε

theorem eventually_forall_le_continuousWithinAt_Ici_measure_closedBall
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (x : X) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ ν ≤ μ, ContinuousWithinAt (ν <| closedBall x ·) (Set.Ici r) r := by
  rcases (μ.finiteAt_nhds x).exists_mem_basis nhds_basis_closedBall with ⟨ε, ε₀, hε⟩
  filter_upwards [eventually_lt_nhds ε₀] with r hr ν hν
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
  convert tendsto_measure_biInter_gt (by measurability) (by intros; gcongr)
    ⟨ε, hr, ((hν _).trans_lt hε).ne⟩
  all_goals first
    | rfl
    | rw [biInter_gt_closedBall]

theorem eventually_continuousWithinAt_Ici_measure_inter_closedBall_div
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] (x : X) {s : Set X} (hs : NullMeasurableSet s μ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ContinuousWithinAt (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (Set.Ici r) r := by
  by_cases h₀ : ∃ ε > 0, μ (closedBall x ε) = 0
  case pos =>
    rcases h₀ with ⟨ε, ε₀, hε⟩
    filter_upwards [Ioo_mem_nhdsGT ε₀] with r hr
    refine (continuousAt_const.congr (f := 0) ?_).continuousWithinAt
    filter_upwards [eventually_lt_nhds hr.2] with r' hr'
    rw [measure_mono_null _ hε, ENNReal.zero_div, Pi.zero_apply]
    exact inter_subset_right.trans (by gcongr)
  case neg =>
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_measure_closedBall_lt_top μ x,
      eventually_forall_le_continuousWithinAt_Ici_measure_closedBall μ x] with r hr₁ hr₂ hr₀
    refine ENNReal.Tendsto.div ?_ (by simp_all) (hr₂ _ le_rfl) (.inl hr₁.ne)
    simp only [inter_comm s, ← Measure.restrict_apply₀' hs]
    exact hr₂ _ Measure.restrict_le_self

/-- Let `e : X → Y` be a dense topological embedding, let `Z` be a regular space.
For each `y : Y`, let `U y` be an open set such that `y ∈ closure (U y)`.

Let `s` be an open set, let `x : X` be a point.
Suppose that `f : Y → Z` is continuous within `U y` at all `y ∈ s` close to `e x`.
Then `f (e x')` tends to `z` as `x'` tends to `x`, `e x' ∈ s`,
if and only if `f y` tends to `z` as `y ∈ s` tends to `e x`.

If `X = ℚ`, `Y = ℝ`, and `e = Rat.cast`,
then this lemma can be used to restate convergence of a function defined on real numbers
in terms of convergence of a function on rational numbers,
which is more convenient for measure theory, because there are only countably many rational numbers.
-/
theorem IsDenseEmbedding.tendsto_nhdsWithin_preimage_iff_of_eventually_continuousWithinAt
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [RegularSpace Z]
    {e : X → Y} {s : Set Y} {x : X} {z : Z} {f : Y → Z} {U : Y → Set Y} [∀ y, (𝓝[U y] y).NeBot]
    (he : IsDenseEmbedding e) (hs : IsOpen s) (hU : ∀ y, IsOpen (U y))
    (hcont : ∀ᶠ y in 𝓝[s] (e x), ContinuousWithinAt f (U y) y) :
    Tendsto (f ∘ e) (𝓝[e ⁻¹' s] x) (𝓝 z) ↔ Tendsto f (𝓝[s] (e x)) (𝓝 z) := by
  refine ⟨fun h ↦ ?mp, fun h ↦ h.comp ?mpr⟩
  case mpr =>
    exact he.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _)
  case mp =>
    rw [(closed_nhds_basis z).tendsto_right_iff]
    rintro V ⟨hV, hVc⟩
    rw [← tendsto_map'_iff, he.isEmbedding.map_nhdsWithin_eq, image_preimage_eq_inter_range] at h
    replace h := h.eventually (eventually_mem_set.mpr hV)
    rw [nhdsWithin_inter', eventually_inf_principal, ← eventually_nhdsWithin_nhds hs] at h
    filter_upwards [hcont, h] with y hy₁ hy₂
    refine hVc.mem_of_frequently_of_tendsto ?_ hy₁
    refine .mp ?_ (eventually_nhdsWithin_of_eventually_nhds hy₂)
    rw [(nhdsWithin_basis_open _ _).frequently_iff]
    rintro W ⟨hyW, hWo⟩
    simp only [mem_inter_iff, @and_comm _ (_ ∈ range e), exists_range_iff]
    apply he.dense.exists_mem_open (hWo.inter (hU y))
    rw [inter_comm]
    exact nonempty_of_mem <| inter_mem_nhdsWithin _ (hWo.mem_nhds hyW)

theorem tendsto_measure_inter_closedBall_div_iff_rat
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {x : X} {a : ℝ≥0∞} {s : Set X}
    (hs : NullMeasurableSet s μ) :
    Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 a) ↔
      Tendsto (fun r : ℚ ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 a) := by
  rw [← Rat.cast_zero (α := ℝ), ← Rat.preimage_cast_Ioi (K := ℝ),
    ← Rat.isDenseEmbedding_coe_real.tendsto_nhdsWithin_preimage_iff_of_eventually_continuousWithinAt
      (U := Ioi), comp_def]
  · exact isOpen_Ioi
  · exact fun _ ↦ isOpen_Ioi
  · simp only [Rat.cast_zero, continuousWithinAt_Ioi_iff_Ici]
    exact eventually_continuousWithinAt_Ici_measure_inter_closedBall_div _ hs

-- The next 2 lemmas depend on Polish spaces,
-- because they are formulated for a measurable `f`.
-- However, we always apply them to simple functions.
-- We may decide to reformulate in order to reduce dependencies.
-- UPD: I'm not sure if they're true without `SecondCountableTopology` assumption,
-- even for simple functions.
theorem MeasurableSet.setOf_tendsto_measure_sectl_inter_closedBall_div
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {α : Type*} [MeasurableSpace α]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [SFinite μ]
    {s : Set (X × α)} (hs : MeasurableSet s) {f : X × α → ℝ≥0∞} (hf : Measurable f) :
    MeasurableSet {p : X × α |
      Tendsto (fun r : ℝ ↦ μ ((·, p.2) ⁻¹' s ∩ closedBall p.1 r) / μ (closedBall p.1 r)) (𝓝[>] 0)
        (𝓝 (f p))} := by
  have hm : ∀ {a}, MeasurableSet ((·, a) ⁻¹' s) := hs.preimage (by measurability)
  simp only [tendsto_measure_inter_closedBall_div_iff_rat hm.nullMeasurableSet]
  have {q} : MeasurableSet {p : X × X × α | p.1 ∈ closedBall p.2.1 q} := by
    simp only [mem_closedBall]
    apply measurableSet_le
    · exact measurable_fst.dist measurable_snd.fst
    · exact measurable_const
  refine measurableSet_tendsto_fun (fun q ↦ .div ?_ (.measure_apply μ _ this)) hf
  refine .measure_apply _ _ ?_
  exact .inter (hs.preimage <| .prodMk measurable_fst measurable_snd.snd) this

theorem MeasurableSet.setOf_tendsto_measure_inter_closedBall_div
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [SFinite μ]
    {s : Set X} (hs : MeasurableSet s) {f : X → ℝ≥0∞} (hf : Measurable f) :
    MeasurableSet {x : X |
      Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 (f x))} := by
  -- Another option is to apply the previous lemma to the product with `univ : Set Unit`,
  -- but repeating the proof is shorter in this case.
  simp only [tendsto_measure_inter_closedBall_div_iff_rat hs.nullMeasurableSet]
  have H {q} : MeasurableSet {p : X × X | p.1 ∈ closedBall p.2 q} :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  refine measurableSet_tendsto_fun (fun q ↦ .div (.measure_apply μ _ ?_) (.measure_apply μ _ H)) hf
  exact .inter (hs.preimage measurable_fst) H

/-- Parametrized version of `ae_tendsto_measure_inter_div_of_measurableSet`. -/
theorem Besicovitch.ae_tendsto_measure_sectl_inter_closedBall_div
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
    [MeasurableSpace X] [BorelSpace X]
    {α : Type*} [MeasurableSpace α]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [SFinite μ] (ν : Measure α) [SFinite ν]
    {s : Set (X × α)} (hs : MeasurableSet s) :
    ∀ᵐ p ∂μ.prod ν, Tendsto (fun r ↦ μ ((·, p.2) ⁻¹' s  ∩ closedBall p.1 r) / μ (closedBall p.1 r))
      (𝓝[>] 0) (𝓝 (s.indicator 1 p)) := by
  have H := hs.setOf_tendsto_measure_sectl_inter_closedBall_div μ <|
    (measurable_const (a := 1)).indicator hs
  rw [Measure.ae_prod_iff_ae_ae, Measure.ae_ae_comm] <;> try exact H
  refine .of_forall fun y ↦ ae_tendsto_measure_inter_div_of_measurableSet μ <| hs.preimage ?_
  measurability

/-- Parametrized version of `ae_tendsto_measure_inter_div_of_measurableSet`. -/
theorem Besicovitch.ae_tendsto_measure_sectr_inter_closedBall_div
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
    [MeasurableSpace X] [BorelSpace X]
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ν : Measure X) [IsLocallyFiniteMeasure ν] [SFinite ν]
    {s : Set (α × X)} (hs : MeasurableSet s) :
    ∀ᵐ p ∂μ.prod ν, Tendsto (fun r ↦ ν ((p.1, ·) ⁻¹' s  ∩ closedBall p.2 r) / ν (closedBall p.2 r))
      (𝓝[>] 0) (𝓝 (s.indicator 1 p)) := by
  rw [Measure.ae_prod_iff_ae_ae]
  · refine .of_forall fun y ↦ ae_tendsto_measure_inter_div_of_measurableSet ν <| hs.preimage ?_
    measurability
  · rw [← measurableSet_swap_iff] at hs ⊢
    refine hs.setOf_tendsto_measure_sectl_inter_closedBall_div ν ?_
    exact (measurable_const (a := 1)).indicator hs

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Local estimates at Lebesgue density points

If the derivative of `f` is `O(‖x - a‖ ^ r)` and vanishes on a set of density one at `a`, then `f x
- f a = o(‖x - a‖ ^ (r + 1))`.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/LocalEstimates.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; the displacement estimates
now come from Mathlib (`norm_sub_le_mul_volume_of_norm_fderiv_le` and related lemmas), so the local
copies of `PR32186` and of the first half of this file are removed.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped Topology NNReal ENNReal unitInterval
open Asymptotics Filter MeasureTheory AffineMap Set Metric

theorem UniformSpace.Completion.hasFDerivAt_coe {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {a : E} :
    HasFDerivAt ((↑) : E → Completion E) (toComplL : E →L[𝕜] Completion E) a := by
  simpa using (toComplL (S := 𝕜) (α := E)).hasFDerivAt

section NormedField

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem openSegment_subset_ball_left {x y : E} (h : x ≠ y) :
    openSegment ℝ x y ⊆ ball x ‖y - x‖ := by
  rw [openSegment_eq_image_lineMap, ← mapsTo_iff_image_subset]
  intro t ht
  rw [mem_ball, dist_lineMap_left, dist_eq_norm_sub', Real.norm_of_nonneg ht.1.le]
  exact mul_lt_of_lt_one_left (by simpa [sub_eq_zero, eq_comm] using h) ht.2

open UniformSpace (Completion) in
theorem sub_isLittleO_norm_rpow_add_one_of_fderiv_of_density_point [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → F} {a : E} {r : ℝ}
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E}
    (hr : 0 ≤ r) (hdf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hderiv : fderiv ℝ f =O[𝓝 a] (‖· - a‖ ^ r))
    (hs : fderiv ℝ f =ᶠ[𝓝[s] a] 0)
    (hmeas : Tendsto (fun r ↦ μ (s ∩ closedBall a r) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 1)) :
    (f · - f a) =o[𝓝 a] (‖· - a‖ ^ (r + 1)) := by
  wlog hF : CompleteSpace F generalizing F
  · set e : F →L[ℝ] Completion F := Completion.toComplL
    set g := e ∘ f
    have hdg_eq : fderiv ℝ g =ᶠ[𝓝 a] (e ∘L fderiv ℝ f ·) :=
      hdf.mono fun x hx ↦ (e.hasFDerivAt.comp _ hx.hasFDerivAt).fderiv
    have hdg : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x :=
      hdf.mono fun x hx ↦ e.differentiableAt.comp _ hx
    have hg_deriv : fderiv ℝ g =O[𝓝 a] fun x ↦ ‖x - a‖ ^ r := by
      calc
        fderiv ℝ g =ᶠ[𝓝 a] (e ∘L fderiv ℝ f ·) := hdg_eq
        _ =O[𝓝 a] (‖e‖ * ‖fderiv ℝ f ·‖) :=
          .of_norm_le fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _
        _ =O[𝓝 a] fderiv ℝ f := by
          refine .of_norm_right <| .const_mul_left (isBigO_refl _ _) _
        _ =O[𝓝 a] (‖· - a‖ ^ r) := by
          exact hderiv
    have hg₀ : fderiv ℝ g =ᶠ[𝓝[s] a] 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hdg_eq, hs] with x hx₁ hx₂
      simp [hx₁, hx₂]
    refine IsBigO.trans_isLittleO (.of_norm_right ?_) (this hdg hg_deriv hg₀ inferInstance)
    simp_rw [g, Function.comp_apply, ← map_sub, e, Completion.coe_toComplL, Completion.norm_coe]
    exact (isBigO_refl _ _).norm_right
  wlog hsm : MeasurableSet s generalizing s
  · -- TODO: I'm getting a timeout without this line. Test with the latest Mathlib
    have aux : MeasurableSingletonClass (E →L[ℝ] F) :=
      OpensMeasurableSpace.toMeasurableSingletonClass
    apply @this (toMeasurable μ s ∩ {x | fderiv ℝ f x = 0})
    · refine hmeas.congr' ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff] at hs
      rcases Metric.eventually_nhds_iff_ball.mp hs with ⟨r, hr₀, hr⟩
      filter_upwards [Ioo_mem_nhdsGT hr₀] with δ ⟨hδ₀, hδr⟩
      rw [inter_assoc, Measure.measure_toMeasurable_inter_of_sFinite, ← inter_assoc,
        inter_right_comm, inter_eq_self_of_subset_left (_ : s ∩ _ ⊆ _)]
      · refine fun y hy ↦ hr _ (closedBall_subset_ball hδr hy.2) hy.1
      · exact (measurableSet_eq.preimage (measurable_fderiv _ _)).inter measurableSet_closedBall
    · exact eventually_mem_nhdsWithin.mono fun x hx ↦ hx.2
    · refine measurableSet_toMeasurable _ _ |>.inter ?_
      refine measurableSet_eq.preimage (measurable_fderiv _ _)
  rw [isLittleO_iff]
  intro c hc
  lift c to ℝ≥0 using hc.le
  rcases hderiv.exists_pos with ⟨C, hC₀, hC⟩
  rw [isBigOWith_iff] at hC
  lift C to ℝ≥0 using hC₀.le
  norm_cast at hc hC₀
  rcases exists_pos_forall_measure_le_exists_mem_sphere_dist_lt_volume_lineMap_mem_lt (E := E)
    (show c / C / 2 ≠ 0 by positivity) with ⟨δ, hδ₀, hδ⟩
  specialize hδ μ
  replace hmeas : ∀ᶠ r in 𝓝[>] 0, μ (sᶜ ∩ closedBall a r) ≤ δ * μ (closedBall a r) := by
    refine hmeas.eventually_const_lt (show 1 - δ < (1 : ℝ≥0∞) by simpa [ENNReal.sub_lt_self_iff])
      |>.mono fun r hr ↦ ?_
    replace hr := ENNReal.mul_lt_of_lt_div hr
    have : μ (closedBall a r ∩ s) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne
    rw [inter_comm, ← sdiff_eq, ← ENNReal.add_le_add_iff_left this, measure_inter_add_sdiff _ hsm,
      ← tsub_le_iff_right, inter_comm]
    rw [ENNReal.sub_mul, one_mul] at hr
    exacts [hr.le, fun _ _ ↦ measure_closedBall_lt_top.ne]
  rw [eventually_nhds_iff_ball]
  rw [EventuallyEq, eventually_nhdsWithin_iff] at hs
  rcases eventually_nhds_iff_ball.mp (hdf.and <| hs.and hC) with ⟨ε, hε₀, hε⟩
  choose hdf hdfs hdfr using hε
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hmeas
  rcases hmeas with ⟨ε', hε₀', hε'⟩
  use min ε ε', by positivity
  intro y hy
  rcases eq_or_ne y a with rfl | hya
  · simp only [sub_self, norm_zero, Real.norm_eq_abs]
    positivity
  obtain ⟨z, hz_mem, hzy, hz_vol⟩ : ∃ z ∈ sphere a ‖y - a‖, dist z y < ↑(c / C / 2) * ‖y - a‖ ∧
      volume {t : ℝ | 0 ≤ t ∧ lineMap a z t ∈ sᶜ ∩ ball a ‖y - a‖} < ↑(c / C / 2) := by
    refine hδ ‖y - a‖ (by simpa [sub_eq_zero]) a (sᶜ ∩ ball a ‖y - a‖) ?_ y (by simp)
    have : Nontrivial E := ⟨⟨_, _, hya⟩⟩
    grw [← Measure.addHaar_closedBall_eq_addHaar_ball, ← hε', ball_subset_closedBall]
    grw [min_le_right] at hy
    simpa [sub_eq_zero, hya, dist_eq_norm_sub] using hy
  have hsub : closedBall a ‖y - a‖ ⊆ ball a ε := by
    apply closedBall_subset_ball
    grw [mem_ball_iff_norm, min_le_left] at hy
    exact hy
  have hz_norm : ‖z - a‖ = ‖y - a‖ := by simpa using hz_mem
  have hyz : ‖f y - f z‖ ≤ (c / 2) * ‖y - a‖ ^ (r + 1) := calc
    ‖f y - f z‖ ≤ C * ‖y - a‖ ^ r * ‖y - z‖ := by
      apply (convex_closedBall a ‖y - a‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      · exact fun w hw ↦ hdf w <| hsub hw
      · intro w hw
        grw [hdfr _ (hsub hw), Real.norm_of_nonneg (by positivity), mem_closedBall_iff_norm.mp hw]
      · exact sphere_subset_closedBall hz_mem
      · simp [dist_eq_norm_sub]
    _ ≤ (c / 2) * ‖y - a‖ ^ (r + 1) := by
      grw [← dist_eq_norm_sub' z y, hzy, Real.rpow_add_one' (by positivity) (by positivity)]
      apply le_of_eq
      push_cast
      field_simp
  have hza : ‖f z - f a‖ ≤ (c / 2) * ‖y - a‖ ^ (r + 1) := by
    grw [norm_sub_le_mul_volume_of_norm_fderiv_le (C := C * ‖y - a‖ ^ r) _ _
      (openSegment_subset_ball_left _)]
    · have H :
          volume.real {t : ℝ | t ∈ Ioo 0 1 ∧ fderiv ℝ f ((lineMap a z) t) ≠ 0} < (c / C / 2) := by
        rw [Measure.real]
        apply ENNReal.toReal_lt_of_lt_ofReal
        norm_cast
        rw [ENNReal.ofReal_coe_nnreal]
        refine lt_of_le_of_lt ?_ hz_vol
        gcongr 2 with t
        rintro ⟨⟨ht₀, ht₁⟩, ht⟩
        have : (lineMap a z) t ∈ ball a ‖y - a‖ := by
          -- TODO: Part of the proof of `openSegment_subset_ball_left`. Move to a lemma?
          rw [mem_ball, dist_lineMap_left, Real.norm_of_nonneg ht₀.le, dist_comm, hz_mem]
          exact mul_lt_of_lt_one_left (by simpa [sub_eq_zero]) ht₁
        refine ⟨ht₀.le, ?_, this⟩
        contrapose! ht
        apply hdfs
        · grw [← hsub, ← ball_subset_closedBall]
          exact this
        · simpa using ht
      grw [H, hz_norm, Real.rpow_add_one' (by positivity) (by positivity)]
      apply le_of_eq
      field_simp
    · intro w hw
      grw [hdfr, Real.norm_of_nonneg (by positivity), mem_ball_iff_norm.mp hw, hz_norm]
      grw [← hsub, ← ball_subset_closedBall, ← hz_norm]
      exact hw
    · exact isOpen_ball
    · apply DifferentiableOn.diffContOnCl_ball (U := ball a ε)
      · exact fun w hw ↦ (hdf w hw).differentiableWithinAt
      · grw [hz_norm, hsub]
    · rintro rfl
      simpa [sub_eq_zero, hya] using hz_norm.symm
  grw [norm_sub_le_norm_sub_add_norm_sub _ (f z), hyz, hza, Real.norm_of_nonneg (by positivity)]
  apply le_of_eq
  field_simp
  ring

theorem isLittleO_norm_rpow_add_one_of_fderiv_of_density_point_of_apply_eq_zero
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → F} {a : E} {r : ℝ}
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E}
    (hr : 0 ≤ r) (hdf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (hderiv : fderiv ℝ f =O[𝓝 a] (‖· - a‖ ^ r)) (hs : ∀ᶠ x in 𝓝[s] a, fderiv ℝ f x = 0)
    (hmeas : Tendsto (fun r ↦ μ (s ∩ closedBall a r) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 1))
    (hf₀ : f a = 0) :
    f =o[𝓝 a] (‖· - a‖ ^ (r + 1)) := by
  simpa [hf₀]
    using sub_isLittleO_norm_rpow_add_one_of_fderiv_of_density_point hr hdf hderiv hs hmeas

end NormedField

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Moreira's charts

Charts straightening a map near points where the rank of its derivative is locally constant, and
atlases of such charts.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/Chart.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; `ContDiffMoreiraHolderAt` is
Mathlib's `ContDiffPointwiseHolderAt`; `LinearMap.range_prodMap` is Mathlib's;
`fderiv_implicitFunction_chartImplicitData_comp_inr` is not a simp lemma (its left-hand side
is not in simp-normal form under the current simp set).
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.
-- Unification as in the Lean release the upstream proofs were written for.
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped unitInterval Topology NNReal
open Asymptotics Filter Set Metric Function

local notation "dim" => Module.finrank ℝ

theorem fderiv_comp_prodMk {𝕜 : Type*} {E F G : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E × F → G} {a : E} {b : F} (hdf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (fun y ↦ f (a, y)) b = fderiv 𝕜 f (a, b) ∘L .inr 𝕜 E F :=
  hdf.hasFDerivAt.comp b (.prodMk (hasFDerivAt_const _ _) (hasFDerivAt_id _)) |>.fderiv

theorem fderiv_comp_prodMk' {𝕜 : Type*} {E F G : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E × F → G} {a : E × F} (hdf : DifferentiableAt 𝕜 f a) :
    fderiv 𝕜 (fun y ↦ f (a.fst, y)) a.snd = fderiv 𝕜 f a ∘L .inr 𝕜 E F :=
  fderiv_comp_prodMk hdf

theorem fderiv_curry {𝕜 : Type*} {E F G : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E × F → G} {a : E} {b : F} (hdf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (curry f a) b = fderiv 𝕜 f (a, b) ∘L .inr 𝕜 E F :=
  fderiv_comp_prodMk hdf

namespace Moreira2001

section
universe x u v w
variable {E : Type u} {F : Type v} {G : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {k : ℕ} {α : I} {s : Set (E × F)} {a : E × F}  {f : E × F → ℝ}

-- This def almost hits the max heartbeats limit. In fact, I've adjusted the proof to avoid it.
-- Idk what makes the proof so slow.
/-- Implicit function data straightening `f` near `a` along the kernel of its partial
derivative in the second variable. -/
@[irreducible]
def chartImplicitData (f : E × F → ℝ) (a : E × F)
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0) :
    ImplicitFunctionData ℝ (E × F) ℝ (E × (fderiv ℝ f a ∘L .inr ℝ E F).ker) where
  leftFun := f
  leftDeriv := fderiv ℝ f a
  hasStrictFDerivAt_leftFun := hfa.contDiffAt.hasStrictFDerivAt <| mod_cast hk
  rightFun := _
  rightDeriv := .prodMap (.id _ _) (Submodule.ClosedComplemented.of_finiteDimensional _).choose
  hasStrictFDerivAt_rightFun := ContinuousLinearMap.hasStrictFDerivAt _
  pt := a
  range_leftDeriv := by
    refine IsSimpleOrder.eq_bot_or_eq_top _ |>.resolve_left ?_
    rw [LinearMap.range_eq_bot, ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]
    contrapose! hdf
    rw [hdf, ContinuousLinearMap.zero_comp]
  range_rightDeriv := by
    have : (Submodule.ClosedComplemented.of_finiteDimensional <|
        (fderiv ℝ f a ∘L .inr ℝ E F).ker).choose.range = ⊤ := by
      apply LinearMap.range_eq_of_proj
      exact Exists.choose_spec (_ : Submodule.ClosedComplemented _)
    rw [ContinuousLinearMap.coe_prodMap, LinearMap.range_prodMap, this]
    exact Submodule.eq_top_iff'.2 fun x ↦
      Submodule.mem_prod.2 ⟨LinearMap.mem_range.2 ⟨x.1, rfl⟩, Submodule.mem_top⟩
  isCompl_ker := by
    have H : (fderiv ℝ f a ∘L .inr ℝ E F).ker.ClosedComplemented :=
      .of_finiteDimensional _
    have hmem : ∀ (x : E) (y : F), (x, y) ∈ ((ContinuousLinearMap.id ℝ E).prodMap
        (Submodule.ClosedComplemented.of_finiteDimensional
          (fderiv ℝ f a ∘L .inr ℝ E F).ker).choose).ker ↔ x = 0 ∧ H.choose y = 0 :=
      fun x y ↦ LinearMap.mem_ker.trans Prod.ext_iff
    constructor
    · rw [Submodule.disjoint_def]
      rintro ⟨x, y⟩ hxy hker
      obtain ⟨rfl, hy⟩ := (hmem x y).1 hker
      have hyK : y ∈ (fderiv ℝ f a ∘L .inr ℝ E F).ker :=
        LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hxy)
      have h₁ : (⟨y, hyK⟩ : (fderiv ℝ f a ∘L .inr ℝ E F).ker) = 0 :=
        (H.choose_spec ⟨y, hyK⟩).symm.trans hy
      have h₂ : y = 0 := congrArg Subtype.val h₁
      rw [h₂]
      rfl
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      rintro ⟨x, y⟩
      obtain ⟨z, hz⟩ : ∃ z : F, fderiv ℝ f a (x, z) = 0 := by
        have : (fderiv ℝ f a ∘L .inr ℝ _ _).range = ⊤ := by
          refine IsSimpleOrder.eq_bot_or_eq_top _ |>.resolve_left ?_
          rwa [LinearMap.range_eq_bot, ← ContinuousLinearMap.toLinearMap_zero,
            ContinuousLinearMap.coe_inj]
        rw [Submodule.eq_top_iff'] at this
        refine this (-fderiv ℝ f a (x, 0)) |>.imp fun z hz ↦ ?_
        rw [← (x, z).fst_add_snd, map_add]
        simpa [eq_neg_iff_add_eq_zero, add_comm] using hz
      rcases Submodule.codisjoint_iff_exists_add_eq.mp
        (LinearMap.isCompl_of_proj H.choose_spec).codisjoint (y - z)
        with ⟨w, t, hw, ht, hsub⟩
      refine ⟨(x, w + z), (0, t), ?ker, (hmem 0 t).2 ⟨rfl, LinearMap.mem_ker.1 ht⟩, ?add⟩
      case ker =>
        rwa [← zero_add x, ← Prod.mk_add_mk, LinearMap.mem_ker, map_add,
          ContinuousLinearMap.coe_coe, hz, add_zero]
      case add =>
        rw [Prod.mk_add_mk, add_zero, add_right_comm w z t, hsub, sub_add_cancel]

@[simp]
theorem chartImplicitData_leftFun {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0) :
    (chartImplicitData f a hfa hk hdf).leftFun = f := by
  simp [chartImplicitData]

@[simp]
theorem chartImplicitData_leftDeriv {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0) :
    (chartImplicitData f a hfa hk hdf).leftDeriv = fderiv ℝ f a := by
  simp [chartImplicitData]

@[simp]
theorem fst_rightFun_chartImplicitData {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0)
    (x : E × F) : ((chartImplicitData f a hfa hk hdf).rightFun x).1 = x.1 := by
  unfold chartImplicitData
  rfl

@[simp]
theorem chartImplicitData_pt {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0) :
    (chartImplicitData f a hfa hk hdf).pt = a := by
  simp [chartImplicitData]

theorem chartImplicitData_rightDeriv_apply_ker {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0)
    (x : E) {y : F} (hy : fderiv ℝ f a (0, y) = 0) :
    (chartImplicitData f a hfa hk hdf).rightDeriv (x, y) = (x, ⟨y, by simpa⟩) := by
  unfold chartImplicitData
  exact Prod.ext rfl ((Submodule.ClosedComplemented.of_finiteDimensional
    (fderiv ℝ f a ∘L .inr ℝ E F).ker).choose_spec ⟨y, by simpa using hy⟩)

theorem fderiv_implicitFunction_chartImplicitData_apply_mk_zero {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0)
    (y : (fderiv ℝ f a ∘L ContinuousLinearMap.inr ℝ E F).ker) :
    fderiv ℝ ((chartImplicitData f a hfa hk hdf).implicitFunction (f a))
      ((chartImplicitData f a hfa hk hdf).rightFun a) (0, y) = (0, y.1) := by
  convert (chartImplicitData f a hfa hk hdf).fderiv_implicitFunction_apply_eq_iff.mpr _
  · simp
  · simp
  · constructor
    · cases y with | mk y hy => simpa using hy
    · apply chartImplicitData_rightDeriv_apply_ker
      cases y with | mk y hy => simpa using hy

theorem fderiv_implicitFunction_chartImplicitData_comp_inr {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0) :
    fderiv ℝ ((chartImplicitData f a hfa hk hdf).implicitFunction (f a))
      ((chartImplicitData f a hfa hk hdf).rightFun a) ∘L .inr ℝ E _ =
      .inr ℝ E F ∘L Submodule.subtypeL _ := by
  ext1 x
  exact fderiv_implicitFunction_chartImplicitData_apply_mk_zero hfa hk hdf x

theorem fst_implicitFunction_chartImplicitData_eventuallyEq {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0) :
    Prod.fst ∘ (chartImplicitData f a hfa hk hdf).implicitFunction (f a)
      =ᶠ[𝓝 ((chartImplicitData f a hfa hk hdf).rightFun a)] Prod.fst := by
  have := (continuousAt_const.prodMk continuousAt_id).eventually
    (chartImplicitData f a hfa hk hdf).rightFun_implicitFunction
  rw [chartImplicitData_pt] at this
  filter_upwards [this] with x hx
  have h₁ := congrArg Prod.fst hx
  rw [fst_rightFun_chartImplicitData, chartImplicitData_leftFun] at h₁
  exact h₁

theorem map_implicitFunction_chartImplicitData_nhdsWithin_preimage {f : E × F → ℝ} {a : E × F}
    (hfa : ContDiffPointwiseHolderAt k α f a) (hk : k ≠ 0) (hdf : fderiv ℝ f a ∘L .inr ℝ E F ≠ 0)
    (s : Set (E × F)) (hfs : f =ᶠ[𝓝[s] a] 0) (ha : a ∈ s) :
    letI ψ := chartImplicitData f a hfa hk hdf
    (𝓝[ψ.implicitFunction 0 ⁻¹' s] (ψ.rightFun a)).map (ψ.implicitFunction 0) = 𝓝[s] a := by
  set ψ := chartImplicitData f a hfa hk hdf
  convert ψ.map_implicitFunction_nhdsWithin_preimage s using 1
  · simp [ψ, hfs.self_of_nhdsWithin ha]
  · rw [nhdsWithin_inter', inf_of_le_left]
    · congr 1
      simp [ψ]
    · rw [le_principal_iff, chartImplicitData_pt]
      filter_upwards [hfs] with x hx
      simp [ψ, hx, hfs.self_of_nhdsWithin ha]

/-- `a` is a point of `s` at which every `C^{k+(α)}` function vanishing on `s` near `a` has zero
partial derivative in the second variable. -/
def IsLargeAt (k : ℕ) (α : I) (s : Set (E × G)) (a : E × G) : Prop :=
  ∀ f : E × G → ℝ, (∀ᶠ x in 𝓝[s] a, ContDiffPointwiseHolderAt k α f x) → f =ᶠ[𝓝[s] a] 0 →
    fderiv ℝ f a ∘L .inr ℝ E G = 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Definition of `IsLargeAt` talks about `f : E × F → ℝ` only,
but it implies a similar statement for any codomain. -/
theorem IsLargeAt.fderiv_comp_inr_eq_zero (h : IsLargeAt k α s a) {f : E × F → G}
    (hf : ∀ᶠ x in 𝓝[s] a, ContDiffPointwiseHolderAt k α f x) (hf₀ : f =ᶠ[𝓝[s] a] 0) :
    fderiv ℝ f a ∘L .inr ℝ E F = 0 := by
  by_cases hfa : DifferentiableAt ℝ f a
  · unfold IsLargeAt at h
    contrapose! h
    rcases ContinuousLinearMap.exists_ne_zero h with ⟨x, hx⟩
    rcases exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hx) with ⟨g, hg₁, hgx⟩
    refine ⟨g ∘ f, hf.mono fun x hx ↦ hx.continuousLinearMap_comp g,
      hf₀.mono <| by simp +contextual, ?_⟩
    rw [fderiv_comp _ (by fun_prop) hfa]
    apply ne_of_apply_ne (· x)
    simp_all
  · simp [fderiv_zero_of_not_differentiableAt hfa]

/-- A chart for Moreira's argument: a `C^{k+(α)}` map `E × Dom → E × F` preserving the first
coordinate, with injective derivative on `set`, mapping `set` into `s`. -/
structure Chart (k : ℕ) (α : I) (s : Set (E × F)) where
  /-- The second factor of the domain. -/
  Dom : Type v
  /-- `Dom` is a normed group. -/
  [instNormedAddCommGroupDom : NormedAddCommGroup Dom]
  /-- `Dom` is a real normed space. -/
  [instNormedSpaceDom : NormedSpace ℝ Dom]
  /-- `Dom` is finite-dimensional. -/
  [instFiniteDimensional : FiniteDimensional ℝ Dom]
  /-- The chart map. -/
  toFun : E × Dom → E × F
  /-- The set on which the chart is used. -/
  set : Set (E × Dom)
  /-- The chart preserves the first coordinate. -/
  fst_apply (x) : (toFun x).fst = x.fst
  /-- The chart is `C^{k+(α)}` on `set`. -/
  contDiffPointwiseHolderAt {x} : x ∈ set → ContDiffPointwiseHolderAt k α toFun x
  /-- The chart has injective derivative on `set`. -/
  injective_fderiv {x} : x ∈ set → Injective (fderiv ℝ toFun x)
  /-- `Dom` has dimension at most that of `F`. -/
  finrank_le : dim Dom ≤ dim F
  /-- The chart maps `set` into `s`. -/
  mapsTo : MapsTo toFun set s

namespace Chart

attribute [instance] instNormedAddCommGroupDom instNormedSpaceDom instFiniteDimensional
attribute [coe] toFun
attribute [simp] fst_apply

instance : CoeFun (Chart k α s) fun ψ ↦ E × ψ.Dom → E × F where
  coe := toFun

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem prodMk_fst_snd_apply (φ : Chart k α s) (x : E × φ.Dom) :
    (x.1, (φ x).2) = φ x := by
  ext <;> simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem prodMk_snd_apply_mk (φ : Chart k α s) (x : E) (y : φ.Dom) :
    (x, (φ (x, y)).snd) = φ (x, y) := by
  ext <;> simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem continuousAt (f : Chart k α s) {x : E × f.Dom} (hx : x ∈ f.set) :
    ContinuousAt f x :=
  f.contDiffPointwiseHolderAt hx |>.continuousAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem contDiffAt (f : Chart k α s) {x : E × f.Dom} (hx : x ∈ f.set) :
    ContDiffAt ℝ k f x :=
  f.contDiffPointwiseHolderAt hx |>.contDiffAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem eventually_differentiableAt (f : Chart k α s) {x : E × f.Dom} (hx : x ∈ f.set)
      (hk : k ≠ 0) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  f.contDiffAt hx |>.eventually (by simp) |>.mono fun y hy ↦
    hy.differentiableAt (by simpa [Nat.one_le_iff_ne_zero])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem differentiableAt (f : Chart k α s) (hk : k ≠ 0) {x : E × f.Dom} (hx : x ∈ f.set) :
    DifferentiableAt ℝ f x :=
  f.contDiffPointwiseHolderAt hx |>.differentiableAt hk

/-- The identity chart. -/
@[simps -fullyApplied]
protected def id : Chart k α s where
  Dom := F
  toFun := id
  set := s
  fst_apply _ := rfl
  contDiffPointwiseHolderAt _ := .id
  injective_fderiv := by simp [injective_id]
  finrank_le := le_rfl
  mapsTo := mapsTo_id _

instance : Inhabited (Chart k α s) := ⟨.id⟩

theorem exists_dim_lt_map_nhdsWithin_eq (hs : ¬IsLargeAt k α s a)
    (hk : k ≠ 0) (has : a ∈ s) :
    ∃ (ψ : Chart k α s) (pt : E × ψ.Dom),
      dim ψ.Dom < dim F ∧ pt ∈ ψ.set ∧ map ψ (𝓝[ψ.set] pt) = 𝓝[s] a := by
  unfold IsLargeAt at hs
  push Not at hs
  rcases hs with ⟨f, hfk, hf₀, hdf⟩
  set ψ := chartImplicitData f a (hfk.self_of_nhdsWithin has) hk hdf
  set g := ψ.implicitFunction 0
  have hae : a ∈ ψ.toOpenPartialHomeomorph.source := by
    simpa [ψ] using ψ.pt_mem_toOpenPartialHomeomorph_source
  have hfa₀ : f a = 0 := hf₀.self_of_nhdsWithin has
  have hfka : ContDiffPointwiseHolderAt k α f a := hfk.self_of_nhdsWithin has
  have hga : g (ψ.rightFun a) = a := by
    simpa [g, ψ, hfa₀] using ψ.implicitFunction_apply_image.self_of_nhds
  have hg_tendsto : Tendsto g (𝓝 (ψ.rightFun a)) (𝓝 a) := by
    convert ψ.differentiableAt_implicitFunction.continuousAt.tendsto
    · simp [ψ, hfa₀]
    · simp [ψ]
    · simpa [ψ] using ψ.implicitFunction_apply_image.self_of_nhds.symm
  have Hmem_target : ∀ᶠ x in 𝓝 (ψ.rightFun a), (0, x) ∈ ψ.toOpenPartialHomeomorph.target := by
    refine (ψ.toOpenPartialHomeomorph.open_target.preimage (by fun_prop)).eventually_mem ?_
    have h := ψ.map_pt_mem_toOpenPartialHomeomorph_target
    have hpt : ψ.pt = a := chartImplicitData_pt hfka hk hdf
    have hlf : ψ.leftFun = f := chartImplicitData_leftFun hfka hk hdf
    rw [hpt, hlf, hfa₀] at h
    exact h
  have Hfst : ∀ᶠ x in 𝓝 (ψ.rightFun a), (g x).fst = x.fst := by
    simpa [g, ψ, EventuallyEq, hfa₀]
      using fst_implicitFunction_chartImplicitData_eventuallyEq hfka hk hdf
  have Hcomp_inr : ∀ᶠ x in 𝓝 (ψ.rightFun a), fderiv ℝ f (g x) ∘L .inr ℝ E F ≠ 0 := by
    apply Filter.Tendsto.eventually_ne _ hdf
    refine (ContinuousLinearMap.precomp _ (.inr ℝ E F)).continuous.tendsto _ |>.comp ?_
    refine (hfka.contDiffAt.continuousAt_fderiv (mod_cast hk)).tendsto.comp hg_tendsto
  have HisInvertible : ∀ᶠ x in 𝓝 (ψ.rightFun a), (fderiv ℝ ψ.prodFun (g x)).IsInvertible := by
    suffices (fderiv ℝ ψ.prodFun ψ.pt).IsInvertible by
      simp only [ψ, chartImplicitData_pt] at this
      apply this.eventually
      refine (ContDiffAt.continuousAt_fderiv ?_ (n := k) (mod_cast hk)).tendsto.comp hg_tendsto
      simp +unfoldPartialApp only [ψ, ImplicitFunctionData.prodFun, chartImplicitData]
      exact hfka.contDiffAt.prodMk (by fun_prop)
    rw [ψ.hasStrictFDerivAt.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.isInvertible_equiv
  have HcontDiff : ∀ᶠ x in 𝓝 (ψ.rightFun a), (g x ∈ s → ContDiffPointwiseHolderAt k α g x) := by
    rw [← map_implicitFunction_chartImplicitData_nhdsWithin_preimage hfka hk hdf s hf₀ has,
      eventually_map, eventually_nhdsWithin_iff] at hfk
    filter_upwards [Hmem_target, HisInvertible, hfk] with x hx₁ hx₂ hx₃ hgx
    suffices ContDiffPointwiseHolderAt k α ψ.toOpenPartialHomeomorph.symm (0, x) from
      this.comp x (.prodMk .const .id) hk
    apply OpenPartialHomeomorph.contDiffPointwiseHolderAt_symm _ hx₁ hx₂
    have hlf : ∀ y, ψ.leftFun y = f y := congrFun (chartImplicitData_leftFun hfka hk hdf)
    have hfun : ⇑ψ.toOpenPartialHomeomorph = fun y ↦ (f y, ψ.rightFun y) := by
      funext y
      rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply, hlf]
    have hR : ∀ p, ContDiffPointwiseHolderAt k α ψ.rightFun p := by
      intro p
      simp only [ψ]
      unfold chartImplicitData
      exact ContinuousLinearMap.contDiffPointwiseHolderAt _
    rw [hfun]
    exact (hx₃ hgx).prodMk (hR _)
  rcases _root_.eventually_nhds_iff.mp (Hmem_target.and <| Hfst.and <| Hcomp_inr.and <|
    HisInvertible.and HcontDiff) with ⟨U, hU, hUo, hUmem⟩
  choose hU_target hU_fst hUcomp_inr hUinv hUk using hU
  refine ⟨⟨_, fun x ↦ (x.1, (g x).2), U ∩ g ⁻¹' s, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩, ψ.rightFun a,
    ?_, ?_, ?_⟩
  · rintro x ⟨hxU, hxs⟩
    exact .prodMk .fst <| .comp x .snd (hUk _ hxU hxs) hk
  · rintro x ⟨hxU, hgx⟩
    have : (fun y ↦ (y.1, (g y).2)) =ᶠ[𝓝 x] g := by
      filter_upwards [hUo.eventually_mem hxU] with y hyU
      rw [← hU_fst y hyU]
    rw [this.fderiv_eq]
    have : fderiv ℝ g x = _ :=
      ψ.toOpenPartialHomeomorph.hasFDerivAt_symm_inverse (hU_target x hxU) (hUinv x hxU)
      |>.comp x
        (ContinuousLinearMap.inr ℝ ℝ (E × (fderiv ℝ f a ∘L .inr ℝ E F).ker)).hasFDerivAt |>.fderiv
    rw [this, ContinuousLinearMap.coe_comp]
    apply Injective.comp
    · exact (hUinv _ hxU).inverse.injective
    · exact fun v w h ↦ congrArg Prod.snd h
  · exact Submodule.finrank_le _
  · rintro x ⟨hxU, hgx⟩
    simpa only [← hU_fst x hxU]
  · apply Submodule.finrank_lt
    simpa [SetLike.ext_iff, DFunLike.ext_iff] using hdf
  · refine ⟨hUmem, ?_⟩
    change g (ψ.rightFun a) ∈ s
    rw [hga]
    exact has
  · simp only
    rw [← map_implicitFunction_chartImplicitData_nhdsWithin_preimage hfka hk hdf _ hf₀ has,
      nhdsWithin_inter_of_mem]
    · apply Filter.map_congr
      filter_upwards [mem_nhdsWithin_of_mem_nhds <| hUo.mem_nhds hUmem] with x hxU
      rw [← hU_fst x hxU]
    · exact mem_nhdsWithin_of_mem_nhds <| hUo.mem_nhds hUmem

/-- The composition of two charts. -/
@[simps -fullyApplied]
protected def comp (g : Chart k α s) (f : Chart k α g.set) (hk : k ≠ 0) :
    Chart k α s where
  Dom := f.Dom
  toFun := g ∘ f
  set := f.set
  fst_apply := by simp
  contDiffPointwiseHolderAt {x} hx :=
    g.contDiffPointwiseHolderAt (f.mapsTo hx) |>.comp x (f.contDiffPointwiseHolderAt hx) hk
  injective_fderiv {x} hx := by
    rw [fderiv_comp]
    · exact (g.injective_fderiv (f.mapsTo hx)).comp <| f.injective_fderiv hx
    · exact g.differentiableAt hk (f.mapsTo hx)
    · exact f.differentiableAt hk hx
  finrank_le := f.finrank_le.trans g.finrank_le
  mapsTo := g.mapsTo.comp f.mapsTo

/-- The restriction of a chart to a subset. -/
@[simps -fullyApplied]
def restr (f : Chart k α s) (t : Set (E × f.Dom)) : Chart k α s where
  Dom := f.Dom
  toFun := f
  set := f.set ∩ t
  fst_apply := by simp
  contDiffPointwiseHolderAt hx := f.contDiffPointwiseHolderAt hx.1
  injective_fderiv hx := f.injective_fderiv hx.1
  finrank_le := f.finrank_le
  mapsTo := f.mapsTo.mono_left inter_subset_left

/-- A chart of order `k` as a chart of order `l ≤ k`. -/
@[simps -fullyApplied]
def ofLE (ψ : Chart k α s) (l : ℕ) (hl : l ≤ k) : Chart l α s where
  __ := ψ
  contDiffPointwiseHolderAt hx := ψ.contDiffPointwiseHolderAt hx |>.of_order_le hl

end Chart

/-- A countable family of charts whose images of large points cover `s`. -/
structure Atlas (k : ℕ) (α : I) (s : Set (E × F)) where
  /-- The charts. -/
  charts : Set (Chart k α s)
  /-- There are countably many charts. -/
  countable : charts.Countable
  /-- The images of the large points of the charts cover `s`. -/
  subset_biUnion_isLargeAt : s ⊆ ⋃ f ∈ charts, f '' {x ∈ f.set | IsLargeAt k α f.set x}

theorem nonempty_atlas {k : ℕ} (hk : k ≠ 0) (α : I) (s : Set (E × F)) :
    Nonempty (Atlas k α s) := by
  induction hF : dim F using Nat.strongRecOn generalizing F with | _ n ihn
  subst n
  set t := {x | IsLargeAt k α s x}
  choose! f pt hdim_lt hpt_mem hf_map
    using fun x (hx : x ∈ s \ t) ↦ Chart.exists_dim_lt_map_nhdsWithin_eq hx.2 hk hx.1
  have hf_mem : ∀ x ∈ s \ t, f x '' (f x).set ∈ 𝓝[s \ t] x := fun x hx ↦ by
    apply nhdsWithin_mono _ sdiff_subset
    rw [← hf_map x hx]
    exact image_mem_map self_mem_nhdsWithin
  rcases TopologicalSpace.countable_cover_nhdsWithin hf_mem with ⟨u, hut, huc, htu⟩
  have Ψ : ∀ x ∈ u, Atlas k α (f x).set := fun x hx ↦
    Classical.choice (ihn _ (hdim_lt x <| hut hx) _ rfl)
  refine
    ⟨insert .id (⋃ (x) (hx : x ∈ u), (fun g ↦ (f x).comp g hk) '' (Ψ x hx).charts),
    (huc.biUnion fun x hx ↦ (Ψ x hx).countable.image _).insert _, ?_⟩
  rw [biUnion_insert]
  intro x hx
  by_cases hxt : IsLargeAt k α s x
  · left
    exact ⟨x, ⟨hx, hxt⟩, rfl⟩
  · right
    simp only [biUnion_iUnion, biUnion_image, Chart.comp]
    rcases mem_iUnion₂.mp (htu ⟨hx, hxt⟩) with ⟨i, hiu, y, hy, rfl⟩
    rcases mem_iUnion₂.mp ((Ψ i hiu).subset_biUnion_isLargeAt hy) with ⟨g, hgS, z, hz, rfl⟩
    refine mem_iUnion_of_mem i <| mem_iUnion_of_mem hiu <| mem_biUnion hgS ?_
    apply mem_image_of_mem
    exact hz

end

namespace Atlas

universe x u v w

/-- A choice of an atlas of order `k + 1`. -/
def choice {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (k : ℕ) (α : I) (s : Set (E × F)) : Atlas (k + 1) α s :=
  Classical.choice (nonempty_atlas k.succ_ne_zero α s)

-- TODO: If the variables are still there, then Lean uses them.
set_option linter.unusedVariables false in
/-- The atlas of order `1` used in the proof of the main theorem, built by recursion on `k`. -/
def main {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) (α : I) (s : Set (E × F)), Atlas 1 α s
  | _, _, _, _, 0, α, s => choice 0 α s
  | _, _, _, _, k + 1, α, s =>
    let Ψ := choice k α s
    { charts := ⋃ ψ ∈ Ψ.charts,
        (fun φ ↦
          ((ψ.ofLE 1 (by simp)).restr {x | IsLargeAt (k + 1) α ψ.set x}).comp φ one_ne_zero) ''
          (main k α {x ∈ ψ.set | IsLargeAt (k + 1) α ψ.set x}).charts
      countable := Ψ.countable.biUnion fun _ _ ↦ (main _ _ _).countable.image _
      subset_biUnion_isLargeAt := by
        refine Ψ.subset_biUnion_isLargeAt.trans ?_
        simp only [biUnion_iUnion, biUnion_image]
        gcongr with ψ hψ
        rintro _ ⟨x, hx, rfl⟩
        rcases mem_iUnion₂.mp
          ((main k α {x ∈ ψ.set | IsLargeAt (k + 1) α ψ.set x}).subset_biUnion_isLargeAt hx)
          with ⟨φ, hφ, y, hy, rfl⟩
        refine mem_biUnion hφ ?_
        exact ⟨y, hy, rfl⟩ }

end Atlas

end Moreira2001

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Estimates in Moreira's charts

Big-O and little-o estimates for maps written in Moreira's charts.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/ChartEstimates.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; `ContDiffMoreiraHolderAt` is
Mathlib's `ContDiffPointwiseHolderAt`.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.
-- Unification as in the Lean release the upstream proofs were written for.
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology NNReal
open Asymptotics Filter Set Metric Function MeasureTheory Measure

local notation "dim" => Module.finrank ℝ

namespace Moreira2001


namespace Chart

universe u v w

variable {E : Type u} {F : Type v} {G : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {α : I} {s : Set (E × F)} {a : E × F}

instance (ψ : Chart k α s) : MeasurableSpace ψ.Dom := borel _

instance (ψ : Chart k α s) : BorelSpace ψ.Dom := ⟨rfl⟩

theorem eventually_contDiffAt_comp {f : E × F → G} {ψ : Chart 1 α s} {x : E × ψ.Dom}
    (hx : x ∈ ψ.set) (hfk : ∀ᶠ (y : E × F) in 𝓝[s] ψ x, ContDiffPointwiseHolderAt k α f y)
    (hk : k ≠ 0) :
    ∀ᶠ y in 𝓝 x.2, ContDiffAt ℝ 1 (fun y ↦ f (ψ (x.1, y))) y := by
  have htendsto : Tendsto (fun y ↦ ψ (x.1, y)) (𝓝 x.2) (𝓝 (ψ x)) :=
    ψ.continuousAt hx |>.comp (continuousAt_const.prodMk continuousAt_id) |>.tendsto
  filter_upwards [htendsto.eventually <|
    hfk.self_of_nhdsWithin (ψ.mapsTo hx) |>.contDiffAt |>.eventually (by simp),
    (continuousAt_const.prodMk continuousAt_id).eventually <|
      ψ.contDiffPointwiseHolderAt hx |>.contDiffAt.eventually (by simp)] with y hfy hψy
  exact .comp _ (hfy.of_le (by simpa [Nat.one_le_iff_ne_zero])) <|
    .comp _ (hψy.of_le (by simp)) (by fun_prop)

theorem eventually_differentiableAt_comp {f : E × F → G} {ψ : Chart 1 α s} {x : E × ψ.Dom}
    (hx : x ∈ ψ.set) (hfk : ∀ᶠ (y : E × F) in 𝓝[s] ψ x, ContDiffPointwiseHolderAt k α f y)
    (hk : k ≠ 0) :
    ∀ᶠ y in 𝓝 x.2, DifferentiableAt ℝ (fun y ↦ f (ψ (x.1, y))) y := by
  exact eventually_contDiffAt_comp hx hfk hk |>.mono fun y hy ↦
    hy.differentiableAt (by simp)

theorem fderiv₂_comp_eventuallyEq {f : E × F → G} (ψ : Chart 1 α s) {x : E × ψ.Dom} (hx : x ∈ ψ.set)
    (hfk : ContDiffAt ℝ k f (ψ x)) (hk : k ≠ 0) :
    (fderiv ℝ fun y ↦ f (ψ (x.1, y))) =ᶠ[𝓝 x.2] fun y ↦
      (fderiv ℝ f (ψ (x.1, y)) ∘L .inr ℝ E F) ∘L (fderiv ℝ (fun y ↦ (ψ (x.1, y)).2) y) := by
  have hdf : ∀ᶠ y in 𝓝 x.2, DifferentiableAt ℝ f (ψ (x.1, y)) := by
    have : ContinuousAt (fun y ↦ ψ (x.1, y)) x.2 := by
      have := ψ.continuousAt hx
      fun_prop
    exact this.eventually <| hfk.eventually (by simp) |>.mono fun y hy ↦
        hy.differentiableAt (by simpa [Nat.one_le_iff_ne_zero])
  have hdψ : ∀ᶠ y in 𝓝 x.2, DifferentiableAt ℝ ψ (x.1, y) := by
    have : ContinuousAt (x.1, ·) x.2 := by fun_prop
    exact this.eventually <| ψ.eventually_differentiableAt hx (by simp)
  filter_upwards [hdf, hdψ] with y hfy hψy
  rw [← fderiv_comp_prodMk', ← fderiv_comp (f := fun y ↦ (ψ (x.1, y)).2)]
  · simp [Function.comp_def]
  · simp only [Chart.fst_apply]
    rw [← Chart.prodMk_fst_snd_apply] at hfy
    fun_prop
  · fun_prop
  · simpa using hfy

theorem step_aux {f : E × F → G} (ψ : Chart 1 α s) {x : E × ψ.Dom} (hx : x ∈ ψ.set)
    (hfk : ContDiffAt ℝ k f (ψ x)) (hk : k ≠ 0) :
    (fderiv ℝ fun y ↦ f (ψ (x.1, y))) =O[𝓝 x.2]
      fun y ↦ (fderiv ℝ f (ψ (x.1, y)) ∘L .inr ℝ E F) := by
  calc
    _ =ᶠ[𝓝 x.2] (fun y ↦ (fderiv ℝ f (ψ (x.1, y)) ∘L .inr ℝ E F) ∘L
                  fderiv ℝ (fun y ↦ (ψ (x.1, y)).2) y) := by
      apply ψ.fderiv₂_comp_eventuallyEq hx hfk hk
    _ =O[𝓝 x.2] fun y ↦ ‖fderiv ℝ f (ψ (x.1, y)) ∘L .inr ℝ E F‖ *
                  ‖fderiv ℝ (fun z ↦ (ψ (x.1, z)).2) y‖ := by
      refine .of_norm_le fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _
    _ =O[𝓝 x.2] fun y ↦ (fderiv ℝ f (ψ (x.1, y)) ∘L .inr ℝ E F) := by
      have : ContinuousAt (fderiv ℝ (fun z ↦ (ψ (x.1, z)).2)) x.2 := by
        refine ContDiffAt.continuousAt_fderiv ?_ (n := 1) (by simp)
        have := ψ.contDiffPointwiseHolderAt hx |>.contDiffAt |>.of_le (m := 1) (by simp)
        fun_prop
      refine (isBigO_refl _ _).mul (this.isBigO_one ℝ).norm_left |>.trans ?_
      simp [isBigO_refl]


end Chart

namespace Atlas

section Aux

universe u v w

variable {E : Type u} {F : Type v} {G : Type (max v w)}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {α : I} {s : Set (E × F)} {a : E × F}
  {f : E × F → G} {ψ : Chart 1 α s} {x : E × ψ.Dom}

-- TODO: this proof was written before I extracted some lemmas.
-- Reuse them here.
theorem isBigO_main_aux
    (hψ : ψ ∈ (main k α s).charts) (hx : x ∈ ψ.set)
    (hfk : ∀ᶠ y in 𝓝[s] (ψ x), ContDiffPointwiseHolderAt k α f y)
    (hf₀ : f =ᶠ[𝓝[s] (ψ x)] 0) :
    (fun y ↦ f (ψ (x.1, y))) =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ)) := by
  induction k generalizing F G with
  | zero =>
    calc
      _ =O[𝓝 x.2] (fun y ↦ ‖ψ (x.1, y) - ψ x‖ ^ (α : ℝ)) := by
        replace hfk := hfk.self_of_nhdsWithin (ψ.mapsTo hx)
        rw [ContDiffPointwiseHolderAt.zero_order_iff] at hfk
        have := hfk.2.comp_tendsto
          ((ψ.continuousAt hx).comp (continuousAt_const.prodMk continuousAt_id))
        simpa [Function.comp_def, hf₀.self_of_nhdsWithin (ψ.mapsTo hx)] using this
      _ =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (α : ℝ)) := by
        have := ψ.differentiableAt one_ne_zero hx |>.isBigO_sub |>.norm_norm
          |>.rpow α.2.1 (by simp [EventuallyLE])
          |>.comp_tendsto (k := (x.1, ·)) (continuousAt_const.prodMk continuousAt_id)
        simpa [Function.comp_def, Prod.sub_def] using this
      _ = _ := by simp
  | succ k ihk =>
    simp only [main, mem_iUnion, mem_image] at hψ
    rcases hψ with ⟨ψ, hψ, φ, hφ, rfl⟩
    suffices (fun y ↦ f (ψ (φ (x.1, y)))) =O[𝓝 x.2] fun y ↦ ‖y - x.2‖ ^ (k + α + 1 : ℝ) by
      simpa [add_right_comm _ (1 : ℝ)]
    have hmems : ψ (φ x) ∈ s := ψ.mapsTo (φ.mapsTo hx).1
    have hψ_tendsto : Tendsto ψ (𝓝[ψ.set] (φ x)) (𝓝[s] (ψ (φ x))) :=
      .inf (ψ.continuousAt (φ.mapsTo hx).1) ψ.mapsTo.tendsto
    have hkey :
        (fun y ↦ fderiv ℝ (f ∘ ψ) (φ (x.1, y)) ∘L .inr ℝ E ψ.Dom) =O[𝓝 x.2]
          (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ)) := by
      refine ihk (f := fun z ↦ fderiv ℝ (f ∘ ψ) z ∘L .inr ℝ _ _) hφ hx ?_ ?_
      · filter_upwards [eventually_mem_nhdsWithin,
          (hψ_tendsto.eventually hfk).filter_mono (nhdsWithin_mono _ (sep_subset _ _))]
          with y hy hfy
        refine (hfy.comp y ?_ k.succ_ne_zero).fderiv k.lt_add_one |>.continuousLinearMap_comp
          (.precomp _ (.inr ℝ E ψ.Dom))
        exact ψ.contDiffPointwiseHolderAt hy.1
      · rw [EventuallyEq, eventually_nhdsWithin_iff]
        replace hfk := hψ_tendsto.eventually hfk
        rw [eventually_nhdsWithin_iff, ← eventually_eventually_nhds] at hfk
        replace hf₀ := hψ_tendsto.eventually hf₀
        rw [eventually_nhdsWithin_iff, ← eventually_eventually_nhds] at hf₀
        filter_upwards [hfk, hf₀] with y hy_contDiff hy₀ hy_mem
        apply hy_mem.2.fderiv_comp_inr_eq_zero
        · rw [eventually_nhdsWithin_iff]
          filter_upwards [hy_contDiff] with z hz hz_mem
          exact .comp z (hz hz_mem) (ψ.contDiffPointwiseHolderAt hz_mem) k.succ_ne_zero
        · rwa [EventuallyEq, eventually_nhdsWithin_iff]
    have hφdiff : ∀ᶠ y in 𝓝 x.2, DifferentiableAt ℝ φ (x.1, y) := by
      refine Continuous.prodMk_right _ |>.tendsto _ |>.eventually ?_
      exact φ.contDiffPointwiseHolderAt hx |>.contDiffAt |>.eventually (by simp)
        |>.mono fun y hy ↦ hy.differentiableAt (by simp)
    have hψdiff : ∀ᶠ y in 𝓝 x.2, DifferentiableAt ℝ ψ (φ (x.1, y)) := by
      have := (φ.continuousAt hx).comp (continuousAt_const.prodMk continuousAt_id)
      refine this.eventually ?_
      exact ψ.contDiffPointwiseHolderAt (φ.mapsTo hx).1 |>.contDiffAt |>.eventually (by simp)
        |>.mono fun y hy ↦ hy.differentiableAt (by simp)
    have hfdiff : ∀ᶠ y in 𝓝 x.2, DifferentiableAt ℝ f (ψ (φ (x.1, y))) := by
      have : ContinuousAt (fun y ↦ ψ (φ (x.1, y))) x.2 := by
        have := hψdiff.self_of_nhds.continuousAt
        have := φ.continuousAt hx
        fun_prop
      refine this.eventually ?_
      exact hfk.self_of_nhdsWithin hmems |>.contDiffAt |>.eventually (by simp)
        |>.mono fun y hy ↦ hy.differentiableAt (by simp)
    apply isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero
    · exact add_nonneg k.cast_nonneg α.2.1
    · filter_upwards [hφdiff, hψdiff, hfdiff] with y hφy hψy hfy
      exact .comp _ hfy <| .comp _ hψy <| .comp _ hφy (by fun_prop)
    · refine (φ.step_aux (f := (f <| ψ ·)) (k := k + 1) hx ?_ (by simp)).trans hkey
      refine .comp _ ?_ ?_
      · exact hfk.self_of_nhdsWithin (Chart.mapsTo _ hx) |>.contDiffAt
      · exact ψ.contDiffAt (φ.mapsTo hx).1
    · exact hf₀.self_of_nhdsWithin hmems

end Aux

universe u v w

variable {E : Type u} {F : Type v} {G : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {α : I} {s : Set (E × F)} {a : E × F}
  {f : E × F → G} {ψ : Chart 1 α s} {x : E × ψ.Dom}

theorem isBigO_main_inr
    (hψ : ψ ∈ (main k α s).charts) (hx : x ∈ ψ.set)
    (hfk : ∀ᶠ y in 𝓝[s] (ψ x), ContDiffPointwiseHolderAt k α f y)
    (hf₀ : f =ᶠ[𝓝[s] (ψ x)] 0) :
    (fun y ↦ f (ψ (x.1, y))) =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ)) := by
  set e : G ≃L[ℝ] ULift.{v} G := .symm ⟨ULift.moduleEquiv, by fun_prop, by fun_prop⟩
  set g : E × F → ULift.{v} G := e ∘ f
  have hgk : ∀ᶠ y in 𝓝[s] (ψ x), ContDiffPointwiseHolderAt k α g y :=
    hfk.mono fun _ ↦ e.contDiffPointwiseHolderAt_left_comp.mpr
  have hg₀ : g =ᶠ[𝓝[s] (ψ x)] 0 := hf₀.fun_comp e
  refine .trans ?_ (isBigO_main_aux hψ hx hgk hg₀)
  apply e.isBigO_comp_rev

theorem isBigO_main_sub_of_fderiv_zero_right
    (hψ : ψ ∈ (main k α s).charts) (hx : x ∈ ψ.set)
    (hfk : ∀ᶠ y in 𝓝[s] (ψ x), ContDiffPointwiseHolderAt (k + 1) α f y)
    (hf₀ : (fderiv ℝ f · ∘L .inr ℝ E F) =ᶠ[𝓝[s] (ψ x)] 0) :
    (fun y ↦ f (ψ (x.1, y)) - f (ψ x)) =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + 1 + α : ℝ)) := by
  rw [add_right_comm]
  apply sub_isBigO_norm_rpow_add_one_of_fderiv (f := fun y ↦ f (ψ (x.1, y)))
  · exact add_nonneg k.cast_nonneg α.2.1
  · exact ψ.eventually_differentiableAt_comp hx hfk (by simp)
  · have hcontDiff := (hfk.self_of_nhdsWithin (ψ.mapsTo hx)).contDiffAt
    refine .trans ?_ (isBigO_main_inr hψ hx (hfk.mono fun y hy ↦ ?_) hf₀)
    apply ψ.step_aux hx hcontDiff (by simp)
    exact (hy.fderiv k.lt_add_one).continuousLinearMap_comp (.precomp _ (.inr ℝ E F))

theorem isLittleO_main_sub_of_fderiv_zero_right
    (hψ : ψ ∈ (main k α s).charts) (hx : x ∈ ψ.set)
    (hfk : ∀ᶠ y in 𝓝[s] (ψ x), ContDiffPointwiseHolderAt (k + 1) α f y)
    (hf₀ : (fderiv ℝ f · ∘L .inr ℝ E F) =ᶠ[𝓝[s] (ψ x)] 0)
    (hdensity : Tendsto (fun r ↦
      μH[dim ψ.Dom] ({y | (x.1, y) ∈ closure ψ.set} ∩ closedBall x.2 r) /
        μH[↑(dim ψ.Dom)] (closedBall x.2 r))
      (𝓝[>] 0) (𝓝 1)) :
    (fun y ↦ f (ψ (x.1, y)) - f (ψ x)) =o[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + 1 + α : ℝ)) := by
  rw [add_right_comm]
  have htendsto : Tendsto (fun y ↦ ψ (x.1, y)) (𝓝 x.2) (𝓝 (ψ x)) :=
    ψ.continuousAt hx |>.comp (continuousAt_const.prodMk continuousAt_id) |>.tendsto
  have hcontDiff := (hfk.self_of_nhdsWithin (ψ.mapsTo hx)).contDiffAt
  apply sub_isLittleO_norm_rpow_add_one_of_fderiv_of_density_point
    (f := fun y ↦ f (ψ (x.1, y))) (μ := μH[dim ψ.Dom]) (s := {y | (x.1, y) ∈ closure ψ.set})
  · exact add_nonneg k.cast_nonneg α.2.1
  · exact ψ.eventually_differentiableAt_comp hx hfk (by simp)
  · refine .trans ?_ (isBigO_main_inr hψ hx (hfk.mono fun y hy ↦ ?_) hf₀)
    apply ψ.step_aux hx hcontDiff (by simp)
    exact (hy.fderiv k.lt_add_one).continuousLinearMap_comp (.precomp _ (.inr ℝ E F))
  · replace hf₀ : ∀ᶠ y in 𝓝 x.2, (x.1, y) ∈ closure ψ.set →
        fderiv ℝ f (ψ (x.1, y)) ∘L .inr ℝ E F = 0 := by
      have H₁ : ∀ᶠ y in 𝓝 x.2, ContinuousAt (fderiv ℝ f · ∘L .inr ℝ E F) (ψ (x.1, y)) := by
        refine htendsto.eventually ?_
        refine hcontDiff.eventually (by simp) |>.mono fun y hy ↦ ?_
        simp only [← ContinuousLinearMap.precomp_apply]
        exact .comp (by fun_prop) (hy.continuousAt_fderiv (by simp))
      have H₂ := htendsto.eventually
        (eventually_eventually_nhds.mpr <| eventually_nhdsWithin_iff.mp hf₀)
      have H₃ : ∀ᶠ y in 𝓝 x.2, ContinuousAt ψ (x.1, y) := by
        refine (show ContinuousAt (x.1, ·) x.2 by fun_prop).eventually ?_
        exact ψ.contDiffAt hx |>.eventually (by simp) |>.mono fun y hy ↦ hy.continuousAt
      filter_upwards [H₁, H₂, H₃]
      intro y hycont hy hψcont hyclos
      rw [mem_closure_iff_nhdsWithin_neBot] at hyclos
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[ψ.set] (x.1, y))
        (f := (fun y ↦ fderiv ℝ f (ψ y) ∘L .inr ℝ E F)) ?_ tendsto_const_nhds ?_
      · exact hycont.comp_continuousWithinAt hψcont.continuousWithinAt
      · rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [hψcont.eventually hy] with z hz hψz using hz (ψ.mapsTo hψz)
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [ψ.fderiv₂_comp_eventuallyEq hx hcontDiff (by simp), hf₀] with y hy_eq hy hy_mem
    rw [hy_eq, hy hy_mem]
    simp
  · exact hdensity

end Moreira2001.Atlas

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Coverings of null sets for doubling measures

A null set of a uniformly locally doubling measure has closed-ball coverings of arbitrarily small
total measure.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/UnifDoublingCover.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; granular imports.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open MeasureTheory Measure Metric Set

theorem IsUnifLocDoublingMeasure.exists_closedBall_covering_tsum_measure_le_of_measure_zero
     {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
     [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
     [IsUnifLocDoublingMeasure μ]
     {ε : ENNReal} (hε : ε ≠ 0) (f : X → Set ℝ) (s : Set X) (hμs : μ s = 0)
     (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Set.Ioo 0 δ).Nonempty) :
     ∃ (t : Set X) (r : X → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ f x) ∧
        s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧ ∑' x : ↑t, μ (closedBall (↑x) (r ↑x)) ≤ ε := by
  have := s.exists_isOpen_lt_of_lt (ε / scalingConstantOf μ 4) <| by
    rw [hμs]
    exact ENNReal.div_pos hε ENNReal.coe_ne_top
  rcases this with ⟨U, hUs, hUo, hμU⟩
  have : ∀ x ∈ s, ∃ r > 0, r ≤ scalingScaleOf μ 4 ∧ 4 * r ∈ f x ∧ closedBall x r ⊆ U := by
    intro x hx
    rcases nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds (hUs hx)) with ⟨δ, hδ₀, hδU⟩
    have := scalingScaleOf_pos μ 4
    rcases hf x hx (min δ (4 * scalingScaleOf μ 4)) (by positivity) with ⟨r, hfr, hr₀, hr⟩
    rw [lt_min_iff] at hr
    refine ⟨r / 4, by positivity, ?_, ?_, ?_⟩
    · grw [hr.2]
      field_simp
      rfl
    · field_simp; assumption
    · grw [← hδU]
      gcongr
      linarith
  choose! r hr₀ hr₁ hrf hrU using this
  rcases Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall s id r _ hr₁ 4
    (by norm_num1) with ⟨t, hts, ht_disj, ht_covers⟩
  have htc : t.Countable := by
    refine ht_disj.countable_of_nonempty_interior fun x hx ↦ ?_
    grw [← ball_subset_interior_closedBall, Metric.nonempty_ball]
    exact hr₀ x (hts hx)
  refine ⟨t, (4 * r ·), htc, hts, ?_, ?_, ?_⟩
  · exact fun x hx ↦ hrf x (hts hx)
  · intro x hx
    rcases ht_covers x hx with ⟨y, hyt, hxy⟩
    refine mem_biUnion hyt (hxy ?_)
    simpa using (hr₀ x hx).le
  · calc ∑' x : t, μ (closedBall x (4 * r x))
      _ ≤ ∑' x : t, scalingConstantOf μ 4 * μ (closedBall x (r x)) := by
        gcongr with x
        apply measure_mul_le_scalingConstantOf_mul
        · simp
        · exact hr₁ x (hts x.2)
      _ = scalingConstantOf μ 4 * μ (⋃ x ∈ t, closedBall x (r x)) := by
        rw [measure_biUnion htc, ENNReal.tsum_mul_left]
        · exact ht_disj
        · exact fun _ _ ↦ measurableSet_closedBall
      _ ≤ scalingConstantOf μ 4 * μ U := by
        gcongr
        grw [← hts] at hrU
        simpa
      _ ≤ ε := by
        grw [hμU, ENNReal.mul_div_cancel]
        · simp [(one_pos.trans_le (one_le_scalingConstantOf _ _)).ne']
        · simp

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Outer measures of images under maps with small local distortion

Upper bounds on outer and Hausdorff measures of images of sets on which a map locally expands
measures by a bounded factor.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/OuterMeasureDeriv.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; granular imports; Mathlib
provides the doubling instances for products.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

namespace MeasureTheory.Measure

open scoped ENNReal NNReal Topology
open Metric Set Filter Fin MeasureTheory TopologicalSpace Besicovitch.TauPackage

attribute [norm_cast] ENNReal.ofReal_coe_nnreal

theorem ediam_closedBall_le_two_mul_ofReal {X : Type*} [PseudoMetricSpace X]
    (x : X) (r : ℝ) : ediam (Metric.closedBall x r) ≤ 2 * ENNReal.ofReal r := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [Metric.closedBall_eq_empty.2 hr]
  lift r to ℝ≥0 using hr
  grw [← Metric.closedEBall_coe, ediam_closedEBall_le, ENNReal.ofReal_coe_nnreal]

universe u

variable {α : Type*} [MetricSpace α] {β : Type u} [MeasurableSpace α]

/-- A measure for which every set has countable closed-ball coverings, with radii in prescribed
sets accumulating at zero, of total measure at most that of the set plus any `ε > 0`. -/
class ClosedBallCoveringMeasure {α : Type*} [MetricSpace α] [MeasurableSpace α]
    (μ : Measure α) : Prop where
  /-- The covering property. -/
  exists_closedBall_covering_tsum_measure_le {ε : ℝ≥0∞} (hε : ε ≠ 0) (f : α → Set ℝ) (s : Set α)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) :
    ∃ (t : Set α) (r : α → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ f x) ∧
      (s ⊆ ⋃ x ∈ t, closedBall x (r x)) ∧ (∑' x : t, μ (closedBall x (r x))) ≤ μ s + ε

theorem exists_closedBall_covering_tsum_measure_le (μ : Measure α) [ClosedBallCoveringMeasure μ]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (f : α → Set ℝ) (s : Set α)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) :
    ∃ (t : Set α) (r : α → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ f x) ∧
      (s ⊆ ⋃ x ∈ t, closedBall x (r x)) ∧ (∑' x : t, μ (closedBall x (r x))) ≤ μ s + ε :=
  ClosedBallCoveringMeasure.exists_closedBall_covering_tsum_measure_le hε f s hf

instance instClosedBallCoveringMeasureOfBesicovitch [SecondCountableTopology α]
    [OpensMeasurableSpace α] [HasBesicovitchCovering α]
    (μ : Measure α) [SFinite μ] [μ.OuterRegular] : ClosedBallCoveringMeasure μ :=
  ⟨Besicovitch.exists_closedBall_covering_tsum_measure_le μ⟩

open _root_.IsUnifLocDoublingMeasure in
instance instClosedBallCoveringMeasureOfIsUnifLocDoublingMeasure [BorelSpace α]
    [SecondCountableTopology α]
    (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ] :
    ClosedBallCoveringMeasure μ where
  exists_closedBall_covering_tsum_measure_le := by
    intro ε hε₀ f s hf
    -- TODO: we do all the same steps for the Besicovitch instance in Mathlib.
    -- Factor out common parts into a constructor.
    rcases s.exists_isOpen_le_add μ (ENNReal.half_pos hε₀).ne' with ⟨U, hUs, hUo, hμU⟩
    set t : Set (α × ℝ) :=
      {(c, r) : α × ℝ | c ∈ s ∧ r ∈ f c ∩ Ioo 0 (scalingScaleOf μ 3) ∧ closedBall c r ⊆ U}
    obtain ⟨u, hus, huc, hud, hμ⟩ : ∃ u ⊆ t, u.Countable ∧
        u.PairwiseDisjoint (fun a ↦ closedBall a.1 a.2) ∧
        μ (s \ ⋃ a ∈ u, closedBall a.1 a.2) = 0 := by
      apply Vitali.exists_disjoint_covering_ae μ s t (scalingConstantOf μ 3) Prod.snd Prod.fst
      · exact fun _ _ ↦ Subset.rfl
      · exact fun x hx ↦ measure_mul_le_scalingConstantOf_mul _ (by simp) hx.2.1.2.2.le
      · intro x hx
        grw [← ball_subset_interior_closedBall, nonempty_ball]
        exact hx.2.1.2.1
      · exact fun _ _ ↦ isClosed_closedBall
      · intro x hx ε hε
        rcases Metric.nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds (hUs hx)) with ⟨δ, hδ₀, hδU⟩
        rcases hf x hx (ε ⊓ δ ⊓ scalingScaleOf μ 3)
          (lt_min (lt_min hε hδ₀) (scalingScaleOf_pos _ _)) with ⟨r, hrf, hr₀, hrε⟩
        rw [lt_min_iff, lt_min_iff] at hrε
        refine ⟨(x, r), ⟨hx, ⟨hrf, hr₀, hrε.2⟩, ?_⟩, hrε.1.1.le, rfl⟩
        grw [hrε.1.2, hδU]
    rcases exists_closedBall_covering_tsum_measure_le_of_measure_zero μ (ENNReal.half_pos hε₀).ne'
      f _ hμ (fun x hx δ hδ ↦ hf x hx.1 δ hδ) with ⟨v, r', hvc, hv_sub, hrf, hs_sub, hv_tsum⟩
    set goodR : α → ℝ := Function.extend (fun x : u ↦ x.1.1) (fun cr ↦ cr.1.2) r'
    have hinj : u.InjOn Prod.fst := by
      rintro ⟨x, δ₁⟩ h₁ ⟨x₂, δ₂⟩ h₂ (rfl : x = x₂)
      apply (hud.eq_or_disjoint h₁ h₂).resolve_right ?_
      rw [Set.not_disjoint_iff]
      use x
      simp [(hus h₁).2.1.2.1.le, (hus h₂).2.1.2.1.le]
    have hgoodR_fst_u : ∀ x ∈ u, goodR x.1 = x.2 := by
      intro x hx
      lift x to u using hx
      simp only [goodR]
      apply hinj.injective.extend_apply
    have hgoodR_not_u : ∀ x ∉ Prod.fst '' u, goodR x = r' x := by
      intro x hx
      apply Function.extend_apply'
      simpa using hx
    refine ⟨Prod.fst '' u ∪ v, goodR, ?_, ?_, ?_, ?_, ?_⟩
    · exact huc.image _ |>.union hvc
    · rintro x (⟨y, hy, rfl⟩ | hx)
      · exact (hus hy).1
      · exact (hv_sub hx).1
    · intro x hx
      rcases em (x ∈ Prod.fst '' u) with ⟨y, hy, rfl⟩ | hx'
      · rw [hgoodR_fst_u y hy]
        exact (hus hy).2.1.1
      · rw [hgoodR_not_u x hx']
        exact hrf _ (hx.resolve_left hx')
    · intro x hxs
      simp only [mem_iUnion, exists_prop, mem_union, mem_image]
      by_cases hx : x ∈ ⋃ a ∈ u, closedBall a.1 a.2
      · rw [mem_iUnion₂] at hx
        rcases hx with ⟨y, hyu, hy⟩
        refine ⟨y.1, .inl ⟨y, hyu, rfl⟩, ?_⟩
        rwa [hgoodR_fst_u y hyu]
      · have := hs_sub ⟨hxs, hx⟩
        rcases mem_iUnion₂.mp this with ⟨c, hc, hcx⟩
        refine ⟨c, .inr hc, ?_⟩
        rwa [hgoodR_not_u]
        rintro ⟨y, hy, rfl⟩
        refine (hv_sub hc).2 <| mem_iUnion₂_of_mem hy ?_
        simp [(hus hy).2.1.2.1.le]
    · rw [tsum_congr_set_coe (fun x ↦ μ (closedBall x (goodR x))) Set.union_sdiff_self.symm]
      grw [ENNReal.tsum_union_le (fun x ↦ μ (closedBall x (goodR x)))]
      rw [tsum_image (fun x ↦ μ (closedBall x (goodR x))) hinj]
      simp only [hgoodR_fst_u _ (Subtype.prop _),
        fun x : ↑(v \ Prod.fst '' u) ↦ hgoodR_not_u x x.2.2]
      grw [← measure_biUnion huc hud (fun _ _ ↦ measurableSet_closedBall),
        ENNReal.tsum_mono_subtype (fun x ↦ μ (closedBall x (r' x))) sdiff_subset, ← ε.add_halves,
        ← add_assoc, hv_tsum, ← hμU]
      gcongr
      refine iUnion₂_subset fun x hx ↦ ?_
      exact (hus hx).2.2

lemma outerMeasure_le_mul' {μ : Measure α} [ClosedBallCoveringMeasure μ]
    {ν : OuterMeasure α} {C : ℝ≥0∞} {s : Set α} (hsC : μ s ≠ 0 ∨ C ≠ ∞) (hCs : C ≠ 0 ∨ μ s ≠ ∞)
    (h : ∀ x ∈ s, ∃ᶠ εr : ℝ≥0∞ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      ν (s ∩ closedBall x εr.2) ≤ (C + εr.1) * μ (closedBall x εr.2)) :
    ν s ≤ C * μ s := by
  -- Thus it suffices to prove `ν s ≤ C' * (μ s + ε)` for all `C' > C` and `ε > 0`
  suffices ∀ ε > 0, ν s ≤ (C + ε) * (μ s + ε) by
    have H : Tendsto (fun ε ↦ (C + ε) * (μ s + ε)) (𝓝 0) (𝓝 (C * μ s)) := by
      apply ENNReal.Tendsto.mul <;>
        first | assumption | simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
    exact ge_of_tendsto_of_frequently H <| (frequently_gt_nhds _).mono this
  -- Now we use `exists_closedBall_covering_tsum_measure_le`,
  -- to obtain a covering by countably many balls such that
  -- `ν (s ∩ closedBall x (r x)) ≤ (C + ε) * μ (closedBall x (r x))` for each ball
  -- and `∑' x : t, μ (closedBall x.1 (r x)) ≤ μ s + ε`
  intro ε hε
  obtain ⟨t, r, htc, -, hνμ, hsr, hμ⟩ : ∃ (t : Set α) (r : α → ℝ), Set.Countable t ∧ t ⊆ s ∧
      (∀ x ∈ t, ν (s ∩ closedBall x (r x)) ≤ (C + ε) * μ (closedBall x (r x))) ∧
      s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧ ∑' x : t, μ (closedBall x.1 (r x)) ≤ μ s + ε := by
    refine exists_closedBall_covering_tsum_measure_le μ hε.ne'
      (fun x ↦ {r | ν (s ∩ closedBall x r) ≤ (C + ε) * μ (closedBall x r)}) s ?_
    intro x hx δ hδ
    simp only [((nhdsGT_basis_of_exists_gt ⟨(1 : ℝ≥0∞), one_pos⟩).prod
      (nhdsGT_basis (0 : ℝ))).frequently_iff] at h
    rcases h x hx (ε, δ) ⟨hε, hδ⟩ with ⟨⟨ε', r⟩, ⟨⟨-, hε'⟩, hr⟩, hle⟩
    refine ⟨r, ?_, hr⟩
    simp_all only [mem_ofPred_eq]
    refine hle.trans ?_
    gcongr
  have := htc.to_subtype
  calc
    ν s ≤ ν (⋃ x : t, s ∩ closedBall x (r x)) := by
      rw [← inter_iUnion]
      gcongr
      simpa
    _ ≤ ∑' x : t, ν (s ∩ closedBall x (r x)) := measure_iUnion_le _
    _ ≤ ∑' x : t, (C + ε) * μ (closedBall x (r x)) := by gcongr with i; exact hνμ i i.2
    _ ≤ (C + ε) * (μ s + ε) := by rw [ENNReal.tsum_mul_left]; gcongr

lemma outerMeasure_le_mul {μ : Measure α} [SigmaFinite μ] [ClosedBallCoveringMeasure μ]
    {ν : OuterMeasure α} {C : ℝ≥0∞} {s : Set α} (hsC : μ s ≠ 0 ∨ C ≠ ∞)
    (h : ∀ x ∈ s, ∃ᶠ εr : ℝ≥0∞ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      ν (s ∩ closedBall x εr.2) ≤ (C + εr.1) * μ (closedBall x εr.2)) :
    ν s ≤ C * μ s := by
  rcases eq_or_ne C 0 with rfl | hC
  · calc
    ν s = ν (⋃ n, s ∩ spanningSets μ n) := by simp [← inter_iUnion]
    _ ≤ ∑' n, ν (s ∩ spanningSets μ n) := measure_iUnion_le _
    _ ≤ ∑' n, 0 * μ (s ∩ spanningSets μ n) := by
      gcongr with n
      refine outerMeasure_le_mul' (by simp) (.inr ?_) fun x hx ↦ (h x hx.1).mono ?_
      · exact (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ..) |>.ne
      · exact fun _ ↦ le_trans <| by gcongr; apply inter_subset_left
    _ = 0 * μ s := by simp
  · exact outerMeasure_le_mul' hsC (.inl hC) h

/-- Suppose that `ν (s ∩ closedBall x r) = O(μ (closedBall x r))` at all points of a set `s`
and `ν (s ∩ closedBall x r) = o(μ (closedBall x r))` at a.e. points of the set.
Then `ν s = 0`.

The actual statement can't use `Asymptotics.IsBigO` and `Asymptotics.IsLittleO`,
because the LHS and the RHS are in `ℝ≥0∞`, not `ℝ`.

Note that we do not assume measurability of `s` or `C`. -/
lemma outerMeasure_null_of_forall_le_mul_ae_null {μ : Measure α} [SigmaFinite μ]
    [ClosedBallCoveringMeasure μ]
    {ν : OuterMeasure α} {C : α → ℝ≥0} {s : Set α} (hC : ∀ᵐ x ∂μ, x ∈ s → C x = 0)
    (h : ∀ x ∈ s, ∃ᶠ εr : ℝ≥0∞ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      ν (s ∩ closedBall x εr.2) ≤ (C x + εr.1) * μ (closedBall x εr.2)) :
    ν s = 0 := by
  grw [← nonpos_iff_eq_zero, measure_le_inter_add_sdiff (t := {x | C x = 0})]
  apply add_nonpos
  · calc
      ν (s ∩ {x | C x = 0}) ≤ 0 * μ (s ∩ {x | C x = 0}) := by
        refine outerMeasure_le_mul (by simp) fun x hx ↦ ?_
        grw [inter_subset_left (s := s) (t := {x | C x = 0})]
        simpa [hx.2.out] using h x hx.1
      _ = 0 := zero_mul _
  · set t := s \ {x | C x = 0}
    have hμt : μ t = 0 := by
      rw [ae_iff] at hC
      refine measure_mono_null (fun x hx ↦ ?_) hC
      exact fun h ↦ hx.2 (h hx.1)
    calc
      ν t = ν (⋃ n : ℕ, {x ∈ t | C x ≤ n}) := by
        congr with x
        simp [exists_nat_ge]
      _ ≤ ∑' n : ℕ, ν {x ∈ t | C x ≤ n} := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, n * μ {x ∈ t | C x ≤ n} := by
        gcongr with n
        apply outerMeasure_le_mul
        · simp
        · intro x hx
          simp only [t]
          grw [sep_subset, sdiff_subset, ← (mod_cast hx.2 : (C x : ℝ≥0∞) ≤ n)]
          exact h x hx.1.1
      _ ≤ ∑' n : ℕ, n * μ t := by gcongr; apply Set.sep_subset
      _ ≤ 0 := by simp [hμt]

lemma outerMeasure_null_of_null_of_forall_exists_le_mul {μ : Measure α} [SigmaFinite μ]
    [ClosedBallCoveringMeasure μ] {ν : OuterMeasure α} {s : Set α} (hs : μ s = 0)
    (h : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ᶠ r : ℝ in 𝓝[>] 0, ν (s ∩ closedBall x r) ≤ C * μ (closedBall x r)) :
    ν s = 0 := by
  -- TODO: move 2nd part of the proof here instead of calling the result
  choose! C hC using h
  apply outerMeasure_null_of_forall_le_mul_ae_null (μ := μ) (C := C)
  · exact measure_mono_null (by simp +contextual [subset_def]) hs
  · intro x hx
    refine .filter_mono ?_ curry_le_prod
    rw [frequently_curry_iff]
    refine .of_forall fun ε ↦ (hC x hx).mono fun r hr ↦ ?_
    grw [hr, ← le_self_add]

/-- Let `f : α → β` be a map from a space with Besicovitch property to any space.
Let `μ` be a σ-finite outer regular measure on `α`, let `ν` be an outer measure on `β`,
let `s` be a set in the domain, let `C` be a constant such that `μ s ≠ 0` or `C ≠ ∞`.
Suppose that for each `x ∈ s` and a positive `ε`,
for a set of positive `r` that accumulates to zero,
we have `ν (f '' (s ∩ Metric.closedBall x r)) ≤ (C + ε) * μ (Metric.closedBall x r)`.
Then `ν (f '' s) ≤ C * μ s`.

Briefly speaking, this means that `ν (f '' s) ≤ C * μ s`
provided that a similar estimate holds for sufficiently small ball around each point `x ∈ s`.

See also `Besicovitch.measure_image_le_mul`.
-/
lemma outerMeasure_image_le_mul {f : α → β} {μ : Measure α} [SigmaFinite μ]
    [ClosedBallCoveringMeasure μ]
    {ν : OuterMeasure β} {C : ℝ≥0∞} {s : Set α} (hsC : μ s ≠ 0 ∨ C ≠ ∞)
    (h : ∀ x ∈ s, ∃ᶠ εr : ℝ≥0∞ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      ν (f '' (s ∩ closedBall x εr.2)) ≤ (C + εr.1) * μ (closedBall x εr.2)) :
    ν (f '' s) ≤ C * μ s := by
  simp only [← OuterMeasure.comap_apply] at *
  exact outerMeasure_le_mul hsC h

/-- Let `f : α → β` be a map from a space with Besicovitch property to any space.
Let `μ` be a σ-finite outer regular measure on `α`, let `ν` be a measure on `β`,
let `s` be a set in the domain, let `C` be a constant such that `μ s ≠ 0` or `C ≠ ∞`.
Suppose that for each `x ∈ s` and a positive `ε`,
for a set of positive `r` that accumulates to zero,
we have `ν (f '' (s ∩ Metric.closedBall x r)) ≤ (C + ε) * μ (Metric.closedBall x r)`.
Then `ν (f '' s) ≤ C * μ s`.

Briefly speaking, this means that `ν (f '' s) ≤ C * μ s`
provided that a similar estimate holds for sufficiently small ball around each point `x ∈ s`.

See also `Besicovitch.outerMeasure_image_le_mul`.
-/
lemma measure_image_le_mul {_ : MeasurableSpace β} {f : α → β} {μ : Measure α} [SigmaFinite μ]
    [ClosedBallCoveringMeasure μ] {ν : Measure β} {C : ℝ≥0∞} {s : Set α} (hsC : μ s ≠ 0 ∨ C ≠ ∞)
    (h : ∀ x ∈ s, ∃ᶠ εr : ℝ≥0∞ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      ν (f '' (s ∩ closedBall x εr.2)) ≤ (C + εr.1) * μ (closedBall x εr.2)) :
    ν (f '' s) ≤ C * μ s :=
  outerMeasure_image_le_mul hsC h

-- TODO: some of the nonnegativity/positivity assumptions can be omitted,
-- because in the other case, the goal is trivial.
lemma hasudorffMeasure_image_le_mul' {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : α → X} {μ : Measure α} [ClosedBallCoveringMeasure μ] {C : ℝ≥0∞}
    {s : Set α} (hsC : μ s ≠ 0 ∨ C ≠ ∞) {dimDom holderExp dimImg : ℝ} {μBall : ℝ≥0∞}
    (holderExp_pos : 0 < holderExp)
    (hμ_dim : ∀ x (r : ℝ≥0), μ (closedBall x r) = r ^ dimDom * μBall)
    (hμball₀ : μBall ≠ 0) (hμball : μBall ≠ ∞)
    (hdim : dimDom ≤ holderExp * dimImg)
    (hdimDom : 0 < dimDom)
    (h : ∀ x ∈ s, ∀ ε > 0,
      ∀ᶠ y in 𝓝[s] x, edist (f y) (f x) ≤ (C + ε) * edist y x ^ holderExp) :
    μH[dimImg] (f '' s) ≤ ((2 * C) ^ dimImg / μBall) * μ s := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  have hdimImg_pos : 0 < dimImg := by
    grw [← mul_pos_iff_of_pos_left holderExp_pos, ← hdim]
    exact hdimDom
  suffices ∀ d, 0 < d →
      OuterMeasure.mkMetric'.pre
        (fun s ↦ ediam s ^ dimImg) d (f '' s) ≤ ((2 * C) ^ dimImg / μBall) * μ s by
    simpa only [hausdorffMeasure, ← toOuterMeasure_apply, mkMetric_toOuterMeasure,
      OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply, iSup_le_iff]
  intro d hd
  cases C with
  | top =>
    convert le_top
    simp [ENNReal.top_rpow_of_pos, hdimImg_pos, ENNReal.mul_eq_top, hμball, ENNReal.div_eq_top,
      hsC.neg_resolve_right rfl]
    infer_instance
  | coe C =>
    clear hsC
    have : SigmaFinite μ := by
      refine ⟨⟨⟨(closedBall hsne.choose ·), fun _ ↦ mem_univ _, fun i ↦ ?_,
        iUnion_closedBall_nat _⟩⟩⟩
      simp only [hμ_dim, ← NNReal.coe_natCast]
      refine ENNReal.mul_lt_top ((ENNReal.rpow_lt_top_iff_of_pos ?_).mpr ?_) hμball.lt_top
      · assumption
      · simp
    apply outerMeasure_image_le_mul
    · simp [ENNReal.div_eq_top, hdimImg_pos, hdimImg_pos.not_gt, hμball₀, hμball,
        ENNReal.mul_eq_top]
    intro x hx
    specialize h x hx
    refine .filter_mono ?_ curry_le_prod
    rw [frequently_curry_iff]
    refine Eventually.frequently <| eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
    obtain ⟨ε', hε'₀, hε'⟩ : ∃ ε' > (0 : ℝ≥0),
        (2 * (C + ε') : ℝ≥0∞) ^ dimImg ≤ (((2 * C) ^ dimImg / μBall) + ε) * μBall := by
      apply Eventually.exists_gt
      refine (ContinuousAt.tendsto ?_).eventually_le_const ?_
      · refine ENNReal.continuous_rpow_const.continuousAt.comp ?_
        refine ENNReal.continuousAt_const_mul (by simp) |>.comp ?_
        fun_prop
      · rw [← ENNReal.div_lt_iff]
        · simp
          apply ENNReal.lt_add_right
          · finiteness
          · positivity
        · exact .inl hμball₀
        · exact .inl hμball
    rw [(nhdsGT_basis _).frequently_iff]
    intro r' hr₀'
    obtain ⟨δ, hδ₀, hδ₁, hδr, hδCε, hδ⟩ : ∃ δ > (0 : ℝ≥0), δ ≤ 1 ∧ δ < r' ∧
        (∀ y ∈ s ∩ closedBall x δ, dist (f y) (f x) ≤ (C + ε') * dist y x ^ holderExp) ∧
        2 * (C + ε') * δ ^ holderExp ≤ d := by
      apply Eventually.exists_gt
      apply_rules [Eventually.and]
      · exact eventually_le_nhds one_pos
      · exact (ContinuousAt.tendsto <| by fun_prop).eventually_lt_const (by simpa)
      · specialize h ε' (mod_cast hε'₀)
        rw [Metric.nhdsWithin_basis_ball.eventually_iff] at h
        rcases h with ⟨δ, hδ₀, hδ⟩
        lift δ to ℝ≥0 using hδ₀.le
        filter_upwards [eventually_lt_nhds (b := δ) (mod_cast hδ₀)] with δ' hδ' y hy
        specialize hδ ⟨closedBall_subset_ball (mod_cast hδ') hy.2, hy.1⟩
        simp (disch := positivity)
          only [dist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg] at hδ ⊢
        exact mod_cast hδ
      · refine (ContinuousAt.tendsto ?_).eventually_le_const ?_
        · refine ENNReal.continuousAt_const_mul (by left; finiteness) |>.comp ?_
          fun_prop
        · simp (disch := positivity) [ENNReal.zero_rpow_of_pos, hd]
    refine ⟨δ, ⟨hδ₀, hδr⟩, ?_⟩
    have hmaps : MapsTo f (s ∩ closedBall x δ) (closedBall (f x) ((C + ε') * δ ^ holderExp)) := by
      intro y hy
      grw [mem_closedBall, hδCε y hy, mem_closedBall.mp hy.2]
    have hdiam : ediam (f '' (s ∩ closedBall x δ)) ≤ 2 * (C + ε') * δ ^ holderExp := by
      grw [hmaps.image_subset, ediam_closedBall_le_two_mul_ofReal,
        ← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
      norm_cast
      rw [← mul_assoc]
    grw [OuterMeasure.mkMetric'.pre_le, hdiam, hμ_dim, ENNReal.mul_rpow_of_nonneg,
      ← ENNReal.rpow_mul, ← mul_assoc, mul_right_comm]
    gcongr 1
    · apply ENNReal.rpow_le_rpow_of_exponent_ge
      · exact mod_cast hδ₁
      · exact hdim
    · positivity
    · grw [hdiam, hδ]

lemma hasudorffMeasure_image_le_mul {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [OpensMeasurableSpace α] [T1Space α]
    {f : α → X} {μ : Measure α} [ClosedBallCoveringMeasure μ] {C : ℝ≥0∞}
    {s : Set α} (hsC : μ s ≠ 0 ∨ C ≠ ∞) {dimDom holderExp dimImg : ℝ} {μBall : ℝ≥0∞}
    (holderExp_pos : 0 < holderExp)
    (hμ_dim : ∀ x (r : ℝ≥0), μ (closedBall x r) = r ^ dimDom * μBall)
    (hμball₀ : μBall ≠ 0) (hμball : μBall ≠ ∞)
    (hdim : dimDom ≤ holderExp * dimImg)
    (hdimDom : 0 ≤ dimDom)
    (h : ∀ x ∈ s, ∀ ε > 0,
      ∀ᶠ y in 𝓝[s] x, edist (f y) (f x) ≤ (C + ε) * edist y x ^ holderExp) :
    μH[dimImg] (f '' s) ≤ ((2 * C) ^ dimImg / μBall) * μ s := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  rcases hdimDom.eq_or_lt with rfl | hdimDom
  · rw [mul_nonneg_iff_of_pos_left holderExp_pos] at hdim
    rcases hsne.exists_eq_singleton_or_nontrivial with ⟨a, rfl⟩ | ⟨a, ha, b, hb, hne⟩
    · rw [image_singleton, ← closedBall_zero (x := a), ← NNReal.coe_zero, hμ_dim]
      rcases hdim.eq_or_lt with rfl | hdimImg_pos
      · simp [ENNReal.inv_mul_cancel, *]
      · have := MeasureTheory.Measure.nullSingletonClass_hausdorff X hdimImg_pos
        simp
    · have := calc
        μBall + μBall = μ {a} + μ {b} := by
          simp only [← closedBall_zero, ← NNReal.coe_zero, hμ_dim]
          simp
        _ = μ {a, b} := by
          rw [← singleton_union, measure_union]
          · simpa
          · exact measurableSet_singleton b
        _ ≤ μ (closedBall a (nndist a b)) := by
          gcongr
          simp [insert_subset_iff, dist_comm]
        _ = μBall := by rw [hμ_dim]; simp
      refine absurd ?_ this.not_gt
      exact ENNReal.lt_add_right hμball hμball₀
  · exact hasudorffMeasure_image_le_mul' hsC holderExp_pos hμ_dim hμball₀ hμball hdim hdimDom h

end MeasureTheory.Measure

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Measures on a snowflaked space

The snowflaking `Metric.Snowflaking X α hα₀ hα₁` of a metric space `X` is `X` with the metric
`dist x y ^ α`. This file puts on it the measurable structure of `X`, transports measures along
the identity (`MeasureTheory.Measure.snowflaking`), and shows that the `d`-dimensional Hausdorff
measure of `X` becomes the `d / α`-dimensional one, and that uniformly locally doubling measures
stay uniformly locally doubling.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/WithRPowDist.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1. The metric wrapper
`WithRPowDist` of the upstream file `ToMathlib/PR33114.lean` was upstreamed to Mathlib as
`Metric.Snowflaking`, so this file is written on top of it: `WithRPowDist.val`/`mk` are
`Metric.Snowflaking.ofSnowflaking`/`toSnowflaking`, and `Measure.withRPowDist` is renamed
`Measure.snowflaking`.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.

open scoped ENNReal NNReal Filter Uniformity Topology
open Function

noncomputable section

namespace Metric.Snowflaking

variable {X : Type*} {α : ℝ} {hα₀ : 0 < α} {hα₁ : α ≤ 1}

variable [MeasurableSpace X]

/-- The measurable structure on `Snowflaking X α _ _` is induced from `X`. -/
instance instMeasurableSpace : MeasurableSpace (Snowflaking X α hα₀ hα₁) :=
  .comap ofSnowflaking ‹_›

@[fun_prop]
theorem measurable_ofSnowflaking : Measurable (ofSnowflaking : Snowflaking X α hα₀ hα₁ → X) :=
  comap_measurable _

@[fun_prop]
theorem measurable_toSnowflaking : Measurable (toSnowflaking : X → Snowflaking X α hα₀ hα₁) := by
  rintro s ⟨t, ht, rfl⟩
  exact ht

/-- The measurable equivalence between `Snowflaking X α _ _` and `X`. -/
@[simps! -fullyApplied toEquiv apply symm_apply]
def measurableEquiv : Snowflaking X α hα₀ hα₁ ≃ᵐ X where
  toEquiv := ofSnowflaking
  measurable_toFun := measurable_ofSnowflaking
  measurable_invFun := measurable_toSnowflaking

theorem measurableEmbedding_toSnowflaking :
    MeasurableEmbedding (toSnowflaking : X → Snowflaking X α hα₀ hα₁) :=
  measurableEquiv.symm.measurableEmbedding

instance [TopologicalSpace X] [BorelSpace X] : BorelSpace (Snowflaking X α hα₀ hα₁) :=
  measurableEquiv.measurableEmbedding.borelSpace homeomorph.isInducing

end Metric.Snowflaking

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {α : ℝ} {hα₀ : 0 < α} {hα₁ : α ≤ 1} {μ : Measure X}

open Metric Metric.Snowflaking

variable (α hα₀ hα₁) in
/-- A measure on `X`, transported to its snowflaking `Snowflaking X α _ _`. -/
def snowflaking (μ : Measure X) : Measure (Snowflaking X α hα₀ hα₁) :=
  μ.map toSnowflaking

theorem snowflaking_apply (μ : Measure X) (s : Set (Snowflaking X α hα₀ hα₁)) :
    μ.snowflaking α hα₀ hα₁ s = μ (toSnowflaking ⁻¹' s) := by
  rw [snowflaking, measurableEmbedding_toSnowflaking.map_apply]

instance [IsFiniteMeasure μ] : IsFiniteMeasure (μ.snowflaking α hα₀ hα₁) := by
  unfold snowflaking
  infer_instance

instance [SigmaFinite μ] : SigmaFinite (μ.snowflaking α hα₀ hα₁) :=
  measurableEquiv.symm.measurableEmbedding.sigmaFinite_map

instance [SFinite μ] : SFinite (μ.snowflaking α hα₀ hα₁) := by
  unfold snowflaking
  infer_instance

section TopologicalSpace

variable [TopologicalSpace X]

instance [IsLocallyFiniteMeasure μ] : IsLocallyFiniteMeasure (μ.snowflaking α hα₀ hα₁) where
  finiteAtNhds := by
    intro x
    rcases μ.finiteAt_nhds x.ofSnowflaking with ⟨s, hsx, hμs⟩
    refine ⟨ofSnowflaking ⁻¹' s, continuous_ofSnowflaking.continuousAt.preimage_mem_nhds hsx, ?_⟩
    simpa [snowflaking_apply, Set.preimage_preimage] using hμs

instance [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasureOnCompacts (μ.snowflaking α hα₀ hα₁) where
  lt_top_of_isCompact := by
    intro K hK
    rw [snowflaking_apply, ← image_ofSnowflaking_eq_preimage]
    exact hK.image continuous_ofSnowflaking |>.measure_lt_top

instance [μ.OuterRegular] : (μ.snowflaking α hα₀ hα₁).OuterRegular := by
  refine ⟨fun A hA r hr ↦ ?_⟩
  rw [snowflaking_apply] at hr
  rcases Set.exists_isOpen_lt_of_lt _ r hr with ⟨U, hAU, hUo, hU⟩
  refine ⟨ofSnowflaking ⁻¹' U, ?_, hUo.preimage continuous_ofSnowflaking, ?_⟩
  · intro x hx
    exact hAU (show toSnowflaking x.ofSnowflaking ∈ A from hx)
  · simpa [snowflaking_apply, Set.preimage_preimage] using hU

instance [μ.InnerRegular] : (μ.snowflaking α hα₀ hα₁).InnerRegular := by
  constructor
  rw [snowflaking, ← measurableEquiv_symm_apply]
  exact InnerRegular.innerRegular.map' _ measurable_toSnowflaking
    fun K hK ↦ hK.image continuous_toSnowflaking

instance [μ.WeaklyRegular] : (μ.snowflaking α hα₀ hα₁).WeaklyRegular where
  innerRegular := by
    rw [snowflaking, ← measurableEquiv_symm_apply]
    apply WeaklyRegular.innerRegular.map'
    · exact fun U hU ↦ hU.preimage continuous_toSnowflaking
    · intro K hK
      rwa [measurableEquiv_symm_apply, ← homeomorph_symm_apply, Homeomorph.isClosed_image]

instance [μ.InnerRegularCompactLTTop] :
    (μ.snowflaking α hα₀ hα₁).InnerRegularCompactLTTop where
  innerRegular := by
    rw [snowflaking, ← measurableEquiv_symm_apply]
    apply InnerRegularCompactLTTop.innerRegular.map'
    · rintro U ⟨hUm, hμU⟩
      rw [MeasurableEquiv.map_apply] at hμU
      exact ⟨hUm.preimage <| MeasurableEquiv.measurable _, hμU⟩
    · exact fun K hK ↦ hK.image continuous_toSnowflaking

instance [μ.Regular] : (μ.snowflaking α hα₀ hα₁).Regular where
  innerRegular := by
    rw [snowflaking, ← measurableEquiv_symm_apply]
    apply Regular.innerRegular.map'
    · exact fun U hU ↦ hU.preimage continuous_toSnowflaking
    · exact fun K hK ↦ hK.image continuous_toSnowflaking

end TopologicalSpace

/-- Snowflaking with exponent `α` turns the `d`-dimensional Hausdorff measure into the
`d / α`-dimensional one. -/
@[simp]
theorem snowflaking_hausdorffMeasure [EMetricSpace X] [BorelSpace X] (d : ℝ) :
    (μH[d] : Measure X).snowflaking α hα₀ hα₁ = μH[d / α] := by
  ext s hs
  simp only [snowflaking_apply, hausdorffMeasure_apply,
    ← (Surjective.piMap fun _ : ℕ ↦
      (toSnowflaking (X := X) (α := α) (hα₀ := hα₀) (hα₁ := hα₁)).injective.preimage_surjective
      ).iInf_comp,
    Pi.map_apply, ← Set.preimage_iUnion, toSnowflaking.surjective.preimage_subset_preimage_iff,
    ediam_preimage_toSnowflaking, toSnowflaking.surjective.nonempty_preimage,
    ENNReal.rpow_inv_le_iff hα₀]
  apply (ENNReal.rpow_left_surjective hα₀.ne').iSup_congr
  intro r
  simp [← ENNReal.rpow_mul, div_eq_inv_mul, pos_iff_ne_zero, hα₀, hα₀.le]

instance [PseudoMetricSpace X] [IsUnifLocDoublingMeasure μ] :
    IsUnifLocDoublingMeasure (μ.snowflaking α hα₀ hα₁) where
  exists_measure_closedBall_le_mul'' := by
    use IsUnifLocDoublingMeasure.scalingConstantOf μ (2 ^ α⁻¹)
    rcases (nhdsGT_basis _).eventually_iff.mp
      (IsUnifLocDoublingMeasure.eventually_measure_le_scaling_constant_mul μ (2 ^ α⁻¹))
      with ⟨r, hr₀, hr⟩
    filter_upwards [Ioo_mem_nhdsGT (show 0 < r ^ α by positivity)]
    rintro a ⟨ha₀, ha⟩ x
    simpa (disch := positivity) [snowflaking_apply, Real.mul_rpow, Real.rpow_pos_of_pos,
      Real.rpow_inv_lt_iff_of_pos, *] using fun h ↦ @hr (a ^ α⁻¹) h x.ofSnowflaking

end MeasureTheory.Measure

end

section

/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/

/-!
# Moreira's version of the Morse–Sard theorem

If `f` is `C^{k+(α)}` at every point of `s` and its derivative has rank at most `p < dim E` on `s`,
then the `(p + (dim E - p) / (k + α))`-dimensional Hausdorff measure of `f '' s` is zero.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/MainTheorem.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; `ContDiffMoreiraHolderAt` is
Mathlib's `ContDiffPointwiseHolderAt`, and the snowflaked metric uses Mathlib's
`Metric.Snowflaking`.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.
-- Unification as in the Lean release the upstream proofs were written for.
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval NNReal Topology ENNReal Pointwise
open MeasureTheory Measure Metric

local notation "dim" => Module.finrank ℝ

-- TODO: generalize to semilinear maps
/-- The rank of a continuous linear map: the dimension of its range. -/
protected noncomputable def ContinuousLinearMap.finrank {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    (f : M →L[R] N) : ℕ :=
  Module.finrank R f.range

theorem ContinuousLinearMap.finrank_comp_eq_left_of_surjective {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid P] [Module R P] [TopologicalSpace P]
    (g : N →L[R] P) {f : M →L[R] N} (hf : Function.Surjective f) :
    (g ∘L f).finrank = g.finrank := by
  -- Since $f$ is surjective, the image of $g \circ f$ is the same as the image of $g$.
  have h_range : (g.comp f).range = g.range :=
    SetLike.coe_injective <| hf.range_comp g
  rw [ContinuousLinearMap.finrank, ContinuousLinearMap.finrank, h_range]

theorem ContinuousLinearMap.finrank_comp_eq_right_of_injective {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid P] [Module R P] [TopologicalSpace P]
    {g : N →L[R] P} (hg : Function.Injective g) (f : M →L[R] N) :
    (g ∘L f).finrank = f.finrank := by
  -- Since `g` is injective, the range of `g ∘ f` is the isomorphic image of the range of `f`.
  change Module.finrank R (LinearMap.range ((g : N →ₗ[R] P) ∘ₗ (f : M →ₗ[R] N))) =
    Module.finrank R (LinearMap.range (f : M →ₗ[R] N))
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ hg _).finrank_eq.symm

@[simp]
theorem ContinuousLinearEquiv.finrank_comp_left {R M N N' : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid N'] [Module R N'] [TopologicalSpace N']
    (e : N ≃L[R] N') (f : M →L[R] N) : (e ∘L f : M →L[R] N').finrank = f.finrank := by
  apply ContinuousLinearMap.finrank_comp_eq_right_of_injective
  exact e.injective

@[simp]
theorem ContinuousLinearEquiv.finrank_comp_right {R M M' N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
    (f : M →L[R] N) (e : M' ≃L[R] M) : (f ∘L e : M' →L[R] N).finrank = f.finrank := by
  apply ContinuousLinearMap.finrank_comp_eq_left_of_surjective
  exact e.surjective

theorem LipschitzWith.hausdorffMeasure_image_null {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {K : NNReal} {f : X → Y}
    (h : LipschitzWith K f) {d : ℝ} (hd : 0 ≤ d) {s : Set X} (hs : μH[d] s = 0) :
    μH[d] (f '' s) = 0 := by
  grw [← nonpos_iff_eq_zero, h.hausdorffMeasure_image_le hd, hs, mul_zero]

/-- Moreira's upper estimate on the Hausdorff dimension of the image of the set of points $x$
such that `fderiv ℝ f x` has rank at most `p < min n m`,
provided that `f` is a $$C^{k+(\alpha)}$$-map
from an `n`-dimensional space to an `m`-dimensional space.

Note that the estimate does not depend on `m`. -/
noncomputable def sardMoreiraBound (n k : ℕ) (α : I) (p : ℕ) : ℝ≥0 :=
  p + (n - p) / (k + .mk α α.2.1)

theorem mul_sardMoreiraBound {n k p : ℕ} (hk : k ≠ 0) (hpn : p ≤ n) (α : I) :
    (k + α : ℝ) * sardMoreiraBound n k α p = (k + α) * p + (n - p) := by
  rw [sardMoreiraBound]
  have := α.2.1
  simp [field, @NNReal.coe_sub n p (mod_cast hpn)]

theorem monotone_sardMoreiraBound (n : ℕ) {k : ℕ} (hk : k ≠ 0) (α : I) :
    Monotone (sardMoreiraBound n k α) := by
  apply monotone_nat_of_le_succ
  intro p
  rcases α with ⟨α, hα₀, hα₁⟩
  simp only [sardMoreiraBound, field]
  rw [← NNReal.coe_le_coe]
  push_cast [tsub_add_eq_tsub_tsub]
  grw [@NNReal.coe_sub_def _ 1, ← le_max_left, ← sub_nonneg]
  push_cast
  linarith only [hα₀, show (1 : ℝ) ≤ k by norm_cast; grind]

@[gcongr]
theorem sardMoreiraBound_le_sardMoreiraBound {m n k l p q : ℕ} (hl : l ≠ 0) (hmn : m ≤ n)
    (hlk : l ≤ k) (hpq : p ≤ q) (α : I) :
    sardMoreiraBound m k α p ≤ sardMoreiraBound n l α q := by
  grw [← monotone_sardMoreiraBound n hl α hpq]
  unfold sardMoreiraBound
  gcongr

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k p : ℕ} {α : I}

namespace Moreira2001

theorem hausdorffMeasure_image_le_mul_aux {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace X] [BorelSpace X]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} (hk : k ≠ 0) (hn : dim E + dim F ≤ n)
    {cE cF : ℝ≥0}
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (hcF : ∀ x ∈ s, ∀ᶠ y in 𝓝 x.2, dist (f (x.1, y)) (f x) ≤ cF * dist y x.2 ^ (k + α : ℝ)) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) ≤
      ((2 * (cE + cF)) ^ (sardMoreiraBound n k α (dim E) : ℝ) /
        (μH[dim E] (ball (0 : E) 1) * μH[dim F] (ball (0 : F) 1))) *
        μH[dim E].prod μH[dim F] s := by
  set C : ℝ≥0∞ := (2 * (cE + cF)) ^ (sardMoreiraBound n k α (dim E) : ℝ) /
    (μH[dim E] (ball (0 : E) 1) * μH[dim F] (ball (0 : F) 1))
  have hα₀ : 0 ≤ (α : ℝ) := α.2.1
  set β : ℝ := (k + α)⁻¹
  have hβinv : β⁻¹ = k + α := inv_inv _
  have hβ₀ : 0 < β := by positivity
  have hβ₁ : β ≤ 1 := by
    suffices (1 : ℝ) ≤ k + α by simpa [field]
    rw [← Nat.one_le_iff_ne_zero] at hk
    rify at hk
    linear_combination hk + hα₀
  set e : Metric.Snowflaking E β hβ₀ hβ₁ × F → E × F :=
    Prod.map Metric.Snowflaking.ofSnowflaking id
  have hec : Continuous e := by fun_prop
  set t : Set (Metric.Snowflaking E β hβ₀ hβ₁ × F) := e ⁻¹' s
  set g : Metric.Snowflaking E β hβ₀ hβ₁ × F → X := f ∘ e
  set μ : Measure (Metric.Snowflaking E β hβ₀ hβ₁ × F) :=
    (μH[dim E].snowflaking β hβ₀ hβ₁).prod μH[dim F]
  have hμ (s) :
      μ s = μH[dim E].prod μH[dim F] (Prod.map Metric.Snowflaking.toSnowflaking id ⁻¹' s) := by
    simp only [μ]
    rw [snowflaking, ← Measure.map_id (μ := μH[dim F]),
        map_prod_map _ _ Metric.Snowflaking.measurable_toSnowflaking measurable_id, Measure.map_id]
    exact MeasurableEquiv.map_apply
      (Metric.Snowflaking.measurableEquiv.symm.prodCongr (.refl F)) s
  suffices μH[sardMoreiraBound n k α (dim E)] (g '' t) ≤ C * μ t by
    simp only [hμ, g, Set.image_comp] at this
    convert this using 3
    · ext ⟨x, y⟩
      obtain ⟨x, rfl⟩ :=
        (Metric.Snowflaking.ofSnowflaking (α := β) (hα₀ := hβ₀) (hα₁ := hβ₁)).surjective x
      simp [e, and_comm, t]
    · ext ⟨x, y⟩
      simp [e, t]
  apply hasudorffMeasure_image_le_mul (holderExp := k + α) (dimDom := (k + α) * dim E + dim F)
  case holderExp_pos => positivity
  case hμ_dim =>
    intro x r
    rw [← closedBall_prod_same, hμ, Set.preimage_prod_map_prod,
      Metric.Snowflaking.preimage_toSnowflaking_closedBall, Set.preimage_id, Measure.prod_prod,
      addHaar_closedBall, addHaar_closedBall, mul_mul_mul_comm, hβinv, ← Real.rpow_mul_natCast,
      ENNReal.rpow_add_of_nonneg, ← ENNReal.coe_rpow_of_nonneg]
    · norm_cast
    all_goals positivity
  case hμball₀ =>
    apply_rules [mul_ne_zero, IsOpen.measure_ne_zero, isOpen_ball] <;> simp
  case hμball => finiteness
  case hdim =>
    grw [mul_sardMoreiraBound hk (by grind), ← hn]
    simp
  case hdimDom => positivity
  case hsC => right; finiteness
  case h =>
    intro x hx ε hε
    have hec : Continuous e := by fun_prop
    replace hcE := (hec.prodMap hec).tendsto (x, x) |>.eventually <| hcE (e x) hx
    specialize hcF (e x) hx
    rw [Metric.eventually_nhds_iff_ball] at hcE hcF
    rcases hcE with ⟨rE, hrE₀, hrE⟩
    rcases hcF with ⟨rF, hrF₀, hrF⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds _ (lt_min hrE₀ hrF₀)] with y hy hyt
    grw [← le_self_add]
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    calc
      dist (g y) (g x) ≤ dist (g y) (g (x.1, y.2)) + dist (g (x.1, y.2)) (g x) :=
        dist_triangle ..
      _ ≤ cE * dist y.1 x.1 ^ (k + α : ℝ) + cF * dist y.2 x.2 ^ (k + α : ℝ) := by
        simp only [mem_ball, Prod.dist_eq, lt_inf_iff, sup_lt_iff] at hy
        gcongr
        · refine hrE (y, (x.1, y.2)) ?_ ?_ |>.trans_eq ?_
          · simp [Prod.dist_eq, hy]
          · simp [e]
          · simp (disch := positivity) [Prod.dist_eq, e, hβinv]
        · apply hrF
          simp [e, hy]
      _ ≤ (cE + cF) * dist y x ^ (k + α : ℝ) := by
        rw [add_mul]
        gcongr <;> simp [Prod.dist_eq]

variable (E F) in
/-- The constant in Moreira's estimate of the Hausdorff measure of an image. -/
noncomputable def boundCoeff (n k : ℕ) (α : I) : ℝ≥0∞ := by
  borelize E
  borelize F
  exact 4 ^ (sardMoreiraBound n k α (dim E) : ℝ) /
    (μH[dim E] (ball (0 : E) 1) * μH[dim F] (ball (0 : F) 1))

protected theorem hausdorffMeasure_image_le_mul {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace X] [BorelSpace X]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} (hk : k ≠ 0) (hn : dim E + dim F ≤ n)
    {cE cF : ℝ≥0} (hcE₀ : cE ≠ 0) (hcF₀ : cF ≠ 0)
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (hcF : ∀ x ∈ s, ∀ᶠ y in 𝓝 x.2, dist (f (x.1, y)) (f x) ≤ cF * dist y x.2 ^ (k + α : ℝ)) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) ≤
      boundCoeff E F n k α * cE ^ dim E * cF ^ ((n - dim E) / (k + α) : ℝ) *
        (μH[dim E].prod μH[dim F] s) := by
  have := α.2.1
  set c := cF / cE
  set e : (E × F) ≃ₜ (E × F) := .prodCongr (.smulOfNeZero c (by positivity)) (.refl F)
  set t := e ⁻¹' s
  set g : E × F → X := f ∘ e
  have hcE' : ∀ x ∈ t, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 →
      dist (g y.1) (g y.2) ≤ ↑(cE * c) * dist y.1 y.2 := by
    intro x hx
    specialize hcE (e x) hx
    refine ((map_continuous e).prodMap (map_continuous e)).tendsto (x, x)
      |>.eventually hcE |>.mono fun y hy hy_eq ↦ ?_
    refine (hy hy_eq).trans_eq ?_
    simp [e, NNReal.smul_def, Prod.map, dist_smul₀, hy_eq, mul_assoc]
    simp [Prod.dist_eq, hy_eq]
  have hcF' : ∀ x ∈ t, ∀ᶠ y in 𝓝 x.2, dist (g (x.1, y)) (g x) ≤ cF * dist y x.2 ^ (k + α : ℝ) := by
    intro x hx
    exact hcF (e x) hx
  have hgt : g '' t = f '' s := by simp only [t, g, Set.image_comp, e.image_preimage]
  rw [← hgt]
  refine hausdorffMeasure_image_le_mul_aux hk hn hcE' hcF' |>.trans_eq ?_
  have : μH[dim E].prod μH[dim F] t = μH[dim E].prod μH[dim F] s / c ^ dim E := by
    have : μH[dim E].prod μH[dim F] = (c ^ dim E • μH[dim E].prod μH[dim F]).map e := by
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [e.measurableEmbedding.map_apply, Measure.coe_nnreal_smul_apply]
      simp (disch := first | positivity | finiteness)
        [e, Set.preimage_prod_map_prod, Set.preimage_smul₀,
          ← ENNReal.inv_pow, mul_assoc, ENNReal.mul_inv_cancel_left]
    conv_rhs => rw [this]
    rw [e.measurableEmbedding.map_apply, Measure.coe_nnreal_smul_apply, ENNReal.coe_pow,
      mul_div_assoc, ENNReal.mul_div_cancel]
    · positivity
    · finiteness
  simp (disch := positivity) only [this, ← mul_assoc, c, mul_div_cancel₀, ← two_mul]
  rw [← mul_div_assoc, ENNReal.mul_div_right_comm, ENNReal.div_right_comm, boundCoeff]
  congr 1
  norm_num1
  rw [← ENNReal.mul_div_right_comm, ← ENNReal.mul_div_right_comm]
  borelize E; borelize F
  congr 1
  rw [← ENNReal.coe_pow, div_pow, ENNReal.coe_div, ENNReal.coe_pow, ENNReal.coe_pow,
    ENNReal.mul_rpow_of_nonneg, mul_div_assoc, mul_assoc]
  · congr 1
    rw [← ENNReal.div_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_sub, mul_comm]
    · congr 2
      have : (dim E : ℝ≥0) ≤ n := by grw [← hn]; simp
      simp [sardMoreiraBound, NNReal.coe_sub this]
    · positivity
    · finiteness
    · left; positivity
    · left; finiteness
  · positivity
  · positivity

theorem hausdorffMeasure_image_null_of_isBigO {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} {cE : NNReal} (hk : k ≠ 0)
    (hn : dim E + dim F ≤ n)
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (h_isBigO : ∀ x ∈ s,
      (fun y ↦ dist (f (x.1, y)) (f x)) =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ)))
    (hs : μH[dim E].prod μH[dim F] s = 0) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) = 0 := by
  wlog H : ∃ cF : ℝ≥0, 0 < cF ∧ ∀ x ∈ s, ∀ᶠ y in 𝓝 x.2,
    dist (f (x.1, y)) (f x) ≤ cF * (dist y x.2) ^ (k + α : ℝ) generalizing s
  · set t : ℕ → Set (E × F) := fun N ↦
      {x ∈ s | ∀ᶠ y in 𝓝 x.2, dist (f (x.1, y)) (f x) ≤ (N + 1) * (dist y x.2) ^ (k + α : ℝ)}
    rw [← nonpos_iff_eq_zero]
    calc μH[sardMoreiraBound n k α (dim E)] (f '' s)
      _ ≤ μH[sardMoreiraBound n k α (dim E)] (f '' ⋃ N, t N) := by
        gcongr
        intro x hx
        rcases (h_isBigO x hx).exists_nonneg with ⟨C, hC₀, hC⟩
        rcases exists_nat_gt C with ⟨N, hN⟩
        refine Set.mem_iUnion_of_mem N ?_
        use hx
        rw [Asymptotics.IsBigOWith_def] at hC
        refine hC.mono fun y hy ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)] at hy
        grw [hy, dist_eq_norm_sub, hN, Real.norm_of_nonneg (by positivity)]
        gcongr
        simp
      _ ≤ ∑' N, μH[sardMoreiraBound n k α (dim E)] (f '' t N) := by
        grw [Set.image_iUnion, measure_iUnion_le]
      _ = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro N
        apply this
        · exact fun x hx ↦ hcE x hx.1
        · exact fun x hx ↦ h_isBigO x hx.1
        · exact measure_mono_null (Set.sep_subset _ _) hs
        · exact ⟨N + 1, by positivity, fun x hx ↦ mod_cast hx.2⟩
  rcases H with ⟨cF, hcF₀, hcF⟩
  wlog hcE₀ : cE ≠ 0 generalizing cE
  · refine @this (cE + 1) (fun x hx ↦ ?_) (by positivity)
    grw [← le_self_add]
    exact hcE x hx
  simpa [hs] using Moreira2001.hausdorffMeasure_image_le_mul hk hn hcE₀ hcF₀.ne' hcE hcF

theorem hausdorffMeasure_image_null_of_isLittleO {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} {cE : NNReal} (hk : k ≠ 0) (hnp : dim E < n)
    (hn : dim E + dim F ≤ n)
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (h_isLittleO : ∀ x ∈ s, (fun y ↦ dist (f (x.1, y)) (f x)) =o[𝓝 x.2]
      (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ))) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) = 0 := by
  wlog H : ∃ N : ℕ, s ⊆ ball 0 N generalizing s
  · rw [← nonpos_iff_eq_zero]
    calc μH[sardMoreiraBound n k α (dim E)] (f '' s)
      _ = μH[sardMoreiraBound n k α (dim E)] (f '' ⋃ N : ℕ, s ∩ ball 0 N) := by
        rw [← Set.inter_iUnion, iUnion_ball_nat, Set.inter_univ]
      _ ≤ ∑' N : ℕ, μH[sardMoreiraBound n k α (dim E)] (f '' (s ∩ ball 0 N)) := by
        rw [Set.image_iUnion]
        apply measure_iUnion_le
      _ = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro N
        apply this
        · exact fun x hx ↦ hcE x hx.1
        · exact fun x hx ↦ h_isLittleO x hx.1
        · exact ⟨N, Set.inter_subset_right⟩
  rcases H with ⟨N, hN⟩
  wlog hcE₀ : cE ≠ 0 generalizing cE
  · refine @this (cE + 1) (fun x hx ↦ ?_) (by positivity)
    grw [← le_self_add]
    exact hcE x hx
  have Hbound : ∀ cF : ℝ≥0, cF ≠ 0 →
      μH[sardMoreiraBound n k α (dim E)] (f '' s) ≤
        boundCoeff E F n k α * cE ^ dim E * cF ^ ((n - dim E) / (k + α) : ℝ) *
          (μH[dim E].prod μH[dim F] s) := by
    intro cF hcF₀
    apply Moreira2001.hausdorffMeasure_image_le_mul hk hn hcE₀ hcF₀ hcE
    intro x hx
    simp (disch := positivity) only [Asymptotics.isLittleO_iff, ← dist_eq_norm_sub,
      Real.norm_of_nonneg] at h_isLittleO
    exact h_isLittleO x hx (by positivity)
  suffices
      Filter.Tendsto
        (fun cF : ℝ≥0 ↦ boundCoeff E F n k α * cE ^ dim E * cF ^ ((n - dim E) / (k + α) : ℝ) *
          (μH[dim E].prod μH[dim F] s))
        (𝓝[≠] 0) (𝓝 0) by
    rw [← nonpos_iff_eq_zero]
    exact ge_of_tendsto this <| eventually_mem_nhdsWithin.mono Hbound
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  apply Continuous.tendsto'
  · have : (μH[dim E].prod μH[dim F]) s ≠ ⊤ := by
      grw [← lt_top_iff_ne_top, hN]
      exact measure_ball_lt_top
    have : boundCoeff E F n k α * cE ^ dim E ≠ ⊤ := by
      rw [boundCoeff]
      apply_rules [ENNReal.mul_ne_top, ENNReal.div_ne_top, ENNReal.inv_ne_top.mpr,
        ENNReal.rpow_ne_top_of_nonneg, mul_ne_zero, IsOpen.measure_ne_zero, isOpen_ball,
        ENNReal.pow_ne_top]
      · positivity
      · simp
      · simp
      · simp
      · simp
    fun_prop (disch := assumption)
  · suffices (0 : ℝ) < (n - dim E) / (k + α) by simp [this]
    refine div_pos (sub_pos_of_lt <| mod_cast hnp) ?_
    have := α.2.1; positivity

theorem hausdorffMeasure_image_piProd_fst_null_of_isBigO_isLittleO
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → G} {s : Set (E × F)} {n : ℕ} (hk : k ≠ 0) (hnp : dim E < n)
    (hn : dim E + dim F ≤ n)
    (h_contDiff : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (h_isBigO : ∀ x ∈ s, (fun y ↦ f (x.1, y) - f x) =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ)))
    (h_isLittleO : ∀ᵐ x ∂(μH[dim E].prod μH[dim F]), x ∈ s →
      (fun y ↦ f (x.1, y) - f x) =o[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ))) :
    μH[sardMoreiraBound n k α (dim E)] (Function.prod Prod.fst f '' s) = 0 := by
  set g := Function.prod Prod.fst f
  set d := sardMoreiraBound n k α (dim E)
  have hgf (x y) : dist (g x) (g y) = max (‖x.1 - y.1‖) (‖f x - f y‖) := by
    simp [g, dist_eq_norm_sub]
  wlog H : ∃ cE : ℝ≥0, cE ≠ 0 ∧ ∀ x ∈ s,
    ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (g y.1) (g y.2) ≤ cE * dist y.1 y.2 generalizing s
  · set t : ℕ → Set (E × F) := fun N ↦
      {x | ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (g y.1) (g y.2) ≤ (N + 1) * dist y.1 y.2}
    rw [← nonpos_iff_eq_zero]
    calc
      μH[d] (g '' s) ≤ μH[d] (g '' ⋃ N, s ∩ t N) := by
        gcongr
        intro x hx
        rcases (h_contDiff x hx).hasStrictFDerivAt (by simp) |>.isBigO_sub.bound with ⟨C, hC⟩
        rcases exists_nat_gt C with ⟨N, hN⟩
        refine Set.mem_iUnion_of_mem N ⟨hx, ?_⟩
        refine hC.mono fun y hy hy_eq ↦ ?_
        grw [hgf, hy, max_le_iff, hN, dist_eq_norm_sub]
        constructor
        · grw [← le_add_of_nonneg_left]
          · simp [Prod.norm_def]
          · positivity
        · gcongr
          simp
      _ ≤ ∑' N, μH[d] (g '' (s ∩ t N)) := by
        simp only [Set.image_iUnion]
        apply measure_iUnion_le
      _ = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro N
        apply this
        · exact fun x hx ↦ h_contDiff x hx.1
        · exact fun x hx ↦ h_isBigO x hx.1
        · grw [Set.inter_subset_left]
          exact h_isLittleO
        · exact ⟨N + 1, by positivity, fun x hx ↦ hx.2⟩
  rcases H with ⟨cE, hcE₀, hcE⟩
  set t : Set (E × F) :=
    {x | (fun y ↦ g (x.1, y) - g x) =o[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ))}
  have ht : μH[d] (g '' (s ∩ t)) = 0 :=
    hausdorffMeasure_image_null_of_isLittleO hk hnp hn (fun x hx ↦ hcE x hx.1) fun x hx ↦ by
      simpa [t, dist_eq_norm_sub] using hx.2
  have ht' : μH[d] (g '' (s \ t)) = 0 := by
    apply hausdorffMeasure_image_null_of_isBigO hk hn (fun x hx ↦ hcE x hx.1)
    · intro x hx
      refine .trans ?_ (h_isBigO x hx.1)
      refine .of_norm_norm ?_
      simp only [← dist_eq_norm_sub, hgf]
      simp [Asymptotics.isBigO_refl]
    · refine measure_mono_null ?_ h_isLittleO
      rintro x ⟨hxs, hxt⟩ hxs'
      specialize hxs' hxs
      apply hxt
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hxs'
      refine .of_norm_norm ?_
      simp only [← dist_eq_norm_sub, hgf]
      simp [Asymptotics.isBigO_refl]
  rw [← Set.inter_union_sdiff s t, Set.image_union]
  exact measure_union_null ht ht'

theorem hausdorffMeasure_image_piProd_fst_null_of_fderiv_comp_inr_zero
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [Nontrivial F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → G} {s : Set (E × F)} (hf : ∀ x ∈ s, ContDiffPointwiseHolderAt k α f x) (hk : k ≠ 0)
    (hs : ∀ x ∈ s, fderiv ℝ f x ∘L .inr ℝ E F = 0) :
    μH[sardMoreiraBound (dim E + dim F) k α (dim E)]
      (Function.prod Prod.fst f '' s) = 0 := by
  rcases Nat.exists_add_one_eq.mpr (pos_iff_ne_zero.mpr hk) with ⟨k, rfl⟩
  suffices ∀ ψ ∈ (Atlas.main k α s).charts,
      μH[sardMoreiraBound (dim E + dim F) (k + 1) α (dim E)]
        ((Function.prod Prod.fst f ∘ ψ) '' ψ.set) = 0 by
    rw [← measure_biUnion_null_iff] at this
    · refine measure_mono_null ?_ this
      simp only [Set.image_comp, ← Set.image_iUnion₂]
      gcongr
      refine (Atlas.main k α s).subset_biUnion_isLargeAt.trans ?_
      gcongr
      apply Set.sep_subset
    · apply Atlas.countable
  intro ψ hψ
  set g := Function.prod Prod.fst (f ∘ ψ)
  suffices μH[sardMoreiraBound (dim E + dim F) (k + 1) α (dim E)] (g '' ψ.set) = 0 by
    simpa [g] using this
  apply hausdorffMeasure_image_piProd_fst_null_of_isBigO_isLittleO
  · simp
  · simp [Module.finrank_pos]
  · grw [ψ.finrank_le]
  · intro x hx
    refine .comp _ ?_ (ψ.contDiffAt hx)
    exact hf _ (ψ.mapsTo hx) |>.contDiffAt.of_le (by simp)
  · intro x hx
    push_cast
    apply Atlas.isBigO_main_sub_of_fderiv_zero_right hψ hx
    · filter_upwards [eventually_mem_nhdsWithin] with x hx using hf _ hx
    · filter_upwards [eventually_mem_nhdsWithin] using hs
  · push_cast
    filter_upwards [Besicovitch.ae_tendsto_measure_sectr_inter_closedBall_div
      (μH[dim E]) (μH[dim ψ.Dom]) (measurableSet_closure (s := ψ.set))] with x hx hψx
    apply Atlas.isLittleO_main_sub_of_fderiv_zero_right hψ hψx
    · filter_upwards [eventually_mem_nhdsWithin] with y hy using hf _ hy
    · filter_upwards [eventually_mem_nhdsWithin] using hs
    · have h₁ : (closure ψ.set).indicator (1 : E × ψ.Dom → ℝ≥0∞) x = 1 :=
        Set.indicator_of_mem (subset_closure hψx) _
      rw [h₁] at hx
      exact hx

theorem hausdorffMeasure_image_piProd_fst_null_of_finrank_eq
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [Nontrivial F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → G} {s : Set (E × F)} (hf : ∀ x ∈ s, ContDiffPointwiseHolderAt k α f x) (hk : k ≠ 0)
    (hs : ∀ x ∈ s, dim (fderiv ℝ (Function.prod Prod.fst f) x).range = dim E) :
    μH[sardMoreiraBound (dim E + dim F) k α (dim E)]
      (Function.prod Prod.fst f '' s) = 0 := by
  apply hausdorffMeasure_image_piProd_fst_null_of_fderiv_comp_inr_zero hf hk
  intro x hx
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.coe_inr,
    ContinuousLinearMap.toLinearMap_zero, ← LinearMap.finrank_range_prod_fst_iff_comp_inr_eq_zero,
    ← hs x hx]
  suffices fderiv ℝ (Function.prod Prod.fst f) x = .prod (.fst ℝ E F) (fderiv ℝ f x) by
    -- TODO: introduce&use `ContinuousLinearMap.rank`/`ContinuousLinearMap.finrank`?
    generalize H : fderiv ℝ (Function.prod Prod.fst f) x = f'
    rw [H] at this
    subst f'
    rfl
  unfold Function.prod
  rw [DifferentiableAt.fderiv_prodMk (by fun_prop), fderiv_fst]
  exact hf _ hx |>.differentiableAt hk

theorem hausdorffMeasure_image_nhdsWithin_null_of_finrank_eq
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffPointwiseHolderAt k α f x)
    (hs : ∀ x ∈ s, (fderiv ℝ f x).finrank = p) {a : E} (ha : a ∈ s) :
    ∃ t ∈ 𝓝[s] a, μH[sardMoreiraBound (dim E) k α p] (f '' t) = 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by grind)
  obtain ⟨Ker, Range, Coker, eDom, eCod, hfin₁, hfin₂, hdimKer, hdimRange, haeDom, hinv,
      hcdmh, hfst⟩ :
      ∃ (Ker : Submodule ℝ E) (Range Coker : Submodule ℝ F)
        (eDom : OpenPartialHomeomorph E (Range × Ker)) (eCod : F ≃L[ℝ] (Range × Coker)),
        FiniteDimensional ℝ Ker ∧ FiniteDimensional ℝ Range ∧
        dim Ker = dim E - p ∧ dim Range = p ∧ a ∈ eDom.source ∧
        (fderiv ℝ eDom a).IsInvertible ∧
        (∀ x ∈ s, ContDiffPointwiseHolderAt k α eDom x) ∧
        (∀ x, (eDom x).1 = (eCod (f x)).1) := by
    have hker : (fderiv ℝ f a).ker.ClosedComplemented := .of_finiteDimensional _
    have hrange : (fderiv ℝ f a).range.ClosedComplemented := .of_finiteDimensional _
    use (fderiv ℝ f a).ker, (fderiv ℝ f a).range, hrange.choose.ker
    have hdf := (hf a ha).contDiffAt.hasStrictFDerivAt (by simpa [Nat.one_le_iff_ne_zero])
    set eDom := hdf.implicitToOpenPartialHomeomorphOfComplementedKerRange _ _ hker hrange
    refine ⟨eDom,
      .equivOfRightInverse hrange.choose (Submodule.subtypeL _) hrange.choose_spec,
      inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← (fderiv ℝ f a).finrank_range_add_finrank_ker, ← hs a ha, ContinuousLinearMap.finrank,
        Nat.add_sub_cancel_left]
    · exact hs a ha
    · simp [eDom]
    · have h := (hdf.implicitFunctionDataOfComplementedKerRange _ _ hker hrange)
        |>.isInvertible_fderiv_prodFun
      rw [HasStrictFDerivAt.implicitFunctionDataOfComplementedKerRange_pt] at h
      exact h
    · intro x hx
      rw [hdf.coe_implicitToOpenPartialHomeomorphOfComplementedKerRange hker hrange]
      exact .prodMk (.comp x (ContinuousLinearMap.contDiffPointwiseHolderAt _) (hf x hx) hk)
        (ContinuousLinearMap.contDiffPointwiseHolderAt _)
    · intro x
      simp [eDom]
  have : Nontrivial Ker := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    grind
  set g : (Range × Ker) → Coker := fun x ↦ (eCod <| f <| eDom.symm x).2
  set t := eDom.target ∩ eDom.symm ⁻¹' {x ∈ s | (fderiv ℝ eDom x).IsInvertible}
  have hgt : ∀ x ∈ t, ContDiffPointwiseHolderAt k α g x := by
    intro x hx
    refine .comp x .snd (eCod.contDiffPointwiseHolderAt.comp x (.comp x ?_ ?_ hk) hk) hk
    · exact hf _ hx.2.1
    · exact eDom.contDiffPointwiseHolderAt_symm hx.1 hx.2.2 (hcdmh _ hx.2.1)
  have hg_eqOn : eDom.target.EqOn (Function.prod Prod.fst g) (eCod ∘ f ∘ eDom.symm) := by
    intro x hx
    ext <;> simp [← hfst, hx, g]
  have hgdim : ∀ x ∈ t, (fderiv ℝ (Function.prod Prod.fst g) x).finrank = dim Range := by
    intro x hx
    have hd : DifferentiableAt ℝ eDom.symm x :=
      eDom.contDiffPointwiseHolderAt_symm hx.1 hx.2.2 (hcdmh _ hx.2.1) |>.differentiableAt hk
    rw [hdimRange, hg_eqOn.eventuallyEq_of_mem (eDom.open_target.mem_nhds hx.1) |>.fderiv_eq,
      fderiv_comp, eCod.fderiv, eCod.finrank_comp_left, fderiv_comp,
      ContinuousLinearMap.finrank_comp_eq_left_of_surjective, hs _ hx.2.1]
    · exact eDom.surjective_fderiv_symm hx.1 hx.2.2
    · exact hf _ hx.2.1 |>.differentiableAt hk
    · exact hd
    · exact eCod.differentiableAt
    · exact hf _ hx.2.1 |>.differentiableAt hk |>.comp _ hd
  refine ⟨eDom.symm '' t, ?_, ?_⟩
  · convert_to eDom.symm '' t ∈ Filter.map eDom.symm (𝓝[t] (eDom a))
    · rw [eDom.nhdsWithin_target_inter (eDom.mapsTo haeDom),
        eDom.symm.map_nhdsWithin_preimage_eq (eDom.mapsTo haeDom),
        Set.ofPred_and, eDom.leftInvOn haeDom, Set.ofPred_mem_eq, nhdsWithin_inter_of_mem']
      apply mem_nhdsWithin_of_mem_nhds
      exact (hcdmh _ ha).contDiffAt.eventually_isInvertible_fderiv hinv (by positivity)
    · exact Filter.image_mem_map self_mem_nhdsWithin
  · have := hausdorffMeasure_image_piProd_fst_null_of_finrank_eq hgt hk hgdim
    rw [hdimKer, hdimRange, Nat.add_sub_cancel' hp_dom.le] at this
    convert (eCod.symm.lipschitzWith.hausdorffMeasure_image_null (by positivity) this) using 2
    rw [Set.image_image, Set.image_image]
    apply Set.EqOn.image_eq
    intro x hx
    simp only [hg_eqOn hx.1, Function.comp_apply, eCod.symm_apply_apply]

theorem hausdorffMeasure_image_null_of_finrank_eq [MeasurableSpace F] [BorelSpace F]
    [CompleteSpace F] (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffPointwiseHolderAt k α f x)
    (hs : ∀ x ∈ s, dim (fderiv ℝ f x).range = p) :
    μH[sardMoreiraBound (dim E) k α p] (f '' s) = 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by grind)
  rw [← coe_toOuterMeasure, ← OuterMeasure.comap_apply]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  apply hausdorffMeasure_image_nhdsWithin_null_of_finrank_eq <;> assumption

end Moreira2001

open UniformSpace in
theorem hausdorffMeasure_sardMoreiraBound_image_null_of_finrank_le
    [MeasurableSpace F] [BorelSpace F]
    (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffPointwiseHolderAt k α f x)
    (hs : ∀ x ∈ s, dim (fderiv ℝ f x).range ≤ p) :
    μH[sardMoreiraBound (dim E) k α p] (f '' s) = 0 := by
  wlog hF : CompleteSpace F generalizing F
  · borelize (Completion F)
    set e : F →ₗᵢ[ℝ] Completion F := Completion.toComplₗᵢ
    rw [← e.isometry.hausdorffMeasure_image, Set.image_image]
    apply this
    · exact fun x hx ↦ (hf x hx).continuousLinearMap_comp e.toContinuousLinearMap
    · intro x hx
      grw [fderiv_fun_comp, ← hs x hx]
      · change dim (LinearMap.range ((fderiv ℝ e (f x)).toLinearMap ∘ₗ
          (fderiv ℝ f x).toLinearMap)) ≤ _
        rw [LinearMap.range_comp, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
        simp [LinearMap.domRestrict, e, Function.Injective,
          show fderiv ℝ (↑) (f x) = e.toContinuousLinearMap from e.toContinuousLinearMap.fderiv]
      · exact e.toContinuousLinearMap.differentiableAt
      · exact (hf x hx).differentiableAt hk
    · infer_instance
    · left; positivity
  -- Apply the Moreira2001 theorem to each of the sets where the rank is exactly `p' ≤ p`.
  have h_apply : ∀ p' ≤ p,
      μH[sardMoreiraBound (dim E) k α p'] (f '' {x ∈ s | dim (fderiv ℝ f x).range = p'}) = 0 := by
    intro p' hp'
    apply Moreira2001.hausdorffMeasure_image_null_of_finrank_eq
    · grind
    · exact hk
    · exact fun x hx ↦ hf x hx.1
    · simp
  -- Since $s$ is the union of the sets where the rank is exactly $p'$ for $p' \leq p$,
  -- we can use the countable subadditivity of the Hausdorff measure.
  have h_union : f '' s = ⋃ p' ≤ p, f '' {x ∈ s | dim (fderiv ℝ f x).range = p'} := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨_, hs x hx, x, ⟨hx, rfl⟩, hx'⟩,
      fun ⟨i, hi, x, hx, hx'⟩ ↦ ⟨x, hx.1, hx'⟩⟩
  simp only [h_union, measure_iUnion_null_iff]
  intro p' hp'
  rw [← nonpos_iff_eq_zero, ← h_apply p' hp']
  apply hausdorffMeasure_mono
  exact monotone_sardMoreiraBound _ hk _ hp'

theorem dimH_image_le_sardMoreiraBound_of_finrank_le
    (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffPointwiseHolderAt k α f x)
    (hs : ∀ x ∈ s, dim (fderiv ℝ f x).range ≤ p) :
    dimH (f '' s) ≤ sardMoreiraBound (dim E) k α p := by
  borelize F
  apply dimH_le_of_hausdorffMeasure_ne_top
  simp [hausdorffMeasure_sardMoreiraBound_image_null_of_finrank_le hp_dom hk hf hs]

end

namespace Geo06.FiniteRegularitySard

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
open _root_.SmoothManifolds.FiniteRegularity (coordinateDerivative_eq)
open Specs.Geo06.FiniteRegularitySard
open Specs.Geo06.ManifoldMapClasses (IsSubmersionAtValue)
open Filter Function MeasureTheory Set
open scoped Topology ContDiff

open private image_null_of_open_patches from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldChartNullSets

universe u v

private theorem finrank_euclidean (n : ℕ) : Module.finrank ℝ (Euclidean n) = n := by
  simp [Euclidean]

theorem euclidean_image_null_of_lt : euclidean_image_null_of_ltType := by
  intro d a U f hda hU hF
  have hlip : dimH (f '' U) ≤ dimH U := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro x hx
    rw [hU.nhdsWithin_eq hx]
    exact (hF.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  have hdim : dimH (f '' U) ≤ d :=
    hlip.trans <| (dimH_mono (subset_univ U)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclidean])
  have hdim' : dimH (f '' U) < (a : ℝ≥0) := by
    exact hdim.trans_lt (by exact_mod_cast hda)
  rw [← hausdorffMeasure_pi_real (ι := Fin a), Fintype.card_fin]
  have hnull := hausdorffMeasure_of_dimH_lt hdim'
  simpa using hnull


private theorem moreira_exponent {d a : ℕ} (ha : 1 ≤ a) (had : a ≤ d) :
    (sardMoreiraBound d (d - a + 1) 0 (a - 1) : ℝ) = a := by
  have h := mul_sardMoreiraBound (Nat.succ_ne_zero (d - a)) (show a - 1 ≤ d by omega) 0
  simp only [Set.Icc.coe_zero, add_zero] at h
  push_cast [Nat.cast_sub had, Nat.cast_sub ha] at h
  have hne : (d : ℝ) - a + 1 ≠ 0 := by
    have : (a : ℝ) ≤ d := by exact_mod_cast had
    linarith
  apply mul_left_cancel₀ hne
  rw [h]
  ring

theorem euclidean_sard : euclidean_sardType := by
  intro d a r U f hr hU hf
  have hr₁ : (1 : ℕ∞ω) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have he : {x ∈ U | ¬ Surjective (fderiv ℝ f x)} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 ?_
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
    simp [he]
  rcases lt_or_ge d a with hda | had
  · exact measure_mono_null (image_mono (fun _ hx => hx.1))
      (euclidean_image_null_of_lt hda hU (hf.of_le hr₁))
  · let S := {x ∈ U | ¬ Surjective (fderiv ℝ f x)}
    have hdiff (x : Euclidean d) (hx : x ∈ S) :
        ContDiffPointwiseHolderAt (d - a + 1) 0 f x := by
      rw [ContDiffPointwiseHolderAt.zero_exponent_iff]
      exact (hf.contDiffAt (hU.mem_nhds hx.1)).of_le (by exact_mod_cast hr)
    have hrank (x : Euclidean d) (hx : x ∈ S) :
        Module.finrank ℝ (fderiv ℝ f x).range ≤ a - 1 := by
      have hn : (fderiv ℝ f x).range ≠ ⊤ :=
        fun h => hx.2 (LinearMap.range_eq_top.mp h)
      have hlt := Submodule.finrank_lt hn
      rw [finrank_euclidean] at hlt
      omega
    have hp : a - 1 < Module.finrank ℝ (Euclidean d) := by
      rw [finrank_euclidean]
      omega
    have hnull :=
      hausdorffMeasure_sardMoreiraBound_image_null_of_finrank_le hp (Nat.succ_ne_zero (d - a))
        hdiff hrank
    rw [finrank_euclidean, moreira_exponent ha had] at hnull
    rw [← hausdorffMeasure_pi_real (ι := Fin a), Fintype.card_fin]
    exact hnull

section Charts

variable {d a : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] [SecondCountableTopology M]
  {A : Set (ModelChart d k M)} {B : Set (ModelChart a l N)} {f : M → N}

private theorem atlas_one {r : ℕ∞} (hr : 1 ≤ r)
    {n : ℕ} {j : ModelKind} {X : Type*} [TopologicalSpace X]
    {C : Set (ModelChart n j X)} (hC : IsContDiffAtlas r C) : IsContDiffAtlas 1 C := by
  refine ⟨hC.1, fun e he c hc => ?_⟩
  obtain ⟨h₁, h₂⟩ := hC.2 e he c hc
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := h₁ x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hr), heq⟩
  · intro x hx
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := h₂ x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hr), heq⟩

private theorem map_at_one {r : ℕ∞} (hr : 1 ≤ r) {p : M}
    (hf : ManifoldContDiffAt r A B f p) : ManifoldContDiffAt 1 A B f p := by
  refine ⟨hf.1, ?_⟩
  intro e he c hc hp hfp
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := hf.2 e he c hc hp hfp
  exact ⟨U, hU, hpU, F, hF.of_le (by exact_mod_cast hr), heq⟩

/-- Fix a target chart. Each source point mapping to it has an open patch where
one ambient extension computes the chart expression. Shrinking the patch lets
the same extension be used as a germ at every point there. -/
private theorem exists_extension_patch {r : ℕ∞} (hf : ManifoldContDiff r A B f)
    {e : ModelChart d k M} (he : e ∈ A) {c : ModelChart a l N} (hc : c ∈ B)
    {p : M} (hp : p ∈ e.source) (hfp : f p ∈ c.source) :
    ∃ (U : Set (Euclidean d)) (V : Set M) (F : Euclidean d → Euclidean a),
      IsOpen U ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧ ContDiffOn ℝ r F U ∧
      ∀ x ∈ V, (e x).val ∈ U ∧ F (e x).val = (c (f x)).val := by
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := (hf p).2 e he c hc hp hfp
  obtain ⟨W, hWeq, hW, hpW⟩ := mem_nhds_iff.mp heq
  let V := (e.source ∩ e ⁻¹' (Subtype.val ⁻¹' U)) ∩ W
  exact ⟨U, V, F, hU, (e.isOpen_inter_preimage (hU.preimage continuous_subtype_val)).inter hW,
    ⟨⟨hp, hpU⟩, hpW⟩, fun _ hx => hx.1.1, hF, fun x hx => ⟨hx.1.2, hWeq hx.2⟩⟩

private theorem chart_image_preimage {s : Set M} (c : ModelChart a l N) :
    (fun q => (c q).val) '' ((f '' s) ∩ c.source) =
      (fun p => (c (f p)).val) '' (s ∩ f ⁻¹' c.source) := by
  ext z
  constructor
  · rintro ⟨q, ⟨⟨p, hp, rfl⟩, hfp⟩, rfl⟩
    exact ⟨p, ⟨hp, hfp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hfp⟩, rfl⟩
    exact ⟨f p, ⟨⟨p, hp, rfl⟩, hfp⟩, rfl⟩

theorem manifold_image_null_of_lt : manifold_image_null_of_ltType.{u,v} := by
  intro d a k l M N _ _ _ _ _ _ A B f hda hA _ hf c hc
  rw [Specs.Geo06.ManifoldChartNullSets.NullInChartValue, ← image_univ, chart_image_preimage]
  apply image_null_of_open_patches
  intro p hp
  obtain ⟨e, he, hep⟩ := hA.1 p
  obtain ⟨U, V, F, hU, hV, hpV, _, hF, heq⟩ := exists_extension_patch hf he hc hep hp.2
  refine ⟨V, hV, hpV, measure_mono_null ?_ (euclidean_image_null_of_lt hda hU hF)⟩
  rintro z ⟨x, hx, rfl⟩
  exact ⟨(e x).val, (heq x hx.2).1, (heq x hx.2).2⟩

theorem manifold_sard :
    manifold_sardType.{u,v} := by
  intro d a r k l M N _ _ _ _ _ _ A B f hr hA hB hf c hc
  have hr₁ : (1 : ℕ∞) ≤ (r : ℕ∞) := by
    exact_mod_cast (show 1 ≤ r by omega)
  have hA₁ := atlas_one hr₁ hA
  have hB₁ := atlas_one hr₁ hB
  rw [Specs.Geo06.ManifoldChartNullSets.NullInChartValue, chart_image_preimage]
  apply image_null_of_open_patches
  intro p hp
  obtain ⟨e, he, hep⟩ := hA.1 p
  obtain ⟨U, V, F, hU, hV, hpV, hVe, hF, heq⟩ := exists_extension_patch hf he hc hep hp.2
  refine ⟨V, hV, hpV, measure_mono_null ?_ (euclidean_sard hr hU hF)⟩
  rintro z ⟨x, hx, rfl⟩
  have hxU := (heq x hx.2).1
  refine ⟨(e x).val, ⟨hxU, ?_⟩, (heq x hx.2).2⟩
  intro hsurj
  apply hx.1.1
  have hxE := hVe hx.2
  have hF' : ContDiffAt ℝ 1 F (e x).val :=
    (hF.of_le (by exact_mod_cast hr₁)).contDiffAt (hU.mem_nhds hxU)
  have hD : chartDerivative e c f x = fderiv ℝ F (e x).val :=
    coordinateDerivative_eq e _ x hxE _
      ⟨F, hF'.differentiableAt_one.hasFDerivAt,
        by filter_upwards [hV.mem_nhds hx.2] with y hy using (heq y hy).2⟩
  apply (Geo06.ManifoldMapClasses.chart_invariants hA₁ hB₁ f x
    (map_at_one hr₁ (hf x)) e c he hc hxE hx.1.2).2.2.mpr
  rwa [hD]

end Charts
end Geo06.FiniteRegularitySard
