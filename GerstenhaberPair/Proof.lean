/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot

/-!
# Gerstenhaber's Theorem (1961) via Wadsworth's Proof (1990)

If $A$ and $B$ are commuting $n \times n$ matrices over an arbitrary field $K$, then the unital
$K$-algebra $K[A, B]$ they generate has dimension at most $n$.

Following Wadsworth (1990), we view $V = K^n$ as a finitely generated torsion $K[X]$-module via
$X \cdot v = A v$, extract invariant factors $f_1 \mid f_2 \mid \dots \mid f_r$ with
$\sum_{i=1}^r \deg f_i = n$, lift $B|_{f_k(A) V}$ to an $(r - k) \times (r - k)$ matrix over
$K[X]$ and apply the adjugate identity (Cayley–Hamilton) to obtain $g_k(X, Y)$ monic in $Y$ of
degree $r - k$ with $f_k(A) g_k(A, B) = 0$. Reducing modulo these relations spans $K[A, B]$ by at
most $\sum_{i=1}^r \deg f_i = n$ monomials $A^a B^j$.
-/

namespace GerstenhaberProof

open Polynomial Matrix
open scoped DirectSum

section MonicCoprime

variable {K : Type*} [Field K]

private lemma associated_monic_eq {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := by
  rcases h with ⟨u, rfl⟩
  have hu : (u : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hc : (u : K[X]) = C ((u : K[X]).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu
  have hlc : (p * (u : K[X])).leadingCoeff = p.leadingCoeff * (u : K[X]).coeff 0 := by
    conv_lhs => rw [hc]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  rw [hq.leadingCoeff, hp.leadingCoeff, one_mul] at hlc
  rw [hc, ← hlc, map_one, mul_one]

private lemma isCoprime_of_monic_irreducible_ne {p q : K[X]}
    (hp : p.Monic) (hpi : Irreducible p) (hq : q.Monic) (hqi : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q := by
  classical
  let d := EuclideanDomain.gcd p q
  have hdp : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hdq : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  obtain ⟨c, hc⟩ := hdp
  rcases hpi.isUnit_or_isUnit hc with hdu | hcu
  · obtain ⟨u, hu⟩ := hdu
    refine ⟨(↑u⁻¹ : K[X]) * EuclideanDomain.gcdA p q, (↑u⁻¹ : K[X]) * EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    calc
      (↑u⁻¹ : K[X]) * EuclideanDomain.gcdA p q * p +
          (↑u⁻¹ : K[X]) * EuclideanDomain.gcdB p q * q
          = (↑u⁻¹ : K[X]) * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by
            ring
      _ = (↑u⁻¹ : K[X]) * d := by rw [← hbez]
      _ = (↑u⁻¹ : K[X]) * (u : K[X]) := by rw [hu]
      _ = 1 := Units.inv_mul u
  · exfalso
    have hadp : Associated d p := ⟨hcu.unit, by simpa using hc.symm⟩
    have hpdq : p ∣ q := hadp.symm.dvd.trans hdq
    obtain ⟨c', hc'⟩ := hpdq
    rcases hqi.isUnit_or_isUnit hc' with h3 | h4
    · exact hpi.not_isUnit h3
    · exact hne (associated_monic_eq hp hq ⟨h4.unit, by simpa using hc'.symm⟩)

private lemma monic_normalize (p : K[X]) (hp : p ≠ 0) :
    (p * C p.leadingCoeff⁻¹).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma associated_monic_normalize (p : K[X]) (hp : p ≠ 0) :
    Associated p (p * C p.leadingCoeff⁻¹) := by
  have hne : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hu : IsUnit (C p.leadingCoeff⁻¹ : K[X]) := (isUnit_iff_ne_zero.mpr hne).map C
  exact ⟨hu.unit, rfl⟩

private lemma quot_smul_one_eq_zero_of_dvd {g h : K[X]} (hdvd : g ∣ h) :
    h • (1 : K[X] ⧸ (K[X] ∙ g)) = 0 := by
  change h • (Submodule.Quotient.mk (1 : K[X]) : K[X] ⧸ (K[X] ∙ g)) = 0
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton]
  obtain ⟨c, rfl⟩ := hdvd
  exact ⟨c, mul_comm c g⟩

end MonicCoprime

section InvariantFactors

variable {K : Type*} [Field K]

/-- From a finitely generated torsion `K[X]`-module `M` of finite `K`-dimension, construct
monic polynomials `f : Fin r → K[X]` with `f i ∣ f j` for `i ≤ j`, generators `v : Fin r → M`
spanning `M` over `K[X]` with `f i • v i = 0`, and `∑ i, (f i).natDegree = Module.finrank K M`. -/
private lemma exists_invariant_factors
    {M : Type*} [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [Module.Finite K M] [Module.Finite K[X] M] (hTor : Module.IsTorsion K[X] M) :
    ∃ (r : ℕ) (f : Fin r → K[X]) (v : Fin r → M),
      (∀ i, (f i).Monic) ∧
      (∀ i j : Fin r, i ≤ j → f i ∣ f j) ∧
      (∀ i, f i • v i = 0) ∧
      Submodule.span K[X] (Set.range v) = ⊤ ∧
      ∑ i : Fin r, (f i).natDegree = Module.finrank K M := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨iso⟩⟩ := Module.equiv_directSum_of_isTorsion (R := K[X]) (M := M) hTor
  let q : ι → K[X] := fun i => p i * C (p i).leadingCoeff⁻¹
  have hq_monic : ∀ i, (q i).Monic := fun i => monic_normalize (p i) (hp i).ne_zero
  have hq_assoc : ∀ i, Associated (p i) (q i) := fun i =>
    associated_monic_normalize (p i) (hp i).ne_zero
  have hq_irr : ∀ i, Irreducible (q i) := fun i => (hq_assoc i).irreducible (hp i)
  have hq_deg : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    dsimp [q]
    have hne : (p i).leadingCoeff⁻¹ ≠ 0 :=
      inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hp i).ne_zero)
    exact Polynomial.natDegree_mul_C hne
  let P : Finset K[X] := Finset.univ.image q
  have hP_monic : ∀ π ∈ P, π.Monic := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨i, _, rfl⟩
    exact hq_monic i
  have hP_irr : ∀ π ∈ P, Irreducible π := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨i, _, rfl⟩
    exact hq_irr i
  let S : K[X] → Finset ι := fun π => Finset.univ.filter (fun i => q i = π)
  let L : K[X] → List ι := fun π => (S π).toList.mergeSort (fun i j => decide (e i ≤ e j))
  have hL_perm : ∀ π, (L π).Perm (S π).toList := fun π => List.mergeSort_perm _ _
  have hL_mem : ∀ π i, i ∈ L π ↔ q i = π := fun π i => by
    rw [(hL_perm π).mem_iff, Finset.mem_toList, Finset.mem_filter]
    simp
  have hL_sorted : ∀ π, (L π).Pairwise (fun i j => e i ≤ e j) := by
    intro π
    have hpw := List.pairwise_mergeSort (le := fun i j : ι => decide (e i ≤ e j))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; rcases le_total (e a) (e b) with h | h <;> simp [h])
      (S π).toList
    exact hpw.imp (by intro a b h; exact of_decide_eq_true h)
  let r : ℕ := P.sup (fun π => (L π).length)
  have hlen_le_r : ∀ π ∈ P, (L π).length ≤ r := fun π hπ =>
    Finset.le_sup (f := fun π => (L π).length) hπ
  let slot : K[X] → Fin r → Option ι := fun π k =>
    if h : r - (L π).length ≤ k.val then (L π)[k.val - (r - (L π).length)]? else none
  let expAt : K[X] → Fin r → ℕ := fun π k =>
    match slot π k with
    | none => 0
    | some i => e i
  have hslot_some : ∀ (π : K[X]) (hπ : π ∈ P) (k : Fin r) (h : r - (L π).length ≤ k.val),
      slot π k = some ((L π)[k.val - (r - (L π).length)]'(by have := hlen_le_r π hπ; omega)) := by
    intro π hπ k h
    have hlt : k.val - (r - (L π).length) < (L π).length := by have := hlen_le_r π hπ; omega
    dsimp only [slot]
    rw [dif_pos h, List.getElem?_eq_getElem hlt]
  have hslot_mem : ∀ π k i, slot π k = some i → q i = π := by
    intro π k i hi
    simp only [slot] at hi
    split_ifs at hi with h
    exact (hL_mem π i).mp (List.mem_of_getElem? hi)
  have hexp_mono : ∀ π ∈ P, ∀ {k₁ k₂ : Fin r}, k₁ ≤ k₂ → expAt π k₁ ≤ expAt π k₂ := by
    intro π hπ k₁ k₂ hk
    dsimp only [expAt]
    by_cases h1 : r - (L π).length ≤ k₁.val
    · have h2 : r - (L π).length ≤ k₂.val := le_trans h1 hk
      rw [hslot_some π hπ k₁ h1, hslot_some π hπ k₂ h2]
      have hidx : k₁.val - (r - (L π).length) ≤ k₂.val - (r - (L π).length) := by omega
      rcases lt_or_eq_of_le hidx with hlt | heq
      · exact List.pairwise_iff_getElem.mp (hL_sorted π) _ _ _ _ hlt
      · simp [heq]
    · have hnone : slot π k₁ = none := dif_neg h1
      rw [hnone]
      exact Nat.zero_le _
  let f : Fin r → K[X] := fun k => ∏ π ∈ P, π ^ expAt π k
  let D := ⨁ i : ι, K[X] ⧸ (K[X] ∙ (p i ^ e i))
  let u : Fin r → D := fun k =>
    ∑ π ∈ P, match slot π k with
      | none => 0
      | some i => DirectSum.lof K[X] ι (fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))) i 1
  refine ⟨r, f, fun k => iso.symm (u k), ?_, ?_, ?_, ?_, ?_⟩
  · -- Monic
    intro k
    exact Polynomial.monic_prod_of_monic P _ (fun π hπ => (hP_monic π hπ).pow _)
  · -- Divisibility chain
    intro k₁ k₂ hk
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun π hπ => pow_dvd_pow π (hexp_mono π hπ hk))
  · -- f k • v k = 0
    intro k
    rw [← map_smul, map_eq_zero_iff iso.symm iso.symm.injective]
    dsimp [u]
    rw [Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro π hπ
    cases hsk : slot π k with
    | none => simp
    | some i =>
      rw [← map_smul]
      have hqi : q i = π := hslot_mem π k i hsk
      have hexp : expAt π k = e i := by simp [expAt, hsk]
      have hdvd1 : p i ^ e i ∣ q i ^ e i := pow_dvd_pow_of_dvd (hq_assoc i).dvd (e i)
      have hdvd2 : π ^ expAt π k ∣ f k := Finset.dvd_prod_of_mem _ hπ
      have hdvd : p i ^ e i ∣ f k := by
        rw [hexp, ← hqi] at hdvd2
        exact dvd_trans hdvd1 hdvd2
      rw [quot_smul_one_eq_zero_of_dvd hdvd, map_zero]
  · -- span K[X] (range v) = ⊤
    have hspan_u : Submodule.span K[X] (Set.range u) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x = ∑ i : ι, DirectSum.lof K[X] ι (fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))) i (x i) :=
        (DirectSum.sum_support_of x).symm.trans (Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => by simp [DFinsupp.notMem_support_iff.mp hi]))
      rw [hx]
      apply Submodule.sum_mem
      intro i _
      obtain ⟨r₀, hr₀⟩ := Submodule.Quotient.mk_surjective _ (x i)
      have hxi : x i = r₀ • (1 : K[X] ⧸ (K[X] ∙ (p i ^ e i))) := by
        change x i = r₀ • (Submodule.Quotient.mk (1 : K[X]) : K[X] ⧸ (K[X] ∙ (p i ^ e i)))
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hr₀]
      rw [hxi, map_smul]
      apply Submodule.smul_mem
      let π₀ := q i
      have hπ₀ : π₀ ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hiL : i ∈ L π₀ := (hL_mem π₀ i).mpr rfl
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hiL
      let k : Fin r := ⟨r - (L π₀).length + idx, by have := hlen_le_r π₀ hπ₀; omega⟩
      have hslot_i : slot π₀ k = some i := by
        have hkge : r - (L π₀).length ≤ k.val := by dsimp [k]; omega
        rw [hslot_some π₀ hπ₀ k hkge]
        congr 1
        have hsub : k.val - (r - (L π₀).length) = idx := by dsimp [k]; omega
        simp [hsub, hidx_eq]
      let g : K[X] := ∏ π ∈ P.erase π₀, π ^ expAt π k
      have hcop : IsCoprime (π₀ ^ e i) g := by
        apply IsCoprime.prod_right
        intro π hπ
        have hne : π₀ ≠ π := (Finset.mem_erase.mp hπ).1.symm
        have hπP : π ∈ P := (Finset.mem_erase.mp hπ).2
        exact ((isCoprime_of_monic_irreducible_ne (hP_monic π₀ hπ₀) (hP_irr π₀ hπ₀)
          (hP_monic π hπP) (hP_irr π hπP) hne).pow_left).pow_right
      obtain ⟨a, b, hab⟩ := hcop
      have hbg_u : (b * g) • u k =
          DirectSum.lof K[X] ι (fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))) i 1 := by
        dsimp only [u]
        rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ hπ₀]
        have hterm0 : (b * g) • (match slot π₀ k with
            | none => 0
            | some j => DirectSum.lof K[X] ι (fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))) j 1) =
            DirectSum.lof K[X] ι (fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))) i 1 := by
          rw [hslot_i, ← map_smul]
          congr 1
          have h1 : b * g = 1 - a * (π₀ ^ e i) := eq_sub_of_add_eq' hab
          rw [h1, sub_smul, one_smul]
          have hdvd : p i ^ e i ∣ a * (π₀ ^ e i) :=
            dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq_assoc i).dvd (e i)) a
          rw [quot_smul_one_eq_zero_of_dvd hdvd, sub_zero]
        have hrest : ∑ π ∈ P.erase π₀, (b * g) • (match slot π k with
            | none => 0
            | some j => DirectSum.lof K[X] ι (fun i => K[X] ⧸ (K[X] ∙ (p i ^ e i))) j 1) = 0 := by
          apply Finset.sum_eq_zero
          intro π hπ
          cases hsk : slot π k with
          | none => simp
          | some j =>
            rw [← map_smul]
            have hqj : q j = π := hslot_mem π k j hsk
            have hexp : expAt π k = e j := by simp [expAt, hsk]
            have hdvd1 : p j ^ e j ∣ q j ^ e j := pow_dvd_pow_of_dvd (hq_assoc j).dvd (e j)
            have hdvd2 : π ^ expAt π k ∣ g := Finset.dvd_prod_of_mem _ hπ
            have hdvd : p j ^ e j ∣ b * g := by
              rw [hexp, ← hqj] at hdvd2
              exact dvd_mul_of_dvd_right (dvd_trans hdvd1 hdvd2) b
            rw [quot_smul_one_eq_zero_of_dvd hdvd, map_zero]
        rw [hterm0, hrest, add_zero]
      rw [← hbg_u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hmap := congrArg (Submodule.map iso.symm.toLinearMap) hspan_u
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at hmap
    exact hmap
  · -- ∑ k, (f k).natDegree = Module.finrank K M
    have hf_deg : ∀ k : Fin r, (f k).natDegree = ∑ π ∈ P, expAt π k * π.natDegree := by
      intro k
      dsimp [f]
      rw [Polynomial.natDegree_prod_of_monic P _ (fun π hπ => (hP_monic π hπ).pow _)]
      refine Finset.sum_congr rfl fun π hπ => ?_
      exact (hP_monic π hπ).natDegree_pow (expAt π k)
    have hsum_exp : ∀ π ∈ P, ∑ k : Fin r, expAt π k = ∑ i ∈ S π, e i := by
      intro π hπ
      have hlen := hlen_le_r π hπ
      let m := (L π).length
      have hfilt : ∑ k : Fin r, expAt π k =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r => r - m ≤ k.val), expAt π k := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hnone : slot π k = none := dif_neg hk
        simp [expAt, hnone]
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin r => r - m ≤ k.val), expAt π k =
          ∑ j : Fin m, e ((L π)[j.val]'j.isLt) := by
        symm
        refine Finset.sum_nbij (fun j : Fin m => ⟨r - m + j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; simp; omega
        · intro j₁ _ j₂ _ h
          ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.val - (r - m), by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
        · intro j _
          have hk : r - m ≤ r - m + j.val := by omega
          simp only [expAt, hslot_some π hπ ⟨r - m + j.val, by omega⟩ hk]
          congr 2; omega
      have hlist : ∑ j : Fin m, e ((L π)[j.val]'j.isLt) = ((L π).map e).sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [m]
        · intro a ha1 ha2; simp
      have hsum_toList : ((S π).toList.map e).sum = ∑ i ∈ S π, e i := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hfilt, hbij, hlist, ((hL_perm π).map e).sum_eq, hsum_toList]
    have : ∀ i : ι, Module.Finite K (K[X] ⧸ (K[X] ∙ (p i ^ e i))) := fun i =>
      (AdjoinRoot.powerBasis (pow_ne_zero (e i) (hp i).ne_zero)).finite
    have hfinrank_M : Module.finrank K M = ∑ i : ι, (p i ^ e i).natDegree := by
      have h1 : Module.finrank K M = Module.finrank K D :=
        (iso.restrictScalars K).finrank_eq
      rw [h1, Module.finrank_directSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact finrank_quotient_span_eq_natDegree
    calc
      ∑ k : Fin r, (f k).natDegree
          = ∑ k : Fin r, ∑ π ∈ P, expAt π k * π.natDegree :=
            Finset.sum_congr rfl (fun k _ => hf_deg k)
      _ = ∑ π ∈ P, (∑ k : Fin r, expAt π k) * π.natDegree := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun π _ => by rw [Finset.sum_mul]
      _ = ∑ π ∈ P, (∑ i ∈ S π, e i) * π.natDegree :=
            Finset.sum_congr rfl (fun π hπ => by rw [hsum_exp π hπ])
      _ = ∑ π ∈ P, ∑ i ∈ S π, e i * (q i).natDegree := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : ι, e i * (q i).natDegree := by
            rw [← Finset.sum_biUnion]
            · congr 1
              ext i
              simp [S, P]
            · intro π₁ _ π₂ _ hne
              change Disjoint (S π₁) (S π₂)
              rw [Finset.disjoint_left]
              intro i h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = ∑ i : ι, (p i ^ e i).natDegree := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hq_deg i, Polynomial.natDegree_pow]
      _ = Module.finrank K M := hfinrank_M.symm

end InvariantFactors

section Wadsworth

variable {K : Type*} [Field K]

/-- Given commuting `n × n` matrices `A` and `B`, construct the `K`-algebra homomorphism
`(K[X])[Y] →ₐ[K] Matrix (Fin n) (Fin n) K` sending `C X ↦ A` and `X ↦ B`. -/
private noncomputable def evalAB {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B) :
    K[X][X] →ₐ[K] Matrix (Fin n) (Fin n) K :=
  Polynomial.eval₂AlgHom (Polynomial.aeval A) B fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact hp.add_left hq
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      exact (show Commute (algebraMap K _ c) B from Algebra.commutes c B).mul_left
        (hAB.pow_left k)

private lemma evalAB_C {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B) (p : K[X]) :
    evalAB A B hAB (C p) = Polynomial.aeval A p := by
  simp [evalAB]

private lemma evalAB_X {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B) :
    evalAB A B hAB X = B := by
  simp [evalAB]

/-- Adjugate/Cayley–Hamilton lemma for an `R`-linear endomorphism `T` on a submodule generated by
`w : Fin d → M`: if `T (w j) = ∑ i, C i j • w i`, then `C.transpose.charpoly` evaluated at `T`
annihilates every `w l`. -/
private lemma charpoly_aeval_apply_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {d : ℕ} (T : M →ₗ[R] M) (w : Fin d → M) (C : Matrix (Fin d) (Fin d) R)
    (hTw : ∀ j : Fin d, T (w j) = ∑ i : Fin d, C i j • w i) (l : Fin d) :
    Polynomial.aeval T C.transpose.charpoly (w l) = 0 := by
  let ev : R[X] →ₐ[R] Module.End R M := Polynomial.aeval T
  let A : Matrix (Fin d) (Fin d) R[X] := Matrix.charmatrix C.transpose
  have hrow : ∀ j : Fin d, ∑ i : Fin d, ev (A j i) (w i) = 0 := by
    intro j
    have h1 : ∑ i : Fin d, ev (A j i) (w i) =
        ∑ i : Fin d, (ev (Matrix.scalar (Fin d) X j i) (w i) -
          ev (C.transpose.map Polynomial.C j i) (w i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ev (Matrix.scalar (Fin d) X j i - C.transpose.map Polynomial.C j i) (w i) = _
      rw [map_sub, LinearMap.sub_apply]
    rw [h1, Finset.sum_sub_distrib]
    have hdiag : ∑ i : Fin d, ev (Matrix.scalar (Fin d) X j i) (w i) = T (w j) := by
      rw [Finset.sum_eq_single j]
      · simp [ev, Matrix.scalar_apply]
      · intro i _ hij
        simp [ev, Matrix.scalar_apply, hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hoff : ∑ i : Fin d, ev (C.transpose.map Polynomial.C j i) (w i) =
        ∑ i : Fin d, C i j • w i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ev, Matrix.map_apply, Matrix.transpose_apply, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
    rw [hdiag, hoff, hTw j, sub_self]
  have hmul : ∑ j : Fin d, ev (A.adjugate l j) (∑ i : Fin d, ev (A j i) (w i)) = 0 := by
    simp [hrow]
  have hswap : ∑ j : Fin d, ev (A.adjugate l j) (∑ i : Fin d, ev (A j i) (w i)) =
      ∑ i : Fin d, ev ((A.adjugate * A) l i) (w i) := by
    calc
      ∑ j : Fin d, ev (A.adjugate l j) (∑ i : Fin d, ev (A j i) (w i))
          = ∑ j : Fin d, ∑ i : Fin d, ev (A.adjugate l j * A j i) (w i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, Module.End.mul_apply]
      _ = ∑ i : Fin d, ∑ j : Fin d, ev (A.adjugate l j * A j i) (w i) := Finset.sum_comm
      _ = ∑ i : Fin d, ev ((A.adjugate * A) l i) (w i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mul_apply, map_sum, LinearMap.sum_apply]
  rw [hswap, Matrix.adjugate_mul] at hmul
  have hres : ∑ i : Fin d, ev ((A.det • (1 : Matrix (Fin d) (Fin d) R[X])) l i) (w i) =
      ev A.det (w l) := by
    rw [Finset.sum_eq_single l]
    · simp [Matrix.smul_apply, Matrix.one_apply_eq]
    · intro i _ hil
      simp [Matrix.smul_apply, Matrix.one_apply_ne hil.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hres] at hmul
  exact hmul

/-- Compatibility between `Polynomial.aeval T_B` on `Module.AEval' (Matrix.toLin' A)` and
`evalAB A B hAB` on matrices. -/
private lemma aeval_TB_eq_toLin_evalAB {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B)
    (T_B : Module.AEval' (Matrix.toLin' A) →ₗ[K[X]] Module.AEval' (Matrix.toLin' A))
    (hTB_apply : ∀ m, (Module.AEval'.of (Matrix.toLin' A)).symm (T_B m) =
      Matrix.toLin' B ((Module.AEval'.of (Matrix.toLin' A)).symm m))
    (g : K[X][X]) (m : Module.AEval' (Matrix.toLin' A)) :
    (Module.AEval'.of (Matrix.toLin' A)).symm (Polynomial.aeval T_B g m) =
      Matrix.toLin' (evalAB A B hAB g) ((Module.AEval'.of (Matrix.toLin' A)).symm m) := by
  let φ := Matrix.toLin' A
  have haeval_toLin : ∀ p : K[X], Polynomial.aeval φ p = Matrix.toLin' (Polynomial.aeval A p) :=
    fun p => Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A p
  induction g using Polynomial.induction_on' generalizing m with
  | add g₁ g₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, h₁ m, h₂ m]
  | monomial j p =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply]
    have hpow : ∀ (k : ℕ) (x : Module.AEval' φ),
        (Module.AEval'.of φ).symm ((T_B ^ k) x) =
          Matrix.toLin' (B ^ k) ((Module.AEval'.of φ).symm x) := by
      intro k
      induction k with
      | zero => intro x; simp [Matrix.toLin'_one]
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hTB_apply, ih, pow_succ', Matrix.toLin'_mul,
          LinearMap.comp_apply]
    have hp : ∀ (x : Module.AEval' φ),
        (Module.AEval'.of φ).symm ((algebraMap K[X] (Module.End K[X] (Module.AEval' φ)) p) x) =
          Matrix.toLin' (Polynomial.aeval A p) ((Module.AEval'.of φ).symm x) := by
      intro x
      change (Module.AEval'.of φ).symm (p • x) = _
      rw [Module.AEval.of_symm_smul]
      change (Polynomial.aeval φ p) ((Module.AEval'.of φ).symm x) = _
      rw [haeval_toLin]
    rw [hp, hpow]
    have hΦmon : evalAB A B hAB (Polynomial.monomial j p) = Polynomial.aeval A p * B ^ j := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalAB_C, evalAB_X]
    rw [hΦmon, Matrix.toLin'_mul, LinearMap.comp_apply]

/-- For each `k ≤ r`, construct a monic polynomial `g_k ∈ K[X][Y]` of degree `r - k` such that
`evalAB A B hAB (C f_k * g_k) = 0`. -/
private lemma exists_annihilator_step {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B)
    (T_B : Module.AEval' (Matrix.toLin' A) →ₗ[K[X]] Module.AEval' (Matrix.toLin' A))
    (hTB_apply : ∀ m, (Module.AEval'.of (Matrix.toLin' A)).symm (T_B m) =
      Matrix.toLin' B ((Module.AEval'.of (Matrix.toLin' A)).symm m))
    (f : Fin r → K[X]) (v : Fin r → Module.AEval' (Matrix.toLin' A))
    (hf_dvd : ∀ i j : Fin r, i ≤ j → f i ∣ f j)
    (hfv : ∀ i, f i • v i = 0)
    (hv_span : Submodule.span K[X] (Set.range v) = ⊤)
    (k : ℕ) (hk : k ≤ r) :
    ∃ g : K[X][X], g.Monic ∧ g.natDegree = r - k ∧
      evalAB A B hAB (C (if h0 : k = 0 then (1 : K[X]) else f ⟨k - 1, by omega⟩) * g) = 0 := by
  classical
  let φ := Matrix.toLin' A
  let M := Module.AEval' φ
  let fk : K[X] := if h0 : k = 0 then 1 else f ⟨k - 1, by omega⟩
  let d := r - k
  let w : Fin d → M := fun j => fk • v ⟨k + j.val, by omega⟩
  have hfk_mem : ∀ m : M, fk • m ∈ Submodule.span K[X] (Set.range w) := by
    intro m
    have hm : m ∈ Submodule.span K[X] (Set.range v) := by rw [hv_span]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hm
    rw [← hc, Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [smul_comm]
    by_cases hi : i.val < k
    · have hne0 : k ≠ 0 := by omega
      have hdvd : f i ∣ fk := by
        dsimp [fk]
        rw [dif_neg hne0]
        exact hf_dvd i ⟨k - 1, by omega⟩ (by show i.val ≤ k - 1; omega)
      obtain ⟨q, hq⟩ := hdvd
      have hzero : fk • v i = 0 := by rw [hq, mul_comm, mul_smul, hfv i, smul_zero]
      rw [hzero, smul_zero]
      exact Submodule.zero_mem _
    · have hmem : fk • v i ∈ Set.range w := ⟨⟨i.val - k, by omega⟩, by
        dsimp [w]; congr 2; ext; dsimp; omega⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have hTBw : ∀ j : Fin d, ∃ row : Fin d → K[X], T_B (w j) = ∑ i : Fin d, row i • w i := by
    intro j
    have hmem : T_B (w j) ∈ Submodule.span K[X] (Set.range w) := by
      dsimp [w]
      rw [map_smul]
      exact hfk_mem _
    obtain ⟨row, hrow⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hmem
    exact ⟨row, hrow.symm⟩
  choose row hrow using hTBw
  let Cmat : Matrix (Fin d) (Fin d) K[X] := fun i j => row j i
  let g : K[X][X] := Cmat.transpose.charpoly
  refine ⟨g, Matrix.charpoly_monic _, ?_, ?_⟩
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [map_zero, LinearMap.zero_apply]
    let m : M := Module.AEval'.of φ x
    have hmem : fk • m ∈ Submodule.span K[X] (Set.range w) := hfk_mem m
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hmem
    have hann : Polynomial.aeval T_B g (fk • m) = 0 := by
      rw [← hc, map_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [map_smul, charpoly_aeval_apply_eq_zero T_B w Cmat (fun j => hrow j) l, smul_zero]
    rw [map_mul, evalAB_C]
    have hcomm : Polynomial.aeval A fk * evalAB A B hAB g =
        evalAB A B hAB g * Polynomial.aeval A fk := by
      rw [← evalAB_C A B hAB fk, ← map_mul, ← map_mul, mul_comm]
    rw [hcomm, Matrix.toLin'_mul, LinearMap.comp_apply]
    have haeval_toLin : Polynomial.aeval φ fk = Matrix.toLin' (Polynomial.aeval A fk) :=
      Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A fk
    have h1 : Matrix.toLin' (Polynomial.aeval A fk) x = (Module.AEval'.of φ).symm (fk • m) := by
      rw [Module.AEval.of_symm_smul]
      change _ = (Polynomial.aeval φ fk) ((Module.AEval'.of φ).symm m)
      rw [haeval_toLin]; rfl
    rw [h1, ← aeval_TB_eq_toLin_evalAB A B hAB T_B hTB_apply g (fk • m), hann, map_zero]

/-- Reduction step of Wadsworth's proof: given monic polynomials `f : Fin r → K[X]` and
annihilators `g k` monic of degree `r - k` satisfying `evalAB A B hAB (C f_k * g_k) = 0`,
the image of `evalAB A B hAB` lies in the `K`-span of `{A^a B^j | j < r, a < deg f_{r-1-j}}`. -/
private lemma evalAB_mem_monomial_span {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B)
    (f : Fin r → K[X]) (hf_monic : ∀ i, (f i).Monic)
    (g : (k : ℕ) → k ≤ r → K[X][X])
    (hg_monic : ∀ k (hk : k ≤ r), (g k hk).Monic)
    (hg_deg : ∀ k (hk : k ≤ r), (g k hk).natDegree = r - k)
    (hg_zero : ∀ k (hk : k ≤ r),
      evalAB A B hAB (C (if h0 : k = 0 then (1 : K[X]) else f ⟨k - 1, by omega⟩) * g k hk) = 0)
    (hdeg_sum : ∑ i : Fin r, (f i).natDegree = n) :
    ∃ S : Finset (Matrix (Fin n) (Fin n) K),
      S.card ≤ n ∧
      ∀ P : K[X][X], evalAB A B hAB P ∈ Submodule.span K (S : Set _) := by
  classical
  let Φ := evalAB A B hAB
  let fExt : ∀ k : ℕ, k ≤ r → K[X] := fun k hk =>
    if h0 : k = 0 then 1 else f ⟨k - 1, by omega⟩
  have hfExt_monic : ∀ k (hk : k ≤ r), (fExt k hk).Monic := by
    intro k hk; dsimp [fExt]; split_ifs
    · exact Polynomial.monic_one
    · exact hf_monic _
  let pairs : Finset (Σ j : Fin r, Fin (f ⟨r - 1 - j.val, by omega⟩).natDegree) := Finset.univ
  let gen : (Σ j : Fin r, Fin (f ⟨r - 1 - j.val, by omega⟩).natDegree) → Matrix (Fin n) (Fin n) K :=
    fun ⟨j, a⟩ => A ^ a.val * B ^ j.val
  let S_mat : Finset (Matrix (Fin n) (Fin n) K) := pairs.image gen
  have hS_card : S_mat.card ≤ n := by
    calc
      S_mat.card ≤ pairs.card := Finset.card_image_le
      _ = ∑ j : Fin r, (f ⟨r - 1 - j.val, by omega⟩).natDegree := by
            simp [pairs, Fintype.card_sigma]
      _ = ∑ i : Fin r, (f i).natDegree := by
            refine Finset.sum_nbij (fun j : Fin r => ⟨r - 1 - j.val, by omega⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro j₁ _ j₂ _ h
              ext; have := congrArg Fin.val h; dsimp at this; omega
            · intro i _
              exact ⟨⟨r - 1 - i.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      _ = n := hdeg_sum
  let W : Submodule K (Matrix (Fin n) (Fin n) K) := Submodule.span K (S_mat : Set _)
  have hmon_mem : ∀ (j : Fin r) (p : K[X]), p.natDegree < (f ⟨r - 1 - j.val, by omega⟩).natDegree →
      Polynomial.aeval A p * B ^ j.val ∈ W := by
    intro j p hp
    rw [Polynomial.as_sum_range' p _ hp, map_sum, Finset.sum_mul]
    apply Submodule.sum_mem
    intro a ha
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j, ⟨a, Finset.mem_range.mp ha⟩⟩,
      Finset.mem_univ _, rfl⟩)
  have hred_small : ∀ (m : ℕ), m ≤ r → ∀ (Q : K[X][X]),
      (∀ t ≥ m, Q.coeff t = 0) → Φ Q ∈ W := by
    intro m
    induction m with
    | zero =>
      intro _ Q hQ
      have hQ0 : Q = 0 := by
        apply Polynomial.ext
        intro t
        rw [Polynomial.coeff_zero]
        exact hQ t (Nat.zero_le t)
      rw [hQ0, map_zero]
      exact Submodule.zero_mem W
    | succ m ih =>
      intro hm Q hQ
      let j : Fin r := ⟨m, hm⟩
      let k : ℕ := r - m
      have hk : k ≤ r := Nat.sub_le r m
      have hk_ne0 : k ≠ 0 := by dsimp [k]; omega
      have hfk_eq : fExt k hk = f ⟨r - 1 - j.val, by omega⟩ := by
        dsimp [fExt, k, j]
        rw [dif_neg hk_ne0]
        congr 1; ext; dsimp; omega
      have hfk_mon : (fExt k hk).Monic := hfExt_monic k hk
      let pj : K[X] := Q.coeff m
      let qj : K[X] := pj /ₘ (fExt k hk)
      let rem : K[X] := pj %ₘ (fExt k hk)
      have hdiv : rem + fExt k hk * qj = pj := Polynomial.modByMonic_add_div pj (fExt k hk)
      let Q' : K[X][X] := Q - C qj * (C (fExt k hk) * g k hk) - C rem * X ^ m
      have hΦ_eq : Φ Q = Φ Q' + Polynomial.aeval A rem * B ^ j.val := by
        have h1 : Φ (C qj * (C (fExt k hk) * g k hk)) = 0 := by
          rw [map_mul, hg_zero k hk, mul_zero]
        have h2 : Φ (C rem * X ^ m) = Polynomial.aeval A rem * B ^ j.val := by
          rw [map_mul, map_pow, evalAB_C, evalAB_X]
        dsimp [Q']
        rw [map_sub, map_sub, h1, sub_zero, h2, sub_add_cancel]
      have hrem_mem : Polynomial.aeval A rem * B ^ j.val ∈ W := by
        by_cases hrem0 : rem = 0
        · rw [hrem0, map_zero, zero_mul]; exact Submodule.zero_mem W
        · apply hmon_mem j rem
          rw [← hfk_eq]
          by_cases hdeg0 : (fExt k hk).natDegree = 0
          · exfalso
            have hf1 : fExt k hk = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfk_mon hdeg0
            exact hrem0 (by simp [rem, hf1])
          · exact Polynomial.natDegree_modByMonic_lt pj hfk_mon (by
              intro h1; exact hdeg0 (by rw [h1, Polynomial.natDegree_one]))
      have hQ'_coeff : ∀ t ≥ m, Q'.coeff t = 0 := by
        intro t ht
        have hgk_deg : (g k hk).natDegree = m := by rw [hg_deg k hk]; dsimp [k]; omega
        have hgk_lead : (g k hk).coeff m = 1 := by
          rw [← hgk_deg]; exact (hg_monic k hk).coeff_natDegree
        have hgk_le : ∀ s > m, (g k hk).coeff s = 0 := fun s hs =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hmul_coeff : ∀ s, (C qj * (C (fExt k hk) * g k hk)).coeff s =
            qj * fExt k hk * (g k hk).coeff s := by
          intro s
          rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul]
        dsimp [Q']
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hmul_coeff, Polynomial.coeff_C_mul_X_pow]
        rcases eq_or_lt_of_le ht with rfl | hgt
        · rw [if_pos rfl, hgk_lead, mul_one]
          change pj - qj * fExt k hk - rem = 0
          rw [← hdiv]; ring
        · rw [if_neg (ne_of_gt hgt), hQ t (by omega), hgk_le t hgt, mul_zero, sub_zero, sub_zero]
      rw [hΦ_eq]
      exact Submodule.add_mem W (ih (Nat.le_of_succ_le hm) Q' hQ'_coeff) hrem_mem
  refine ⟨S_mat, hS_card, fun P => ?_⟩
  let g0 := g 0 (Nat.zero_le r)
  have hg0_mon : g0.Monic := hg_monic 0 (Nat.zero_le r)
  have hg0_deg : g0.natDegree = r := by rw [hg_deg 0 (Nat.zero_le r), Nat.sub_zero]
  have hg0_zero : Φ g0 = 0 := by
    have h := hg_zero 0 (Nat.zero_le r)
    simpa [Φ, g0] using h
  let R := P %ₘ g0
  have hP_eq : Φ P = Φ R := by
    have hdiv := Polynomial.modByMonic_add_div P g0
    rw [← hdiv, map_add, map_mul, hg0_zero, zero_mul, add_zero]
  rw [hP_eq]
  apply hred_small r (le_refl r) R
  intro t ht
  by_cases hR0 : R = 0
  · simp [hR0]
  · by_cases hr0 : r = 0
    · exfalso
      have hg0_one : g0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg0_mon (by omega)
      exact hR0 (by simp [R, hg0_one])
    · have hlt : R.natDegree < r := by
        rw [← hg0_deg]
        exact Polynomial.natDegree_modByMonic_lt P hg0_mon (by
          intro h1; exact hr0 (by rw [← hg0_deg, h1, Polynomial.natDegree_one]))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma finrank_subalgebra_le_of_le_span {R : Type*} [Ring R] [Algebra K R]
    [Module.Finite K R] (A : Subalgebra K R) (S : Finset R)
    (h : A.toSubmodule ≤ Submodule.span K (S : Set R)) :
    Module.finrank K A ≤ S.card := by
  have h1 : Module.finrank K A = Module.finrank K A.toSubmodule :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [h1]
  exact (Submodule.finrank_mono h).trans (finrank_span_finset_le_card (R := K) S)

/-- Gerstenhaber's theorem: `dim_K K[A, B] ≤ n` for commuting `n × n` matrices `A, B`. -/
public theorem finrank_adjoin_pair_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B) :
    Module.finrank K (Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K))) ≤ n := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · have : Subsingleton (Algebra.adjoin K ({A, B} : Set (Matrix (Fin 0) (Fin 0) K))) := inferInstance
    rw [Module.finrank_zero_of_subsingleton]
  let φ : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' A
  let ψ : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' B
  let M := Module.AEval' φ
  have hTor : Module.IsTorsion K[X] M := by
    intro m
    refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero A.charpoly_monic.ne_zero⟩, ?_⟩
    apply (Module.AEval'.of φ).symm.injective
    rw [map_zero]
    change (Module.AEval'.of φ).symm (A.charpoly • m) = 0
    rw [Module.AEval.of_symm_smul]
    change (Polynomial.aeval φ A.charpoly) ((Module.AEval'.of φ).symm m) = 0
    have haeval : Polynomial.aeval φ A.charpoly = Matrix.toLin' (Polynomial.aeval A A.charpoly) :=
      Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A A.charpoly
    rw [haeval, Matrix.aeval_self_charpoly A, map_zero, LinearMap.zero_apply]
  obtain ⟨r, f, v, hf_monic, hf_dvd, hfv, hv_span, hdeg_sum⟩ :=
    exists_invariant_factors (K := K) (M := M) hTor
  have hfinM : Module.finrank K M = n := by
    rw [(Module.AEval'.of φ).symm.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  rw [hfinM] at hdeg_sum
  have hψφ : ∀ x : Fin n → K, ψ (φ x) = φ (ψ x) := by
    intro x
    change (Matrix.toLin' B ∘ₗ Matrix.toLin' A) x = (Matrix.toLin' A ∘ₗ Matrix.toLin' B) x
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hAB.eq]
  let T_B : M →ₗ[K[X]] M :=
    LinearMap.ofAEval φ ((Module.AEval'.of φ).toLinearMap.comp ψ) fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change Module.AEval'.of φ (ψ (φ x)) = (X : K[X]) • Module.AEval'.of φ (ψ x)
      rw [hψφ x, ← Module.AEval'.X_smul_of]
  have hTB_apply : ∀ m : M, (Module.AEval'.of φ).symm (T_B m) = ψ ((Module.AEval'.of φ).symm m) := by
    intro m
    simp [T_B, LinearMap.ofAEval]
  have hexists_g := exists_annihilator_step A B hAB T_B hTB_apply f v hf_dvd hfv hv_span
  choose g hg_monic hg_deg hg_zero using hexists_g
  obtain ⟨S_mat, hS_card, hΦ_mem⟩ :=
    evalAB_mem_monomial_span A B hAB f hf_monic g hg_monic hg_deg hg_zero hdeg_sum
  let Φ := evalAB A B hAB
  have hadjoin_le_range : Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K)) ≤ Φ.range := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact ⟨C X, by change Φ (C X) = A; rw [evalAB_C, Polynomial.aeval_X]⟩
    · rw [hx]
      exact ⟨X, evalAB_X A B hAB⟩
  have hadjoin_le_W :
      (Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K))).toSubmodule ≤
        Submodule.span K (S_mat : Set (Matrix (Fin n) (Fin n) K)) := by
    intro x hx
    obtain ⟨P, rfl⟩ := hadjoin_le_range hx
    exact hΦ_mem P
  exact (finrank_subalgebra_le_of_le_span _ S_mat hadjoin_le_W).trans hS_card

end Wadsworth

end GerstenhaberProof

